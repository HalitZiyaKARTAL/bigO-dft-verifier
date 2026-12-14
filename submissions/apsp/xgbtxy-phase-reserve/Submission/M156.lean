import Submission.M128
import Submission.M139
import Submission.M141
import Submission.M4
import Submission.M6
import Submission.M72
import Submission.M83

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: one row of the job loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace L2weaJobs

variable (c : L2weaJobs)

/-- The arguments of the loop procedure. -/
def args : List ℤ :=
  [(c.tab : ℤ),(c.nJ : ℤ),(c.src : ℤ),(c.lt : ℤ),(c.ct : ℤ),(c.kk : ℤ),(c.W : ℤ),(c.pw : ℤ),
    (c.dg : ℤ),(c.ac : ℤ),(c.inn : ℤ)]

/-- The rows done before row `a` of job `j`. -/
def Dn (_c : L2weaJobs) (j a : ℕ) : ℕ → ℕ → Prop := fun j' a' => j' < j ∨ (j' = j ∧ a' < a)

/-- The registers while the rows of job `j` run (`v19` is the destination of the next row). -/
def Rg (σ : State) (j : ℕ) (v19 : ℤ) : Prop :=
  (∀ i < 11, σ.loc i = frame c.args i) ∧ σ.loc 11 = (j : ℤ) ∧ σ.loc 13 = (c.rp j : ℤ) ∧
  σ.loc 14 = (c.nr j : ℤ) ∧ σ.loc 17 = (c.S j : ℤ) ∧ σ.loc 19 = v19 ∧ σ.loc 20 = (c.cap j : ℤ) ∧
  σ.loc 21 = ((if c.side j then 1 else 0 : ℕ) : ℤ) ∧ σ.loc 22 = ((if c.opp j then 1 else 0 : ℕ) : ℤ) ∧
  σ.loc 23 = (c.st j : ℤ)

theorem Rg.arg {c : L2weaJobs} {σ : State} {j : ℕ} {v : ℤ} (h : c.Rg σ j v) {i : ℕ} (hi : i < 11)
    {z : ℤ} (hz : frame c.args i = z) : σ.loc i = z := by rw [h.1 i hi, hz]

end L2weaJobs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the run of one row of the job loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace L2weaJobs

variable {c : L2weaJobs} {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem row_step {pRow pDig pAct pDfs : ℕ} {μ0 : ℕ → ℤ} {r0 r' : Set ℤ}
    (hO : c.Ok lim μ0 r0) (hPr : P[pRow]? = some (l2weaRowBody pDig pAct pDfs))
    (hPd : P[pDig]? = some l2weaDigBody) (hPa : P[pAct]? = some l2weaActBody)
    (hPf : P[pDfs]? = some (l2weaDfsBody pDfs)) {j a : ℕ} (hj : j < c.nJ) (ha : a < c.nr j)
    (hd : d+2+c.cap j ≤ lim.depth) {σ : State} (hR : c.Rg σ j (c.dst j a : ℕ)) (h24 : σ.loc 24 = a)
    (hI : c.Inv (c.Dn j a) μ0 σ.mem r0 r') :
    IEnds lim P d (l2weajRowBody pRow) σ r' (c.rowT j) (fun σ' r'' =>
      c.Rg σ' j (c.dst j (a+1) : ℕ) ∧ σ'.loc 24 = a ∧ c.Inv (c.Dn j (a+1)) μ0 σ'.mem r0 r'') := by
  show IEnds lim P d (l2weajRowBody pRow) σ r' (l2weaRowTime c.kk c.W (c.cap j)+200) _
  have hspw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hO.hsw
  have hrp := hI.rd hO (hO.rPid j hj a ha)
  have hlab := hI.rd hO (hO.rLab j hj a ha)
  have L3 : σ.loc 3 = (c.lt : ℤ) := hR.arg (by norm_num) (by simp [frame, args])
  have L5 : σ.loc 5 = (c.kk : ℤ) := hR.arg (by norm_num) (by simp [frame, args])
  have L6 : σ.loc 6 = (c.W : ℤ) := hR.arg (by norm_num) (by simp [frame, args])
  have L7 : σ.loc 7 = (c.pw : ℤ) := hR.arg (by norm_num) (by simp [frame, args])
  have L8 : σ.loc 8 = (c.dg : ℤ) := hR.arg (by norm_num) (by simp [frame, args])
  have L9 : σ.loc 9 = (c.ac : ℤ) := hR.arg (by norm_num) (by simp [frame, args])
  have hR1 := hR.1
  obtain ⟨-, L11, L13, L14, L17, L19, L20, L21, L22, L23⟩ := hR
  refine IEnds.setEThen (z := ((c.pid j a : ℕ) : ℤ))
    (ESR.load (a := v 13 +' v 24) (z := c.rp j+a) (ESR.addN (ESR.var L13) (ESR.var h24)
      (hspw _ hrp.2.1.le)) hrp.2.1 hrp.1 hrp.2.2) (by simp [Expr.cost] <;> omega) ?_
  have hlt := hlab.2.1
  refine IEnds.setEThen (z := ((c.lab (c.pid j a) (c.side j) : ℕ) : ℤ))
    (ESR.load (a := (v 3 +' (v 25 *' k 2)) +' v 21) (z := c.lt+c.pid j a*2+(if c.side j then 1 else 0))
      (ESR.addN (ESR.addN (ESR.var (by simp [Function.update_apply, L3]))
        (ESR.mulN (ESR.var (by simp [Function.update_apply])) (ESR.const (n := 2)
          (by have := hO.hw4; push_cast; omega)) (hspw _ (by omega))) (hspw _ (by omega)))
        (ESR.var (by simp [Function.update_apply, L21])) (hspw _ hlt.le))
      hlt hlab.1 hlab.2.2) (by simp [Expr.cost] <;> omega) ?_
  have hdl := dst_len_le hO hj ha
  have hlen : c.len j = ∑ i ∈ Finset.range (c.cap j+1), c.W.choose i := rfl
  have hpwsp := hO.hpwsp
  have hpw1 := hO.hpwdg
  have hpw' : ∀ i < 2*c.kk, σ.mem (c.pw+i) = ((4^i : ℕ) : ℤ) ∧ ((c.pw+i : ℕ) : ℤ) ∈ r' := fun i hi =>
    ⟨(hI.rd hO (hO.hpw i hi)).1, (hI.rd hO (hO.hpw i hi)).2.2⟩
  have hrow := l2weaRow_imeets (lim := lim) (P := P) (d := d+1) (p := pRow) (pDig := pDig)
    (pAct := pAct) (pDfs := pDfs) (cell := c.dst j a) (code := c.lab (c.pid j a) (c.side j))
    (cap := c.cap j) (st := c.st j) (kk := c.kk) (W := c.W) (pw := c.pw) (dg := c.dg) (ac := c.ac)
    (o := c.opp j) (μ := σ.mem) (r := r') hPr hPd hPa hPf hpw' (hO.hcode j hj a ha) (hO.hst j hj)
    hpw1 hO.hdgac (Or.inr (by omega)) hO.hasp (by omega) hO.hsw hO.hw (hO.hwW j hj) hO.hw4
    (by omega)
  have hargs := ESR.args (lim := lim)
    (σ := ⟨Function.update (Function.update σ.loc 25 ((c.pid j a : ℕ) : ℤ)) 26
      ((c.lab (c.pid j a) (c.side j) : ℕ) : ℤ), σ.mem⟩) (r := r')
    (es := [v 19,v 26,v 20,v 22,v 23,v 5,v 6,v 7,v 8,v 9])
    (zs := [((c.dst j a : ℕ) : ℤ),((c.lab (c.pid j a) (c.side j) : ℕ) : ℤ),((c.cap j : ℕ) : ℤ),
      ((if c.opp j then 1 else 0 : ℕ) : ℤ),((c.st j : ℕ) : ℤ),(c.kk : ℤ),(c.W : ℤ),(c.pw : ℤ),
      (c.dg : ℤ),(c.ac : ℤ)])
    (.cons (ESR.var (by simp [Function.update_apply, L19])) (.cons (ESR.var (by simp [Function.update_apply]))
     (.cons (ESR.var (by simp [Function.update_apply, L20])) (.cons (ESR.var (by simp [Function.update_apply, L22]))
     (.cons (ESR.var (by simp [Function.update_apply, L23])) (.cons (ESR.var (by simp [Function.update_apply, L5]))
     (.cons (ESR.var (by simp [Function.update_apply, L6])) (.cons (ESR.var (by simp [Function.update_apply, L7]))
     (.cons (ESR.var (by simp [Function.update_apply, L8])) (.cons (ESR.var (by simp [Function.update_apply, L9]))
     .nil))))))))))
  refine IEnds.callThen (x := 27) hrow hargs.1 hargs.2.1 hargs.2.2 (by omega) (by simp [Expr.cost] <;> omega) ?_
  rintro ret μ'' r'' ⟨q1, q2, q3, q4, q5⟩
  have hdst1 : c.dst j (a+1) = c.dst j a+c.S j := dst_succ j a
  have hbnd : c.dst j a+c.S j ≤ c.pw := by
    have e : c.dst j a = c.aP j+a*c.S j := rfl
    have h2 := hO.hpan j hj
    have : (a+1)*c.S j ≤ c.nr j*c.S j := Nat.mul_le_mul_right _ ha
    nlinarith
  have hadd := ESR.addN (lim := lim) (r := r'')
    (σ := ⟨Function.update (Function.update (Function.update σ.loc 25 ((c.pid j a : ℕ) : ℤ)) 26
      ((c.lab (c.pid j a) (c.side j) : ℕ) : ℤ)) 27 ret, μ''⟩)
    (ESR.var (x := 19) (z := ((c.dst j a : ℕ) : ℤ)) (by simp [Function.update_apply, L19]))
    (ESR.var (x := 17) (z := ((c.S j : ℕ) : ℤ)) (by simp [Function.update_apply, L17]))
    (hspw _ (by omega))
  rw [← hdst1] at hadd
  refine IEnds.setEJ (z := ((c.dst j (a+1) : ℕ) : ℤ)) hadd (by simp [Expr.cost] <;> omega) ?_
  refine ⟨⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [Function.update_apply, show i ≠ 19 by omega, show i ≠ 27 by omega, show i ≠ 26 by omega,
      show i ≠ 25 by omega, hR1 i hi]
  · simp [Function.update_apply, L11]
  · simp [Function.update_apply, L13]
  · simp [Function.update_apply, L14]
  · simp [Function.update_apply, L17]
  · simp [Function.update_apply]
  · simp [Function.update_apply, L20]
  · simp [Function.update_apply, L21]
  · simp [Function.update_apply, L22]
  · simp [Function.update_apply, L23]
  · simp [Function.update_apply, h24]
  · refine Inv.step hO hI hj ha (by simp [Dn]) (fun j' a' => ?_) (fun i h => q2 i h)
      (fun z hz hz2 => q3 z hz hz2) q4 (fun i hi => q5 i hi)
    simp only [Dn]
    constructor <;> intro h <;> omega

end L2weaJobs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the stride loop `inn^dep`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The stride loop: `loc 17 := inn^n`, everything else is kept. -/
theorem l2weaj_stride {σ : State} {r : Set ℤ} {n inn : ℕ} (h15 : σ.loc 15 = n) (h10 : σ.loc 10 = inn)
    (h17 : σ.loc 17 = 1) (hn : (n : ℤ) ≤ lim.word) (hp : ∀ i ≤ n, ((inn^i : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 18 (v 15) (.set 17 (v 17 *' v 10))) σ r (40*n+20)
      (fun σ' r' => σ'.loc 17 = ((inn^n : ℕ) : ℤ) ∧ (∀ y, y ≠ 17 → y ≠ 18 → σ'.loc y = σ.loc y) ∧
        σ'.mem = σ.mem ∧ r' = r) := by
  refine IEnds.forVar (fun i σ' r' => σ'.loc 17 = ((inn^i : ℕ) : ℤ) ∧
      (∀ y, y ≠ 17 → y ≠ 18 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) n (fun _ => 20)
    ?_ ?_ (fun σ' r' _ h => h) ?_ hn ?_
  · refine ⟨by simp [Function.update_apply, h17], fun y h1 h2 => by simp [Function.update_apply, h2], rfl, rfl⟩
  · rintro i σ' r' hi h18 ⟨k1, k2, k3, k4⟩
    have e10 : σ'.loc 10 = inn := by rw [k2 10 (by norm_num) (by norm_num), h10]
    have hm : ESR lim σ' r' (v 17 *' v 10) ((inn^i*inn : ℕ) : ℤ) :=
      ESR.mulN (ESR.var k1) (ESR.var e10) (by rw [← pow_succ]; exact hp _ (by omega))
    refine IEnds.setEJ hm (by simp [Expr.cost]) ⟨by simp [Function.update_apply, h18], ?_⟩
    simp only [Function.update_apply, show (17 : ℕ) ≠ 18 by norm_num, if_false, if_true, pow_succ]
    refine ⟨by simp, fun y h1 h2 => ?_, k3, k4⟩
    simp [h1, h2, k2 y h1 h2]
  · rintro i σ' r' hi h18 ⟨k1, k2, k3, k4⟩
    have e15 : σ'.loc 15 = n := by rw [k2 15 (by norm_num) (by norm_num), h15]
    exact ⟨trivial, by simpa [Expr.val] using e15, trivial⟩
  · simp [Expr.cost]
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
# L2 emit, A panels: the run of one job of the job loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace L2weaJobs

variable {c : L2weaJobs} {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- The prelude of a job: the table row, the stride, the group words. -/
theorem job_pre {μ0 : ℕ → ℤ} {r0 r' : Set ℤ} (hO : c.Ok lim μ0 r0) {j : ℕ} (hj : j < c.nJ)
    {σ : State} (hA : ∀ i < 11, σ.loc i = frame c.args i) (h11 : σ.loc 11 = j)
    (hI : c.Inv (fun j' _ => j' < j) μ0 σ.mem r0 r') {Q : State → Set ℤ → Prop} {T : ℕ} {rest : Stmt}
    (hT : 60*c.dep j+300 ≤ T)
    (hQ : ∀ σ', c.Rg σ' j (c.aP j : ℕ) → c.Inv (fun j' _ => j' < j) μ0 σ'.mem r0 r' →
      (∀ i < 11, σ'.loc i = frame c.args i) → σ'.loc 14 = c.nr j →
      IEnds lim P d rest σ' r' (T-(60*c.dep j+300)) Q) :
    IEnds lim P d (.set 12 (v 0 +' (v 11 *' k 8)) ;;
  .set 13 (M (v 12)) ;;
  .set 14 (M (v 12 +' k 1)) ;;
  .set 15 (M (v 12 +' k 4)) ;;
  .set 16 (M (v 12 +' k 5)) ;;
  .set 17 (k 1) ;;
  Stmt.for 18 (v 15) (.set 17 (v 17 *' v 10)) ;;
  .set 19 (M (v 2 +' (v 11 *' k 4))) ;;
  .set 20 (M (v 4 +' v 11)) ;;
  .set 21 (M (v 16 +' k 5)) ;;
  .set 22 (M (v 16 +' k 6)) ;;
  .set 23 (M (v 16 +' k 8)) ;; rest) σ r' T Q := by
  have hspw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hO.hsw
  have hc : ∀ n : ℕ, n ≤ 8 → (n : ℤ) ≤ lim.word := fun n hn => by
    have := hO.hw8; omega
  have L0 : σ.loc 0 = (c.tab : ℤ) := by rw [hA 0 (by norm_num)]; simp [frame, args]
  have L2 : σ.loc 2 = (c.src : ℤ) := by rw [hA 2 (by norm_num)]; simp [frame, args]
  have L4 : σ.loc 4 = (c.ct : ℤ) := by rw [hA 4 (by norm_num)]; simp [frame, args]
  have L10 : σ.loc 10 = (c.inn : ℤ) := by rw [hA 10 (by norm_num)]; simp [frame, args]
  have rt := hO.rTab j hj
  have t0 := hI.rd hO rt.1
  have t1 := hI.rd hO rt.2.1
  have t4 := hI.rd hO rt.2.2.1
  have t5 := hI.rd hO rt.2.2.2
  have hnJ := hO.hnJ
  have e8 : c.tab+j*8 = c.tab+8*j := by ring
  have a12 : ESR lim σ r' (v 0 +' (v 11 *' k 8)) ((c.tab+8*j : ℕ) : ℤ) := by
    have := ESR.addN (lim := lim) (σ := σ) (r := r') (ESR.var L0)
      (ESR.mulN (ESR.var h11) (ESR.const (n := 8) (hc 8 le_rfl)) (hspw _ (by omega)))
      (hspw _ (by omega))
    rwa [e8] at this
  have cost0 : ∀ n, n ≤ 8 → n ≤ T := fun n hn => by omega
  refine IEnds.setEThen (z := ((c.tab+8*j : ℕ) : ℤ)) a12 (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.setEThen (z := (c.rp j : ℤ)) ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact ESR.load (a := v 12) (z := c.tab+8*j) (ESR.var (by simp [Function.update_apply]))
      t0.2.1 t0.1 t0.2.2
  refine IEnds.setEThen (z := (c.nr j : ℤ)) ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact ESR.load (a := v 12 +' k 1) (z := c.tab+8*j+1)
      (ESR.addN (za := c.tab+8*j) (zb := 1) (ESR.var (by simp [Function.update_apply]))
        (ESR.const (n := 1) (hc 1 (by norm_num))) (hspw _ (by omega))) t1.2.1 t1.1 t1.2.2
  refine IEnds.setEThen (z := (c.dep j : ℤ)) ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact ESR.load (a := v 12 +' k 4) (z := c.tab+8*j+4)
      (ESR.addN (za := c.tab+8*j) (zb := 4) (ESR.var (by simp [Function.update_apply]))
        (ESR.const (n := 4) (hc 4 (by norm_num))) (hspw _ (by omega))) t4.2.1 t4.1 t4.2.2
  refine IEnds.setEThen (z := (c.gp j : ℤ)) ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact ESR.load (a := v 12 +' k 5) (z := c.tab+8*j+5)
      (ESR.addN (za := c.tab+8*j) (zb := 5) (ESR.var (by simp [Function.update_apply]))
        (ESR.const (n := 5) (hc 5 (by norm_num))) (hspw _ (by omega))) t5.2.1 t5.1 t5.2.2
  refine IEnds.setEThen (z := 1) ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact ESR.const (n := 1) (hc 1 (by norm_num))
  have hpS : ∀ i ≤ c.dep j, ((c.inn^i : ℕ) : ℤ) ≤ lim.word := fun i hi =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right hO.hinn hi) (hO.hSw j hj)
  refine IEnds.seq _ (l2weaj_stride (n := c.dep j) (inn := c.inn) (by simp [Function.update_apply])
    (by simp [Function.update_apply, L10]) (by simp [Function.update_apply]) (hO.hdepw j hj) hpS)
    ?_ (by simp [Expr.cost] <;> omega)
  rintro σS rS ⟨e17, eY, eM, eR⟩
  have eM' : σS.mem = σ.mem := eM
  have hLow : ∀ y ≤ 11, σS.loc y = σ.loc y := fun y hy => by
    rw [eY y (by omega) (by omega)]
    simp [Function.update_apply, show y ≠ 12 by omega, show y ≠ 13 by omega, show y ≠ 14 by omega,
      show y ≠ 15 by omega, show y ≠ 16 by omega, show y ≠ 17 by omega]
  have K13 : σS.loc 13 = (c.rp j : ℤ) := by
    rw [eY 13 (by norm_num) (by norm_num)]; simp [Function.update_apply]
  have K14 : σS.loc 14 = (c.nr j : ℤ) := by
    rw [eY 14 (by norm_num) (by norm_num)]; simp [Function.update_apply]
  have K16 : σS.loc 16 = (c.gp j : ℤ) := by
    rw [eY 16 (by norm_num) (by norm_num)]; simp [Function.update_apply]
  have K17 : σS.loc 17 = (c.S j : ℤ) := e17
  have K2 : σS.loc 2 = (c.src : ℤ) := by rw [hLow 2 (by norm_num), L2]
  have K4 : σS.loc 4 = (c.ct : ℤ) := by rw [hLow 4 (by norm_num), L4]
  have K11 : σS.loc 11 = (j : ℤ) := by rw [hLow 11 (by norm_num), h11]
  have hI' : c.Inv (fun j' _ => j' < j) μ0 σS.mem r0 rS := by rw [eM', eR]; exact hI
  have s0 := hI'.rd hO (hO.rSrc j hj)
  have s1 := hI'.rd hO (hO.rCap j hj)
  have g5 := hI'.rd hO (hO.rGrp j hj).1
  have g6 := hI'.rd hO (hO.rGrp j hj).2.1
  have g8 := hI'.rd hO (hO.rGrp j hj).2.2
  have e4 : c.src+j*4 = c.src+4*j := by ring
  have hsrc : c.src+4*j < lim.space := s0.2.1
  have hS4 : ESR lim σS rS (v 2 +' (v 11 *' k 4)) ((c.src+4*j : ℕ) : ℤ) := by
    have := ESR.addN (lim := lim) (σ := σS) (r := rS) (ESR.var K2)
      (ESR.mulN (ESR.var K11) (ESR.const (n := 4) (hc 4 (by norm_num))) (hspw _ (by omega)))
      (hspw _ (by omega))
    rwa [e4] at this
  refine IEnds.setEThen (z := (c.aP j : ℤ)) ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact ESR.load (a := v 2 +' (v 11 *' k 4)) (z := c.src+4*j) hS4 s0.2.1 s0.1 s0.2.2
  refine IEnds.setEThen (z := (c.cap j : ℤ)) ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact ESR.load (a := v 4 +' v 11) (z := c.ct+j)
      (ESR.addN (ESR.var K4) (ESR.var K11) (hspw _ (by have := s1.2.1; omega))) s1.2.1 s1.1 s1.2.2
  refine IEnds.setEThen (z := ((if c.side j then 1 else 0 : ℕ) : ℤ)) ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact ESR.load (a := v 16 +' k 5) (z := c.gp j+5)
      (ESR.addN (za := c.gp j) (zb := 5) (ESR.var (by simp [Function.update_apply, K16]))
        (ESR.const (n := 5) (hc 5 (by norm_num))) (hspw _ (by have := g5.2.1; omega)))
      g5.2.1 (by simpa using g5.1) g5.2.2
  refine IEnds.setEThen (z := ((if c.opp j then 1 else 0 : ℕ) : ℤ)) ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact ESR.load (a := v 16 +' k 6) (z := c.gp j+6)
      (ESR.addN (za := c.gp j) (zb := 6) (ESR.var (by simp [Function.update_apply, K16]))
        (ESR.const (n := 6) (hc 6 (by norm_num))) (hspw _ (by have := g6.2.1; omega)))
      g6.2.1 (by simpa using g6.1) g6.2.2
  refine IEnds.setEThen (z := (c.st j : ℤ)) ?_ (by simp [Expr.cost] <;> omega) ?_
  · exact ESR.load (a := v 16 +' k 8) (z := c.gp j+8)
      (ESR.addN (za := c.gp j) (zb := 8) (ESR.var (by simp [Function.update_apply, K16]))
        (ESR.const (n := 8) (hc 8 (by norm_num))) (hspw _ (by have := g8.2.1; omega)))
      g8.2.1 g8.1 g8.2.2
  rw [eR]
  refine (hQ _ ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ (fun i hi => ?_) ?_).mono (by simp [Expr.cost] <;> omega) (fun _ _ h => h)
  · simp [Function.update_apply, show i ≠ 19 by omega, show i ≠ 20 by omega, show i ≠ 21 by omega,
      show i ≠ 22 by omega, show i ≠ 23 by omega, hLow i (by omega), hA i hi]
  · simp [Function.update_apply, K11]
  · simp [Function.update_apply, K13]
  · simp [Function.update_apply, K14]
  · simp [Function.update_apply, K17]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · rw [eR] at hI'; exact hI'
  · simp [Function.update_apply, show i ≠ 19 by omega, show i ≠ 20 by omega, show i ≠ 21 by omega,
      show i ≠ 22 by omega, show i ≠ 23 by omega, hLow i (by omega), hA i hi]
  · simp [Function.update_apply, K14]

end L2weaJobs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: a whole job of the loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace L2weaJobs

variable {c : L2weaJobs} {lim : Limits} {P : Program} {d : ℕ}

theorem Rg.upd {σ : State} {j : ℕ} {x : ℤ} (h : c.Rg σ j x) (v : ℤ) :
    c.Rg ⟨Function.update σ.loc 24 v, σ.mem⟩ j x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply, show i ≠ 24 by omega, if_false]; exact h1 i hi
  all_goals simp [Function.update_apply, *]

set_option maxHeartbeats 4000000 in
theorem job_step {pRow pDig pAct pDfs : ℕ} {μ0 : ℕ → ℤ} {r0 r' : Set ℤ}
    (hO : c.Ok lim μ0 r0) (hPr : P[pRow]? = some (l2weaRowBody pDig pAct pDfs))
    (hPd : P[pDig]? = some l2weaDigBody) (hPa : P[pAct]? = some l2weaActBody)
    (hPf : P[pDfs]? = some (l2weaDfsBody pDfs)) {j : ℕ} (hj : j < c.nJ)
    (hd : d+2+c.cap j ≤ lim.depth) {σ : State} (hA : ∀ i < 11, σ.loc i = frame c.args i)
    (h11 : σ.loc 11 = j) (hI : c.Inv (fun j' _ => j' < j) μ0 σ.mem r0 r') :
    IEnds lim P d (l2weajJobBody pRow) σ r' (c.jobT j) (fun σ' r'' =>
      (∀ i < 11, σ'.loc i = frame c.args i) ∧ σ'.loc 11 = j ∧
        c.Inv (fun j' _ => j' < j+1) μ0 σ'.mem r0 r'') := by
  have hnr : c.nr j ≤ lim.word := by
    have h1 := hO.hpan j hj
    have h2 : 1 ≤ c.S j := Nat.one_le_pow _ _ hO.hinn
    have h3 : c.nr j ≤ c.nr j*c.S j := Nat.le_mul_of_pos_right _ h2
    have h4 := hO.hpwsp
    have h5 := hO.hsw
    omega
  unfold l2weajJobBody
  refine job_pre hO hj hA h11 hI (T := c.jobT j) (by unfold jobT; omega) ?_
  intro σ' hR hI' hA' h14
  refine IEnds.forVar (i := 24) (hi := v 14) (body := l2weajRowBody pRow)
    (fun a σ'' r'' => c.Rg σ'' j (c.dst j a : ℕ) ∧ c.Inv (c.Dn j a) μ0 σ''.mem r0 r'')
    (c.nr j) (fun _ => c.rowT j) ?_ ?_ ?_ ?_ hnr ?_
  · refine ⟨?_, ?_⟩
    · have e : c.dst j 0 = c.aP j := by simp [dst]
      rw [e]; exact hR.upd 0
    · exact hI'.congr (fun j' a' _ ha' => by simp [Dn])
  · rintro a σ'' r'' ha h24 ⟨k1, k2⟩
    refine (row_step hO hPr hPd hPa hPf hj ha hd k1 h24 k2).mono le_rfl ?_
    rintro σ3 r3 ⟨m1, m2, m3⟩
    exact ⟨m2, m1.upd _, m3⟩
  · rintro σ'' r'' h24 ⟨k1, k2⟩
    refine ⟨k1.1, k1.2.1, k2.congr (fun j' a' hj' ha' => ?_)⟩
    simp only [Dn]
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · omega
      · omega
    · intro h
      by_cases e : j' = j
      · subst e; exact Or.inr ⟨rfl, ha'⟩
      · exact Or.inl (by omega)
  · rintro a σ'' r'' ha h24 ⟨k1, k2⟩
    refine ⟨trivial, by simpa [Expr.val] using k1.2.2.2.1, trivial⟩
  · have hr : (∑ a ∈ Finset.range (c.nr j), ((v 14 : Expr).cost+c.rowT j+7))+(v 14 : Expr).cost+5 ≤
        c.jobT j-(60*c.dep j+300) := by
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
      unfold jobT
      have : c.nr j*(1+c.rowT j+7) ≤ c.nr j*(c.rowT j+60) := Nat.mul_le_mul_left _ (by omega)
      omega
    exact hr

end L2weaJobs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the job/row loop (the run)

`l2weaj_imeets`: the loop procedure `l2weajBody pRow`, called on `c.args`
(`[tab, nJ, src, lt, ct, kk, W, pw, dg, ac, inn]`), writes the row
`l2weaRow W (cap j) act` at `aPtr j + a*inn^dep j` for every job `j` and row `a`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace L2weaJobs

variable {c : L2weaJobs} {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- (loop) The run of the job/row loop. -/
theorem l2weaj_imeets {p pRow pDig pAct pDfs : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hO : c.Ok lim μ0 r0) (hP : P[p]? = some (l2weajBody pRow))
    (hPr : P[pRow]? = some (l2weaRowBody pDig pAct pDfs))
    (hPd : P[pDig]? = some l2weaDigBody) (hPa : P[pAct]? = some l2weaActBody)
    (hPf : P[pDfs]? = some (l2weaDfsBody pDfs))
    (hd : ∀ j < c.nJ, d+2+c.cap j ≤ lim.depth) :
    IMeets lim P p d c.args μ0 r0 c.time
      (fun ret μ' r' => ret = 0 ∧ c.Inv (fun j _ => j < c.nJ) μ0 μ' r0 r') := by
  refine IMeets.of_body hP ?_
  unfold l2weajBody
  refine IEnds.seq (∑ j ∈ Finset.range c.nJ, (c.jobT j+20)+20)
    (Q₁ := fun σ' r' => (∀ i < 11, σ'.loc i = frame c.args i) ∧
      c.Inv (fun j _ => j < c.nJ) μ0 σ'.mem r0 r') ?_ ?_ (by simp only [L2weaJobs.time]; omega)
  · refine IEnds.forVar (i := 11) (hi := v 1) (body := l2weajJobBody pRow)
      (fun j σ'' r'' => (∀ i < 11, σ''.loc i = frame c.args i) ∧
        c.Inv (fun j' _ => j' < j) μ0 σ''.mem r0 r'')
      c.nJ (fun j => c.jobT j) ?_ ?_ ?_ ?_ hO.hnJw ?_
    · refine ⟨fun i hi => ?_, Inv.start.congr (fun _ _ _ _ => by simp)⟩
      simp [Function.update_apply, show i ≠ 11 by omega]
    · rintro j σ'' r'' hj h11 ⟨k1, k2⟩
      refine (job_step hO hPr hPd hPa hPf hj (hd j hj) k1 h11 k2).mono (by omega) ?_
      rintro σ3 r3 ⟨m1, m2, m3⟩
      exact ⟨m2, fun i hi => by simp [Function.update_apply, show i ≠ 11 by omega, m1 i hi], m3⟩
    · rintro σ'' r'' h11 ⟨k1, k2⟩
      exact ⟨k1, k2⟩
    · rintro j σ'' r'' hj h11 ⟨k1, k2⟩
      have : σ''.loc 1 = (c.nJ : ℤ) := by rw [k1 1 (by norm_num)]; simp [frame, args]
      exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
    · simp only [Expr.cost]
      have : ∑ j ∈ Finset.range c.nJ, (1+c.jobT j+7) ≤ ∑ j ∈ Finset.range c.nJ, (c.jobT j+20) :=
        Finset.sum_le_sum fun j _ => by omega
      omega
  · rintro σ' r' ⟨k1, k2⟩
    refine IEnds.setEJ (z := 0) (ESR.const (n := 0) (by have := hO.hw4; omega)) (by simp [Expr.cost, L2weaJobs.time] <;> omega) ?_
    exact ⟨by simp, k2⟩

end L2weaJobs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the stage body (definitions)

Layout (the record must come after the panels, since `L2WEAlloc … r₀ r'` needs `src'+4|D|` and
every panel `≤ top = r'`): `fr | new src (4·nD) | apt table (nD) | fresh zeroed panels | E = r' | 8 record | pw | dg | ac | ct`.
Registers: `3 pr, 4 bt, 5 lay, 6 B, 7 lt, 8 src, 9 w, 10 tab, 11 nD, 12 stop, 13 s, 14 p, 15 M,
16 W, 17 kk, 18 Win`, then `19 pw, 22 dg, 23 ac, 24 ct`; `31 E, 32 apt, 33 j, 34 old row`.
The library is `[body, clog, ceil, loop, alloc, fill, row, dig, act, dfs]` from `b`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The `src'` copy loop: `[apt j, bPtr j, reqPtr j, offPtr j]` from the old row. -/
def l2weapCopy : Stmt :=
  Stmt.for 33 (v 11) (
    .set 34 (v 8 +' k 4 *' v 33) ;;
    .store (v 2 +' k 4 *' v 33) (M (v 32 +' v 33)) ;;
    .store (v 2 +' k 4 *' v 33 +' k 1) (M (v 34 +' k 1)) ;;
    .store (v 2 +' k 4 *' v 33 +' k 2) (M (v 34 +' k 2)) ;;
    .store (v 2 +' k 4 *' v 33 +' k 3) (M (v 34 +' k 3)))

/-- The new record `[E+8, pr, bt, lay, B, lt, src', w]` at `E = v 31`. -/
def l2weapRec : Stmt :=
  .store (v 31) (v 31 +' k 8) ;; .store (v 31 +' k 1) (v 3) ;; .store (v 31 +' k 2) (v 4) ;;
  .store (v 31 +' k 3) (v 5) ;; .store (v 31 +' k 4) (v 6) ;; .store (v 31 +' k 5) (v 7) ;;
  .store (v 31 +' k 6) (v 2) ;; .store (v 31 +' k 7) (v 9)

/-- The body. -/
def l2weapBody (b : ℕ) : Stmt :=
  l2weapLoads (l2weapGeo b (
    .set 32 (v 2 +' k 4 *' v 11) ;;
    .call (b+4) [v 3,v 32] 31 ;;
    l2weapCopy ;; l2weapRec ;;
    .set 19 (v 31 +' k 8) ;;
    l2weapPow (
      .set 20 (k 0) ;; .set 21 (k 0) ;; .set 22 (v 19 +' k 2 *' v 17) ;;
      .set 23 (v 22 +' k 2 *' v 17) ;; .set 24 (v 23 +' v 18) ;;
      l2weapCap (
        .call (b+3) [v 10,v 11,v 2,v 7,v 24,v 17,v 18,v 19,v 22,v 23,k l2wAction.inner] 40 ;;
        .set 0 (v 19 -' k 8)))))

def l2weapLib (b : ℕ) : Program :=
  [l2weapBody b,pcClog4Body,pcCeilBody,l2weajBody (b+6),l2wbAllocBody (b+5) l2weL,fillBody,
    l2weaRowBody (b+7) (b+8) (b+9),l2weaDigBody,l2weaActBody,l2weaDfsBody (b+9)]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the allocation phase of the body

`.set 32 (fr+4nD) ;; .call (b+4) [pr, apt] 31 ;; rest`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem l2weap_alloc {vals : List ℕ} {fr pr tab : ℕ} {ds : List ℕ} {b : ℕ} {σ : State} {r0 : Set ℤ}
    {rest : Stmt} {Q : State → Set ℤ → Prop} {T : ℕ} (hR : L2wpRegsAt vals 19 σ.loc)
    (h2 : vals.getD 2 0 = fr) (h3 : vals.getD 3 0 = pr) (h11 : vals.getD 11 0 = ds.length)
    (hb4 : P[b+4]? = some (l2wbAllocBody (b+5) l2weL)) (hb5 : P[b+5]? = some fillBody)
    (hd : d+1 < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (hLc : (l2weL : ℤ) ≤ lim.word)
    (h8 : (8 : ℤ) ≤ lim.word)
    (hm1 : σ.mem (pr+1) = tab) (hm2 : σ.mem (pr+2) = ds.length)
    (hl1 : ((pr+1 : ℕ) : ℤ) ∈ r0) (hl2 : ((pr+2 : ℕ) : ℤ) ∈ r0)
    (hds : ∀ j (h : j < ds.length), σ.mem (tab+8*j+4) = (ds[j] : ℤ) ∧ ((tab+8*j+4 : ℕ) : ℤ) ∈ r0)
    (hrb : pr+3 ≤ fr+4*ds.length) (htb : tab+8*ds.length ≤ fr+4*ds.length)
    (hspace : fr+4*ds.length+ds.length+(ds.map (l2weL^·)).sum ≤ lim.space)
    (hT : l2wbAllocTime l2weL ds+60 ≤ T)
    (h : ∀ (σ' : State) (r' : Set ℤ), L2wpRegsAt vals 19 σ'.loc →
      σ'.loc 31 = ((l2wbAPtr l2weL ds (fr+4*ds.length) ds.length : ℕ) : ℤ) →
      σ'.loc 32 = ((fr+4*ds.length : ℕ) : ℤ) → r0 ⊆ r' →
      (∀ z, (z < fr+4*ds.length ∨ l2wbAPtr l2weL ds (fr+4*ds.length) ds.length ≤ z) →
        σ'.mem z = σ.mem z) →
      (∀ j (h : j < ds.length), σ'.mem (fr+4*ds.length+j) =
          (l2wbAPtr l2weL ds (fr+4*ds.length) j : ℤ) ∧ ((fr+4*ds.length+j : ℕ) : ℤ) ∈ r' ∧
        oracleLightDenseSpan r' (l2wbAPtr l2weL ds (fr+4*ds.length) j) (l2weL^ds[j]) ∧
        ∀ q < l2weL^ds[j], σ'.mem (l2wbAPtr l2weL ds (fr+4*ds.length) j+q) = 0) →
      IEnds lim P d rest σ' r' (T-(l2wbAllocTime l2weL ds+60)) Q) :
    IEnds lim P d (.set 32 (v 2 +' k 4 *' v 11) ;; .call (b+4) [v 3,v 32] 31 ;; rest) σ r0 T Q := by
  have hws : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hnD : ds.length ≤ lim.space := by omega
  have e2 : IPR lim σ r0 (v 2) (fr : ℤ) := hR.ipr 2 (by decide) (by decide) h2
  have e11 : IPR lim σ r0 (v 11) (ds.length : ℤ) := hR.ipr 11 (by decide) (by decide) h11
  refine IEnds.setI (z := ((fr+4*ds.length : ℕ) : ℤ)) (IPR.addN e2 (IPR.mulN (IPR.const (n := 4)
    (by push_cast; omega)) e11 (hws _ (by omega))) (hws _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ1 a1 o1 n1 => ?_
  have R1 : L2wpRegsAt vals 19 σ1.loc := hR.frame fun y hy => o1 y (by omega)
  have hl3 : σ1.loc 3 = (pr : ℤ) := by rw [o1 3 (by omega)]; exact hR.reg 3 (by omega) (by omega) h3
  have hAl := l2wbAlloc_iends (P := P) (d := d+1) (mem := σ1.mem) (live := r0) (r := pr)
    (bt := fr+4*ds.length) (tab := tab) ds hb5 hd hsw l2weL_ge hLc h8
    (by rw [n1]; exact hm1) (by rw [n1]; exact hm2) hl1 hl2
    (fun j h => ⟨by rw [n1]; exact (hds j h).1,(hds j h).2⟩) hrb htb hspace
  refine IEnds.callI (x := 31) (IMeets.of_body hb4 hAl (R := fun ret μ' live' =>
      ret = (l2wbAPtr l2weL ds (fr+4*ds.length) ds.length : ℤ) ∧ r0 ⊆ live' ∧
      (∀ z, (z < fr+4*ds.length ∨ l2wbAPtr l2weL ds (fr+4*ds.length) ds.length ≤ z) → μ' z = σ1.mem z) ∧
      ∀ j (h : j < ds.length), μ' (fr+4*ds.length+j) = (l2wbAPtr l2weL ds (fr+4*ds.length) j : ℤ) ∧
        ((fr+4*ds.length+j : ℕ) : ℤ) ∈ live' ∧
        oracleLightDenseSpan live' (l2wbAPtr l2weL ds (fr+4*ds.length) j) (l2weL^ds[j]) ∧
        ∀ q < l2weL^ds[j], μ' (l2wbAPtr l2weL ds (fr+4*ds.length) j+q) = 0))
    (List.Forall₂.cons (IPR.var hl3) (List.Forall₂.cons (IPR.var a1) List.Forall₂.nil)) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  rintro ret μ' r' ⟨e,hr,hk,hj⟩ σ' g g' gm
  refine (h σ' r' (R1.frame fun y hy => ?_) (by rw [g,e]) (by rw [g' 32 (by omega)]; exact a1) hr
    (fun z hz => by rw [gm,hk z hz,n1]) (fun j hj' => by rw [gm]; exact hj j hj')).mono
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) (fun _ _ h => h)
  rw [g' y (by omega)]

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
# L2 emit, A panels: the `src'` copy phase of the body

`l2weapCopy` builds the rows `[apt j, old row +1..+3]` at `fr + 4j`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2weap_cp_addr {σ : State} {r : Set ℤ} {fr j i : ℕ} (hl2 : σ.loc 2 = (fr : ℤ))
    (hl33 : σ.loc 33 = (j : ℤ)) (hw : fr+4*j+i ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word) (hi : i ≤ lim.space) :
    IPR lim σ r (v 2 +' k 4 *' v 33 +' k i) ((fr+4*j+i : ℕ) : ℤ) := by
  have hws : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  exact IPR.addN (IPR.addN (IPR.var hl2) (IPR.mulN (IPR.const (n := 4) (by push_cast; exact h4))
    (IPR.var hl33) (hws _ (by omega))) (hws _ (by omega))) (IPR.const (n := i) (hws _ hi))
    (hws _ (by omega))

theorem l2weap_cp_addr0 {σ : State} {r : Set ℤ} {fr j : ℕ} (hl2 : σ.loc 2 = (fr : ℤ))
    (hl33 : σ.loc 33 = (j : ℤ)) (hw : fr+4*j ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word) :
    IPR lim σ r (v 2 +' k 4 *' v 33) ((fr+4*j : ℕ) : ℤ) := by
  have hws : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  exact IPR.addN (IPR.var hl2) (IPR.mulN (IPR.const (n := 4) (by push_cast; exact h4))
    (IPR.var hl33) (hws _ (by omega))) (hws _ (by omega))

theorem l2weap_cp_load {σ : State} {r : Set ℤ} {src j i : ℕ} {z : ℤ} (hl34 : σ.loc 34 = ((src+4*j : ℕ) : ℤ))
    (hw : src+4*j+i < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hm : σ.mem (src+4*j+i) = z)
    (hl : ((src+4*j+i : ℕ) : ℤ) ∈ r) :
    IPR lim σ r (M (v 34 +' k i)) z := by
  have hws : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  exact IPR.load (z := src+4*j+i) (IPR.addN (IPR.var hl34) (IPR.const (n := i) (hws _ (by omega)))
    (hws _ (by omega))) hw hm hl

set_option maxHeartbeats 16000000 in
theorem l2weap_copy {vals : List ℕ} {fr src nD : ℕ} {aP bP rq off : ℕ → ℕ} {σ : State} {r0 : Set ℤ}
    {rest : Stmt} {Q : State → Set ℤ → Prop} {T : ℕ} (hR : L2wpRegsAt vals 19 σ.loc)
    (h2 : vals.getD 2 0 = fr) (h8 : vals.getD 8 0 = src) (h11 : vals.getD 11 0 = nD)
    (h32 : σ.loc 32 = ((fr+4*nD : ℕ) : ℤ)) {e31 : ℤ} (h31 : σ.loc 31 = e31)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word)
    (hsp : fr+5*nD ≤ lim.space)
    (hA : ∀ j < nD, σ.mem (fr+4*nD+j) = (aP j : ℤ) ∧ ((fr+4*nD+j : ℕ) : ℤ) ∈ r0)
    (hO : ∀ j < nD, σ.mem (src+4*j+1) = (bP j : ℤ) ∧ σ.mem (src+4*j+2) = (rq j : ℤ) ∧
      σ.mem (src+4*j+3) = (off j : ℤ) ∧ ((src+4*j+1 : ℕ) : ℤ) ∈ r0 ∧ ((src+4*j+2 : ℕ) : ℤ) ∈ r0 ∧
      ((src+4*j+3 : ℕ) : ℤ) ∈ r0 ∧ src+4*j+3 < fr)
    (hT : nD*90+20 ≤ T)
    (h : ∀ (σ' : State) (r' : Set ℤ), L2wpRegsAt vals 19 σ'.loc → σ'.loc 32 = ((fr+4*nD : ℕ) : ℤ) →
      σ'.loc 31 = e31 → r0 ⊆ r' → (∀ z, (z < fr ∨ fr+4*nD ≤ z) → σ'.mem z = σ.mem z) →
      (∀ j < nD, σ'.mem (fr+4*j) = (aP j : ℤ) ∧ σ'.mem (fr+4*j+1) = (bP j : ℤ) ∧
        σ'.mem (fr+4*j+2) = (rq j : ℤ) ∧ σ'.mem (fr+4*j+3) = (off j : ℤ) ∧
        ((fr+4*j : ℕ) : ℤ) ∈ r' ∧ ((fr+4*j+1 : ℕ) : ℤ) ∈ r' ∧ ((fr+4*j+2 : ℕ) : ℤ) ∈ r' ∧
        ((fr+4*j+3 : ℕ) : ℤ) ∈ r') →
      IEnds lim P d rest σ' r' (T-(nD*90+20)) Q) :
    IEnds lim P d (l2weapCopy ;; rest) σ r0 T Q := by
  have hws : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hnD : (nD : ℤ) ≤ lim.word := hws nD (by omega)
  unfold l2weapCopy
  refine IEnds.thenI (nD*90+10) (IEnds.for (i := 33) (hi := v 11) (n := nD) (b := 80)
    (Q := fun σ' r' => L2wpRegsAt vals 19 σ'.loc ∧ σ'.loc 32 = ((fr+4*nD : ℕ) : ℤ) ∧ σ'.loc 31 = e31 ∧ r0 ⊆ r' ∧
      (∀ z, (z < fr ∨ fr+4*nD ≤ z) → σ'.mem z = σ.mem z) ∧
      (∀ j < nD, σ'.mem (fr+4*j) = (aP j : ℤ) ∧ σ'.mem (fr+4*j+1) = (bP j : ℤ) ∧
        σ'.mem (fr+4*j+2) = (rq j : ℤ) ∧ σ'.mem (fr+4*j+3) = (off j : ℤ) ∧
        ((fr+4*j : ℕ) : ℤ) ∈ r' ∧ ((fr+4*j+1 : ℕ) : ℤ) ∈ r' ∧ ((fr+4*j+2 : ℕ) : ℤ) ∈ r' ∧
        ((fr+4*j+3 : ℕ) : ℤ) ∈ r'))
    (fun j σ' r' => L2wpRegsAt vals 19 σ'.loc ∧ σ'.loc 32 = ((fr+4*nD : ℕ) : ℤ) ∧ σ'.loc 31 = e31 ∧ r0 ⊆ r' ∧
      (∀ z, (z < fr ∨ fr+4*j ≤ z) → σ'.mem z = σ.mem z) ∧
      (∀ t < j, σ'.mem (fr+4*t) = (aP t : ℤ) ∧ σ'.mem (fr+4*t+1) = (bP t : ℤ) ∧
        σ'.mem (fr+4*t+2) = (rq t : ℤ) ∧ σ'.mem (fr+4*t+3) = (off t : ℤ) ∧
        ((fr+4*t : ℕ) : ℤ) ∈ r' ∧ ((fr+4*t+1 : ℕ) : ℤ) ∈ r' ∧ ((fr+4*t+2 : ℕ) : ℤ) ∈ r' ∧
        ((fr+4*t+3 : ℕ) : ℤ) ∈ r')) ?_ ?_ ?_ ?_ hnD (by simp only [Expr.cost]; omega)) (by omega) ?_
  · refine ⟨hR.frame fun y hy => ?_,?_,?_,subset_rfl,fun z _ => rfl,fun t ht => absurd ht (by omega)⟩
    · simp only [Function.update_apply,ne_of_lt (show y < 33 by omega),if_false]
    · simp only [Function.update_apply,if_neg (show (32 : ℕ) ≠ 33 by decide)]; exact h32
    · simp only [Function.update_apply,if_neg (show (31 : ℕ) ≠ 33 by decide)]; exact h31
  · rintro j σ' r' hj h33 ⟨Rj,l32,l31,hs,hf,hv⟩
    have e2 : IPR lim σ' r' (v 2) (fr : ℤ) := Rj.ipr 2 (by decide) (by decide) h2
    have e8 : IPR lim σ' r' (v 8) (src : ℤ) := Rj.ipr 8 (by decide) (by decide) h8
    have e33 : IPR lim σ' r' (v 33) (j : ℤ) := IPR.var h33
    have c4 : ((4 : ℕ) : ℤ) ≤ lim.word := by push_cast; exact h4
    have a4j : IPR lim σ' r' (k 4 *' v 33) ((4*j : ℕ) : ℤ) :=
      IPR.mulN (IPR.const (n := 4) c4) e33 (hws _ (by omega))
    obtain ⟨o1,o2,o3,o4,o5,o6,o7⟩ := hO j hj
    obtain ⟨q1,q2⟩ := hA j hj
    refine IEnds.setI (z := ((src+4*j : ℕ) : ℤ)) (IPR.addN e8 a4j (hws _ (by omega))) (by simp only [Expr.cost]; omega)
      fun σ1 a1 oo1 n1 => ?_
    have l33 : σ1.loc 33 = (j : ℤ) := by rw [oo1 33 (by omega)]; exact h33
    have l34 : σ1.loc 34 = ((src+4*j : ℕ) : ℤ) := a1
    have l32' : σ1.loc 32 = ((fr+4*nD : ℕ) : ℤ) := by rw [oo1 32 (by omega)]; exact l32
    have l2' : σ1.loc 2 = (fr : ℤ) := by rw [oo1 2 (by omega)]; exact Rj.reg 2 (by omega) (by omega) h2
    have m1 : σ1.mem = σ'.mem := n1
    have rr : ∀ y, y < 19 → σ1.loc y = σ'.loc y := fun y hy => oo1 y (by omega)
    have hold : ∀ i, 1 ≤ i → i ≤ 3 → σ1.mem (src+4*j+i) = (([0,bP j,rq j,off j] : List ℕ).getD i 0 : ℕ) ∧
        ((src+4*j+i : ℕ) : ℤ) ∈ r' ∧ src+4*j+i < lim.space := by
      intro i h1 h3
      have := hf (src+4*j+i) (Or.inl (by omega))
      rw [m1,this]
      interval_cases i
      · exact ⟨o1,hs o4,by omega⟩
      · exact ⟨o2,hs o5,by omega⟩
      · exact ⟨o3,hs o6,by omega⟩
    have v0 : IPR lim σ1 r' (M (v 32 +' v 33)) (aP j : ℤ) := by
      refine IPR.load (z := fr+4*nD+j) (IPR.addN (IPR.var l32') (IPR.var l33) (hws _ (by omega)))
        (by omega) ?_ (hs q2)
      rw [m1,hf _ (Or.inr (by omega))]; exact q1
    have ad0 := l2weap_cp_addr0 (σ := σ1) (r := r') (fr := fr) (j := j) l2' l33 (by omega) hsw h4
    refine IEnds.storeI (b := fr+4*j) ad0 v0 (by omega) (by simp only [Expr.cost]; omega)
      fun σ2 s2 w2 f2 => ?_
    have l2_1 : σ2.loc 2 = (fr : ℤ) := by rw [s2]; exact l2'
    have l33_1 : σ2.loc 33 = (j : ℤ) := by rw [s2]; exact l33
    have l34_1 : σ2.loc 34 = ((src+4*j : ℕ) : ℤ) := by rw [s2]; exact l34
    obtain ⟨hm1,hl1,hs1⟩ := hold 1 (by omega) (by omega)
    refine IEnds.storeI (b := fr+4*j+1) (l2weap_cp_addr (σ := σ2) (fr := fr) (j := j) (i := 1) l2_1 l33_1 (by omega) hsw h4 (by omega)) (l2weap_cp_load (σ := σ2) (src := src) (j := j) (i := 1) l34_1 hs1 hsw
      (z := ((([0,bP j,rq j,off j] : List ℕ).getD 1 0 : ℕ) : ℤ)) (by rw [f2 _ (by omega)]; exact hm1) (by
        simp only [Set.mem_insert_iff]; exact Or.inr (by tauto))) (by omega) (by simp only [Expr.cost]; omega)
      fun σ3 s3 w3 f3 => ?_
    have l2_2 : σ3.loc 2 = (fr : ℤ) := by rw [s3,s2]; exact l2'
    have l33_2 : σ3.loc 33 = (j : ℤ) := by rw [s3,s2]; exact l33
    have l34_2 : σ3.loc 34 = ((src+4*j : ℕ) : ℤ) := by rw [s3,s2]; exact l34
    obtain ⟨hm2,hl2,hs2⟩ := hold 2 (by omega) (by omega)
    refine IEnds.storeI (b := fr+4*j+2) (l2weap_cp_addr (σ := σ3) (fr := fr) (j := j) (i := 2) l2_2 l33_2 (by omega) hsw h4 (by omega)) (l2weap_cp_load (σ := σ3) (src := src) (j := j) (i := 2) l34_2 hs2 hsw
      (z := ((([0,bP j,rq j,off j] : List ℕ).getD 2 0 : ℕ) : ℤ)) (by rw [f3 _ (by omega),f2 _ (by omega)]; exact hm2) (by
        simp only [Set.mem_insert_iff]; exact Or.inr (by tauto))) (by omega) (by simp only [Expr.cost]; omega)
      fun σ4 s4 w4 f4 => ?_
    have l2_3 : σ4.loc 2 = (fr : ℤ) := by rw [s4,s3,s2]; exact l2'
    have l33_3 : σ4.loc 33 = (j : ℤ) := by rw [s4,s3,s2]; exact l33
    have l34_3 : σ4.loc 34 = ((src+4*j : ℕ) : ℤ) := by rw [s4,s3,s2]; exact l34
    obtain ⟨hm3,hl3,hs3⟩ := hold 3 (by omega) (by omega)
    refine IEnds.storeLP (b := fr+4*j+3) (l2weap_cp_addr (σ := σ4) (fr := fr) (j := j) (i := 3) l2_3 l33_3 (by omega) hsw h4 (by omega)) (l2weap_cp_load (σ := σ4) (src := src) (j := j) (i := 3) l34_3 hs3 hsw
      (z := ((([0,bP j,rq j,off j] : List ℕ).getD 3 0 : ℕ) : ℤ)) (by rw [f4 _ (by omega),f3 _ (by omega),f2 _ (by omega)]; exact hm3) (by
        simp only [Set.mem_insert_iff]; exact Or.inr (by tauto))) (by omega) (by simp only [Expr.cost]; omega)
      fun σ5 s5 w5 f5 => ?_
    have e5 : σ5.loc 33 = (j : ℤ) := by rw [s5,s4,s3,s2]; exact l33
    have hmem5 : ∀ y, y ≠ fr+4*j → y ≠ fr+4*j+1 → y ≠ fr+4*j+2 → y ≠ fr+4*j+3 →
        σ5.mem y = σ'.mem y := fun y a b c d => by rw [f5 y d,f4 y c,f3 y b,f2 y a,m1]
    have x0 : σ5.mem (fr+4*j) = (aP j : ℤ) := by rw [f5 _ (by omega),f4 _ (by omega),f3 _ (by omega),w2]
    have x1 : σ5.mem (fr+4*j+1) = (bP j : ℤ) := by
      rw [f5 _ (by omega),f4 _ (by omega),w3]; rfl
    have x2 : σ5.mem (fr+4*j+2) = (rq j : ℤ) := by rw [f5 _ (by omega),w4]; rfl
    have x3 : σ5.mem (fr+4*j+3) = (off j : ℤ) := by rw [w5]; rfl
    refine ⟨e5,?_,?_,?_,?_,?_,?_⟩
    · exact Rj.frame fun y hy => by
        show Function.update σ5.loc 33 ((j : ℤ)+1) y = _
        rw [Function.update_of_ne (by omega),s5,s4,s3,s2,rr y hy]
    · show Function.update σ5.loc 33 ((j : ℤ)+1) 32 = _
      rw [Function.update_of_ne (by omega),s5,s4,s3,s2,oo1 32 (by omega)]; exact l32
    · show Function.update σ5.loc 33 ((j : ℤ)+1) 31 = _
      rw [Function.update_of_ne (by omega),s5,s4,s3,s2,oo1 31 (by omega)]; exact l31
    · exact hs.trans (fun z hz => by simp only [Set.mem_insert_iff]; tauto)
    · intro z hz
      show σ5.mem z = σ.mem z
      rw [hmem5 z (by omega) (by omega) (by omega) (by omega),hf z (by omega)]
    · intro t ht
      by_cases htj : t = j
      · subst htj
        refine ⟨x0,x1,x2,x3,?_,?_,?_,?_⟩ <;> simp only [Set.mem_insert_iff] <;> tauto
      · have ht' : t < j := by omega
        obtain ⟨y0,y1,y2,y3,z0,z1,z2,z3⟩ := hv t ht'
        have u : ∀ i, i < 4 → σ5.mem (fr+4*t+i) = σ'.mem (fr+4*t+i) := fun i hi =>
          hmem5 _ (by omega) (by omega) (by omega) (by omega)
        refine ⟨by rw [← y0]; exact u 0 (by omega),by rw [← y1]; exact u 1 (by omega),
          by rw [← y2]; exact u 2 (by omega),by rw [← y3]; exact u 3 (by omega),?_,?_,?_,?_⟩ <;>
          simp only [Set.mem_insert_iff] <;> tauto
  · rintro σ' r' - ⟨Rj,l32,l31,hs,hf,hv⟩
    exact ⟨Rj,l32,l31,hs,fun z hz => hf z (by omega),hv⟩
  · rintro j σ' r' hj h33 ⟨Rj,-⟩
    exact Rj.ipr 11 (by decide) (by decide) h11
  · rintro σ' r' ⟨Rq,l32,l31,hs,hf,hv⟩
    exact (h σ' r' Rq l32 l31 hs hf hv).mono (by omega) (fun _ _ h => h)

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
# L2 emit, A panels: the record phase of the body

`l2weapRec` stores `[E+8, pr, bt, lay, B, lt, fr, w]` at `E = v 31`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem l2weap_rec_run {vals : List ℕ} {fr pr bt lay B lt w E : ℕ} {σ : State} {r0 : Set ℤ}
    (hR : L2wpRegsAt vals 19 σ.loc)
    (h2 : vals.getD 2 0 = fr) (h3 : vals.getD 3 0 = pr) (h4 : vals.getD 4 0 = bt)
    (h5 : vals.getD 5 0 = lay) (h6 : vals.getD 6 0 = B) (h7 : vals.getD 7 0 = lt)
    (h9 : vals.getD 9 0 = w) (h31 : σ.loc 31 = (E : ℤ)) (hE : E+8 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d l2weapRec σ r0 120 (fun σ' r' => σ'.loc = σ.loc ∧
      (∀ z, σ'.mem z = if E ≤ z ∧ z < E+8 then
        (([E+8,pr,bt,lay,B,lt,fr,w] : List ℕ).getD (z-E) 0 : ℤ) else σ.mem z) ∧
      r0 ⊆ r' ∧ ∀ i < 8, ((E+i : ℕ) : ℤ) ∈ r') := by
  have hws : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have e31 : ∀ (σ' : State), σ'.loc = σ.loc → σ'.loc 31 = (E : ℤ) := fun σ' h => by rw [h]; exact h31
  have ad : ∀ (i : ℕ) (σ' : State) (r' : Set ℤ), σ'.loc = σ.loc → i < 8 →
      IPR lim σ' r' (v 31 +' k i) ((E+i : ℕ) : ℤ) := fun i σ' r' h hi =>
    IPR.addN (IPR.var (e31 σ' h)) (IPR.const (n := i) (hws _ (by omega))) (hws _ (by omega))
  have rg : ∀ (y w' : ℕ) (σ' : State) (r' : Set ℤ), σ'.loc = σ.loc → 1 ≤ y → y < 19 → vals.getD y 0 = w' →
      IPR lim σ' r' (v y) (w' : ℤ) := fun y w' σ' r' h h1 h2 hw => by
    refine IPR.var ?_; rw [h]; exact hR.reg y h1 h2 hw
  unfold l2weapRec
  refine IEnds.storeI (b := E) (IPR.var h31) (IPR.addN (IPR.var h31) (IPR.const (n := 8) (hws _ (by omega)))
    (hws _ (by omega))) (by omega) (by simp only [Expr.cost]; omega) fun σ1 t1 w1 f1 => ?_
  have s1 : σ1.loc = σ.loc := t1
  refine IEnds.storeI (b := E+1) (ad 1 σ1 _ s1 (by omega)) (rg 3 pr σ1 _ s1 (by omega) (by omega) h3) (by omega) (by simp only [Expr.cost]; omega) fun σ2 t2 w2 f2 => ?_
  have s2 : σ2.loc = σ.loc := t2.trans s1
  refine IEnds.storeI (b := E+2) (ad 2 σ2 _ s2 (by omega)) (rg 4 bt σ2 _ s2 (by omega) (by omega) h4) (by omega) (by simp only [Expr.cost]; omega) fun σ3 t3 w3 f3 => ?_
  have s3 : σ3.loc = σ.loc := t3.trans s2
  refine IEnds.storeI (b := E+3) (ad 3 σ3 _ s3 (by omega)) (rg 5 lay σ3 _ s3 (by omega) (by omega) h5) (by omega) (by simp only [Expr.cost]; omega) fun σ4 t4 w4 f4 => ?_
  have s4 : σ4.loc = σ.loc := t4.trans s3
  refine IEnds.storeI (b := E+4) (ad 4 σ4 _ s4 (by omega)) (rg 6 B σ4 _ s4 (by omega) (by omega) h6) (by omega) (by simp only [Expr.cost]; omega) fun σ5 t5 w5 f5 => ?_
  have s5 : σ5.loc = σ.loc := t5.trans s4
  refine IEnds.storeI (b := E+5) (ad 5 σ5 _ s5 (by omega)) (rg 7 lt σ5 _ s5 (by omega) (by omega) h7) (by omega) (by simp only [Expr.cost]; omega) fun σ6 t6 w6 f6 => ?_
  have s6 : σ6.loc = σ.loc := t6.trans s5
  refine IEnds.storeI (b := E+6) (ad 6 σ6 _ s6 (by omega)) (rg 2 fr σ6 _ s6 (by omega) (by omega) h2) (by omega) (by simp only [Expr.cost]; omega) fun σ7 t7 w7 f7 => ?_
  have s7 : σ7.loc = σ.loc := t7.trans s6
  refine IEnds.storeLP (b := E+7) (ad 7 σ7 _ s7 (by omega)) (rg 9 w σ7 _ s7 (by omega) (by omega) h9) (by omega) (by simp only [Expr.cost]; omega) fun σ8 t8 w8 f8 => ?_
  have s8 : σ8.loc = σ.loc := t8.trans s7
  refine ⟨s8,?_,?_,?_⟩
  · intro z
    by_cases hz : E ≤ z ∧ z < E+8
    · rw [if_pos hz]
      obtain ⟨i,hi,rfl⟩ : ∃ i, i < 8 ∧ z = E+i := ⟨z-E,by omega,by omega⟩
      rw [Nat.add_sub_cancel_left]
      interval_cases i
      · rw [Nat.add_zero,f8 _ (by omega),f7 _ (by omega),f6 _ (by omega),f5 _ (by omega),f4 _ (by omega),f3 _ (by omega),f2 _ (by omega),w1]; rfl
      · rw [f8 _ (by omega),f7 _ (by omega),f6 _ (by omega),f5 _ (by omega),f4 _ (by omega),f3 _ (by omega),w2]; rfl
      · rw [f8 _ (by omega),f7 _ (by omega),f6 _ (by omega),f5 _ (by omega),f4 _ (by omega),w3]; rfl
      · rw [f8 _ (by omega),f7 _ (by omega),f6 _ (by omega),f5 _ (by omega),w4]; rfl
      · rw [f8 _ (by omega),f7 _ (by omega),f6 _ (by omega),w5]; rfl
      · rw [f8 _ (by omega),f7 _ (by omega),w6]; rfl
      · rw [f8 _ (by omega),w7]; rfl
      · rw [w8]; rfl
    · rw [if_neg hz]
      rw [f8 _ (by omega),f7 _ (by omega),f6 _ (by omega),f5 _ (by omega),f4 _ (by omega),f3 _ (by omega),
        f2 _ (by omega),f1 _ (by omega)]
  · intro z hz; simp only [Set.mem_insert_iff]; tauto
  · intro i hi
    simp only [Set.mem_insert_iff]
    interval_cases i <;> simp

set_option maxHeartbeats 8000000 in
theorem l2weap_rec {vals vals' : List ℕ} {fr pr bt lay B lt w E : ℕ} {σ : State} {r0 : Set ℤ}
    {rest : Stmt} {Q : State → Set ℤ → Prop} {T : ℕ}
    (hR : L2wpRegsAt vals 19 σ.loc)
    (h2 : vals.getD 2 0 = fr) (h3 : vals.getD 3 0 = pr) (h4 : vals.getD 4 0 = bt)
    (h5 : vals.getD 5 0 = lay) (h6 : vals.getD 6 0 = B) (h7 : vals.getD 7 0 = lt)
    (h9 : vals.getD 9 0 = w) (h31 : σ.loc 31 = (E : ℤ)) (hE : E+8 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hv' : ∀ y, y < 19 → vals'.getD y 0 = vals.getD y 0)
    (h19 : vals'.getD 19 0 = E+8) (hT : 140 ≤ T)
    (h : ∀ (σ' : State) (r' : Set ℤ), L2wpRegsAt vals' 20 σ'.loc → σ'.loc 31 = (E : ℤ) →
      (∀ z, σ'.mem z = if E ≤ z ∧ z < E+8 then
        (([E+8,pr,bt,lay,B,lt,fr,w] : List ℕ).getD (z-E) 0 : ℤ) else σ.mem z) →
      r0 ⊆ r' → (∀ i < 8, ((E+i : ℕ) : ℤ) ∈ r') → IEnds lim P d rest σ' r' (T-140) Q) :
    IEnds lim P d (l2weapRec ;; .set 19 (v 31 +' k 8) ;; rest) σ r0 T Q := by
  have hws : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  refine IEnds.thenI 120 (l2weap_rec_run hR h2 h3 h4 h5 h6 h7 h9 h31 hE hsw) (by omega) ?_
  rintro σ' r' ⟨hl,hm,hs,hv⟩
  have R1 : L2wpRegsAt vals' 19 σ'.loc := fun y h1 h2' => by
    rw [hl,hv' y h2']; exact hR y h1 h2'
  refine IEnds.setI (z := ((E+8 : ℕ) : ℤ)) (IPR.addN (IPR.var (by rw [hl]; exact h31))
    (IPR.const (n := 8) (hws 8 (by omega))) (hws (E+8) (by omega))) (by simp only [Expr.cost]; omega)
    fun σ1 a1 o1 n1 => ?_
  have R2 : L2wpRegsAt vals' 20 σ1.loc := R1.step (by rw [a1,h19]) o1
  refine (h σ1 r' R2 (by rw [o1 31 (by omega),hl]; exact h31) (fun z => by rw [n1]; exact hm z) hs hv).mono
    (by simp only [Expr.cost]; omega) (fun _ _ h => h)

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
# L2 emit, A panels: the first half of the body

Loads, geometry, allocation, copy of `src'` and the record, up to `.set 19 (E+8)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

/-- The time of the first half. -/
def l2weapT1 (x : OracleInst) (hp : 0 < x.p) (ds : List ℕ) : ℕ :=
  130+200*(pcW x hp+10)+(l2wbAllocTime l2weL ds+60)+(ds.length*90+20)+140

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem l2weap_stage1 {b : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    (hs : 1 ≤ x.s) (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p)
    (hwN : (((2*x.n)^132 : ℕ) : ℤ) ≤ lim.word)
    (hClog : P[b+1]? = some pcClog4Body) (hCeil : P[b+2]? = some pcCeilBody)
    (hb4 : P[b+4]? = some (l2wbAllocBody (b+5) l2weL)) (hb5 : P[b+5]? = some fillBody)
    (hd : d+1 < lim.depth)
    {c : L2weaJobs} {fr E : ℕ} {ds : List ℕ} {rem : ℕ → ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    (hSet : c.Setup lim mem live fr E ds rem)
    {r pr bt lay B lt src w stop : ℕ} {bP rq off : ℕ → ℕ}
    (hkk : c.kk = outer x hp) (hW : c.W = l2Win x hp) (hlt : c.lt = lt)
    {σ : State} (hσ1 : σ.loc 1 = r) (hσ2 : σ.loc 2 = fr) (hσm : σ.mem = mem)
    (m1 : mem (r+1) = pr) (m2 : mem (r+2) = bt) (m3 : mem (r+3) = lay)
    (m4 : mem (r+4) = B) (m5 : mem (r+5) = lt) (m6 : mem (r+6) = src) (m7 : mem (r+7) = w)
    (p1 : mem (pr+1) = c.tab) (p2 : mem (pr+2) = c.nJ)
    (y10 : mem (lay+10) = stop) (c5 : mem (stop+5) = x.s) (c6 : mem (stop+6) = x.p)
    (L1 : ((r+1 : ℕ) : ℤ) ∈ live) (L2 : ((r+2 : ℕ) : ℤ) ∈ live) (L3 : ((r+3 : ℕ) : ℤ) ∈ live)
    (L4 : ((r+4 : ℕ) : ℤ) ∈ live) (L5 : ((r+5 : ℕ) : ℤ) ∈ live) (L6 : ((r+6 : ℕ) : ℤ) ∈ live)
    (L7 : ((r+7 : ℕ) : ℤ) ∈ live) (Lp1 : ((pr+1 : ℕ) : ℤ) ∈ live) (Lp2 : ((pr+2 : ℕ) : ℤ) ∈ live)
    (Ly : ((lay+10 : ℕ) : ℤ) ∈ live) (Lc5 : ((stop+5 : ℕ) : ℤ) ∈ live) (Lc6 : ((stop+6 : ℕ) : ℤ) ∈ live)
    (hs1 : r+7 < lim.space) (hs2 : pr+2 < lim.space) (hs3 : lay+10 < lim.space)
    (hs4 : stop+6 < lim.space) (hprfr : pr+3 ≤ fr)
    (hLc : (l2weL : ℤ) ≤ lim.word)
    (hOld : ∀ j < c.nJ, mem (src+4*j+1) = (bP j : ℤ) ∧ mem (src+4*j+2) = (rq j : ℤ) ∧
      mem (src+4*j+3) = (off j : ℤ) ∧ ((src+4*j+1 : ℕ) : ℤ) ∈ live ∧ ((src+4*j+2 : ℕ) : ℤ) ∈ live ∧
      ((src+4*j+3 : ℕ) : ℤ) ∈ live ∧ src+4*j+3 < fr)
    {rest : Stmt} {Q : State → Set ℤ → Prop} {T : ℕ} (hT : l2weapT1 x hp ds ≤ T)
    (h : ∀ (σ' : State) (r' : Set ℤ),
      L2wpRegsAt (l2weapVals r fr pr bt lay B lt src w c.tab c.nJ stop x.s x.p (mid x hp) (pcW x hp)
        (outer x hp) (l2Win x hp) ++ [E+8]) 20 σ'.loc →
      c.MemMid fr E [E+8,pr,bt,lay,B,lt,fr,w] bP rq off mem live σ'.mem r' →
      IEnds lim P d rest σ' r' (T-l2weapT1 x hp ds) Q) :
    IEnds lim P d (l2weapLoads (l2weapGeo b (
      .set 32 (v 2 +' k 4 *' v 11) ;; .call (b+4) [v 3,v 32] 31 ;; l2weapCopy ;; l2weapRec ;;
      .set 19 (v 31 +' k 8) ;; rest))) σ live T Q := by
  have hl := hSet.layout
  have hsw := hSet.hsw
  have hsp := hSet.hspace
  have hfrr := hSet.hfr
  have hkkp := hSet.hkk
  have hlen := hSet.hlen
  have hws : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hEeq : E = fr+4*ds.length+ds.length+(ds.map (l2weL^·)).sum := by
    rw [hSet.hE,hlen.symm]; unfold l2wbAPtr; rw [List.take_length]
  have hsub0 : live ⊆ live := subset_rfl
  have hEsp : E+8+2*c.kk ≤ lim.space := by omega
  refine l2weap_loads (r := r) (fr := fr) (pr := pr) (bt := bt) (lay := lay) (B := B) (lt := lt)
    (src := src) (w := w) (tab := c.tab) (nD := c.nJ) (stop := stop) (s := x.s) (p := x.p)
    hσ1 hσ2 (by rw [hσm]; exact m1) (by rw [hσm]; exact m2) (by rw [hσm]; exact m3)
    (by rw [hσm]; exact m4) (by rw [hσm]; exact m5) (by rw [hσm]; exact m6) (by rw [hσm]; exact m7)
    (by rw [hσm]; exact p1) (by rw [hσm]; exact p2) (by rw [hσm]; exact y10)
    (by rw [hσm]; exact c5) (by rw [hσm]; exact c6) L1 L2 L3 L4 L5 L6 L7 Lp1 Lp2 Ly Lc5 Lc6
    hs1 hs2 hs3 hs4 hws (by omega) (by clear * - hT; unfold l2weapT1 at hT; generalize pcW x hp = A at hT ⊢; generalize l2wbAllocTime l2weL ds = Z at hT ⊢; omega) (mid x hp) (pcW x hp) (outer x hp)
    (l2Win x hp) ?_
  intro σ1 R1 m1'
  refine l2weap_geo (b := b) (T := T-130) hClog hCeil (by omega) hn hs hFit hwN R1
    (by clear * - hT; unfold l2weapT1 at hT; generalize pcW x hp = A at hT ⊢; generalize l2wbAllocTime l2weL ds = Z at hT ⊢; omega) ?_
  intro σ2 r2 R2 mm2 hr2
  have hmem2 : σ2.mem = mem := mm2.trans (m1'.trans hσm)
  set vals := l2weapVals r fr pr bt lay B lt src w c.tab c.nJ stop x.s x.p (mid x hp) (pcW x hp)
    (outer x hp) (l2Win x hp) with hvals
  have hE' : l2wbAPtr l2weL ds (fr+4*ds.length) ds.length = E := by rw [hSet.hE,hlen]
  have hT' : l2wbAllocTime l2weL ds+60 ≤ T-130-200*(pcW x hp+10) := by
    clear * - hT hlen; unfold l2weapT1 at hT
    generalize pcW x hp = A at hT ⊢; generalize l2wbAllocTime l2weL ds = Z at hT ⊢; omega
  refine l2weap_alloc (vals := vals) (fr := fr) (pr := pr) (tab := c.tab) (ds := ds) (b := b)
    R2 rfl rfl (by show c.nJ = ds.length; omega) hb4 hb5 hd hsw hLc hSet.hw8
    (by rw [hmem2]; exact p1) (by rw [hmem2,hlen]; exact p2) (hr2 Lp1) (hr2 Lp2) (fun j hj => ?_)
    (by omega) (by omega) (by omega) hT' ?_
  · obtain ⟨-,-,⟨-,-,hl3,hm3⟩,-⟩ := hSet.rTab j (by omega)
    refine ⟨by rw [hmem2,hm3,hSet.hds j hj],hr2 hl3⟩
  intro σ3 r3 R3 l31 l32 hr3 hA1 hA2
  have hnD : fr+5*c.nJ ≤ lim.space := by omega
  have hTc : c.nJ*90+20 ≤ T-130-200*(pcW x hp+10)-(l2wbAllocTime l2weL ds+60) := by
    clear * - hT hlen; unfold l2weapT1 at hT
    generalize pcW x hp = A at hT ⊢; generalize l2wbAllocTime l2weL ds = Z at hT ⊢; omega
  refine l2weap_copy (vals := vals) (fr := fr) (src := src) (nD := c.nJ) (aP := c.aP) (bP := bP)
    (rq := rq) (off := off) R3 rfl rfl rfl (by rw [l32,hlen]) l31 hsw (by have := hSet.hw8; omega) hnD
    (fun j hj => ?_) (fun j hj => ?_) hTc ?_
  · obtain ⟨e1,e2,-,-⟩ := hA2 j (by omega)
    rw [hlen] at e1 e2
    exact ⟨by rw [e1,hSet.haP j],e2⟩
  · obtain ⟨o1,o2,o3,o4,o5,o6,o7⟩ := hOld j hj
    have e : ∀ i, i ≤ 3 → σ3.mem (src+4*j+i) = mem (src+4*j+i) := fun i hi => by
      rw [hA1 _ (Or.inl (by omega)),hmem2]
    refine ⟨by rw [e 1 (by omega)]; exact o1,by rw [e 2 (by omega)]; exact o2,
      by rw [e 3 (by omega)]; exact o3,hr3 (hr2 o4),hr3 (hr2 o5),hr3 (hr2 o6),o7⟩
  intro σ4 r4 R4 l32' l31' hr4 hC1 hC2
  have hv' : ∀ y, y < 19 → (vals ++ [E+8]).getD y 0 = vals.getD y 0 := fun y hy => by
    rw [List.getD_append _ _ _ _ (by simp [hvals,l2weapVals]; omega)]
  have h19 : (vals ++ [E+8]).getD 19 0 = E+8 := by simp [hvals,l2weapVals]
  have hT140 : 140 ≤ T-130-200*(pcW x hp+10)-(l2wbAllocTime l2weL ds+60)-(c.nJ*90+20) := by
    clear * - hT hlen; unfold l2weapT1 at hT
    generalize pcW x hp = A at hT ⊢; generalize l2wbAllocTime l2weL ds = Z at hT ⊢; omega
  have hTfin : T - l2weapT1 x hp ds ≤ T-130-200*(pcW x hp+10)-(l2wbAllocTime l2weL ds+60)-(c.nJ*90+20)-140 := by
    clear * - hT hlen; unfold l2weapT1 at hT ⊢
    generalize pcW x hp = A at hT ⊢; generalize l2wbAllocTime l2weL ds = Z at hT ⊢; omega
  refine l2weap_rec (vals := vals) (vals' := vals ++ [E+8]) (fr := fr) (pr := pr) (bt := bt)
    (lay := lay) (B := B) (lt := lt) (w := w) (E := E) R4 rfl rfl rfl rfl rfl rfl rfl
    (by rw [l31',hE']) (by omega) hsw hv' h19 hT140 ?_
  intro σ5 r5 R5 l31'' hm5 hr5 hv5
  refine (h σ5 r5 R5 ?_).mono hTfin (fun _ _ h => h)
  refine L2weaJobs.MemMid.build hSet (hr2.trans hr3) (fun z hz => by rw [hA1 z hz,hmem2]) hA2 hr4 hC1 hC2 hr5
    hm5 hv5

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
# L2 emit, A panels: the second half of the body

Power table, scratch registers, cap table, the job loop and the result register.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

/-- The time of the second half. -/
def l2weapT2 (c : L2weaJobs) : ℕ :=
  45*c.kk+40+60+(c.nJ*(50*c.W+600)+20)+(80+c.time)+20

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem l2weap_stage2 {b : ℕ} {c : L2weaJobs} {fr E : ℕ} {ds : List ℕ} {rem : ℕ → ℕ} {mem : ℕ → ℤ}
    {live : Set ℤ} (hSet : c.Setup lim mem live fr E ds rem)
    {rec : List ℕ} {bP rq off : ℕ → ℕ} {vals' : List ℕ}
    (hl20 : vals'.length = 20) (h2 : vals'.getD 2 0 = fr) (h7 : vals'.getD 7 0 = c.lt)
    (h10 : vals'.getD 10 0 = c.tab) (h11 : vals'.getD 11 0 = c.nJ) (h17 : vals'.getD 17 0 = c.kk)
    (h18 : vals'.getD 18 0 = c.W) (h19 : vals'.getD 19 0 = c.pw)
    (hPj : P[b+3]? = some (l2weajBody (b+6)))
    (hPr : P[b+6]? = some (l2weaRowBody (b+7) (b+8) (b+9)))
    (hPd : P[b+7]? = some l2weaDigBody) (hPa : P[b+8]? = some l2weaActBody)
    (hPf : P[b+9]? = some (l2weaDfsBody (b+9)))
    (hd0 : d < lim.depth) (hdep : ∀ j < c.nJ, d+1+2+c.cap j ≤ lim.depth) (hinn : c.inn = l2wAction.inner) (hinnw : (c.inn : ℤ) ≤ lim.word)
    {σ : State} {r0 : Set ℤ} (hR : L2wpRegsAt vals' 20 σ.loc)
    (hM : c.MemMid fr E rec bP rq off mem live σ.mem r0)
    {T : ℕ} (hT : l2weapT2 c ≤ T) :
    IEnds lim P d (l2weapPow (
      .set 20 (k 0) ;; .set 21 (k 0) ;; .set 22 (v 19 +' k 2 *' v 17) ;;
      .set 23 (v 22 +' k 2 *' v 17) ;; .set 24 (v 23 +' v 18) ;;
      l2weapCap (
        .call (b+3) [v 10,v 11,v 2,v 7,v 24,v 17,v 18,v 19,v 22,v 23,k l2wAction.inner] 40 ;;
        .set 0 (v 19 -' k 8)))) σ r0 T
      (fun σ' r' => σ'.loc 0 = (E : ℤ) ∧ c.Post fr E rec bP rq off mem live σ'.mem r') := by
  have hl := hSet.layout
  have hsw := hSet.hsw
  have hsp := hSet.hspace
  have hkkp := hSet.hkk
  have hws : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hw8 := hSet.hw8
  have hPan : ∀ j < c.nJ, c.aP j+l2weL^c.dep j ≤ E := fun j hj => hSet.aP_le hj
  have hT1 : 45*c.kk+40 ≤ T := by unfold l2weapT2 at hT; omega
  refine l2weap_pow (vals := vals') (kk := c.kk) (pw := c.pw) hR h17 h19 (by omega) hsw hSet.hw
    (by omega) hT1 ?_
  intro σ1 r1 R1 hv hf hs
  have hM1 : c.MemMid fr E rec bP rq off mem live σ1.mem r1 :=
    hM.frame (fun z hz => hf z (Or.inl (by omega))) hs hl.1 hPan
  set vals'' : List ℕ := vals' ++ [0,0,c.pw+2*c.kk,c.pw+2*c.kk+2*c.kk,c.pw+2*c.kk+2*c.kk+c.W] with hvals''
  have g : ∀ y, y < 20 → vals''.getD y 0 = vals'.getD y 0 := fun y hy => by
    rw [hvals'',List.getD_append _ _ _ _ (by omega)]
  have g20 : vals''.getD 20 0 = 0 := by simp [hvals'',List.getD_append_right,hl20]
  have g21 : vals''.getD 21 0 = 0 := by simp [hvals'',List.getD_append_right,hl20]
  have g22 : vals''.getD 22 0 = c.pw+2*c.kk := by simp [hvals'',List.getD_append_right,hl20]
  have g23 : vals''.getD 23 0 = c.pw+2*c.kk+2*c.kk := by simp [hvals'',List.getD_append_right,hl20]
  have g24 : vals''.getD 24 0 = c.pw+2*c.kk+2*c.kk+c.W := by simp [hvals'',List.getD_append_right,hl20]
  have hlen'' : vals''.length = 25 := by simp [hvals'',hl20]
  have R20 : L2wpRegsAt vals'' 20 σ1.loc := fun y h1 h2 => by rw [R1 y h1 h2,g y h2]
  have hw0 : ((0 : ℕ) : ℤ) ≤ lim.word := by omega
  have hw2 : ((2 : ℕ) : ℤ) ≤ lim.word := by omega
  have hT2 : 60 ≤ T-(45*c.kk+40) := by unfold l2weapT2 at hT; omega
  refine l2wp_setR (w := 0) R20 (IPR.const (n := 0) hw0) g20 (by simp only [Expr.cost]; omega)
    fun σ2 R2 n2 => ?_
  refine l2wp_setR (w := 0) R2 (IPR.const (n := 0) hw0) g21 (by simp only [Expr.cost]; omega)
    fun σ3 R3 n3 => ?_
  refine l2wp_setR (w := c.pw+2*c.kk) R3 (IPR.addN (R3.ipr 19 (by decide) (by decide)
    (by rw [g 19 (by omega)]; exact h19)) (IPR.mulN (IPR.const (n := 2) hw2)
    (R3.ipr 17 (by decide) (by decide) (by rw [g 17 (by omega)]; exact h17)) (hws _ (by omega)))
    (hws _ (by omega))) g22 (by simp only [Expr.cost]; omega) fun σ4 R4 n4 => ?_
  refine l2wp_setR (w := c.pw+2*c.kk+2*c.kk) R4 (IPR.addN (R4.ipr 22 (by decide) (by decide) g22)
    (IPR.mulN (IPR.const (n := 2) hw2)
    (R4.ipr 17 (by decide) (by decide) (by rw [g 17 (by omega)]; exact h17)) (hws _ (by omega)))
    (hws _ (by omega))) g23 (by simp only [Expr.cost]; omega) fun σ5 R5 n5 => ?_
  refine l2wp_setR (w := c.pw+2*c.kk+2*c.kk+c.W) R5 (IPR.addN (R5.ipr 23 (by decide) (by decide) g23)
    (R5.ipr 18 (by decide) (by decide) (by rw [g 18 (by omega)]; exact h18)) (hws _ (by omega)))
    g24 (by simp only [Expr.cost]; omega) fun σ6 R6 n6 => ?_
  have m6 : σ6.mem = σ1.mem := by rw [n6,n5,n4,n3,n2]
  have hT3 : c.nJ*(50*c.W+600)+20 ≤ T-(45*c.kk+40)-((k 0).cost+1)-((k 0).cost+1)-((Expr.op Op.add (v 19) (Expr.op Op.mul (k 2) (v 17))).cost+1)-((Expr.op Op.add (v 22) (Expr.op Op.mul (k 2) (v 17))).cost+1)-((Expr.op Op.add (v 23) (v 18)).cost+1) := by
    simp only [Expr.cost]; unfold l2weapT2 at hT; omega
  have hgl : ∀ j < c.nJ, σ6.mem (c.tab+8*j+5) = (c.gp j : ℤ) ∧ ((c.tab+8*j+5 : ℕ) : ℤ) ∈ r1 ∧
      c.tab+8*j+5 < lim.space ∧ σ6.mem (c.gp j+7) = (rem j : ℤ) ∧ ((c.gp j+7 : ℕ) : ℤ) ∈ r1 ∧
      c.gp j+7 < lim.space ∧ (c.tab+8*j+5 < c.ct ∨ c.ct+c.nJ ≤ c.tab+8*j+5) ∧
      (c.gp j+7 < c.ct ∨ c.ct+c.nJ ≤ c.gp j+7) ∧ rem j*c.W/c.kk ≤ c.W+1 ∧
      rem j*c.W ≤ c.W*c.kk+c.kk+c.kk ∧ ((c.W+rem j*c.W+c.kk+4 : ℕ) : ℤ) ≤ lim.word := by
    intro j hj
    obtain ⟨-,-,-,a1,a2,a3,a4⟩ := hSet.rTab j hj
    obtain ⟨b1,b2,b3,b4⟩ := hSet.rRem j hj
    have hr := hSet.hrem j hj
    have hrw : rem j*c.W ≤ c.W*c.kk := by rw [mul_comm c.W]; exact Nat.mul_le_mul_right _ hr
    have hdv : rem j*c.W/c.kk ≤ c.W := Nat.div_le_of_le_mul (by rw [mul_comm c.kk]; exact hrw)
    have hwC := hSet.hwC
    refine ⟨by rw [m6,hM1.low _ a1]; exact a4,hM1.hlive a3,a2,by rw [m6,hM1.low _ b1]; exact b4,
      hM1.hlive b3,b2,Or.inl (by omega),Or.inl (by omega),by omega,by omega,?_⟩
    have : rem j*c.W ≤ c.kk*c.W := by rw [mul_comm c.kk]; exact hrw
    push_cast at hwC ⊢
    have h4 : ((rem j*c.W : ℕ) : ℤ) ≤ ((c.kk*c.W : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h4
    omega
  refine l2weap_cap (vals := vals'') (kk := c.kk) (Win := c.W) (tab := c.tab) (nD := c.nJ) (ct := c.ct)
    (gp := c.gp) (rem := rem) hlen'' R6 (by rw [g 10 (by omega)]; exact h10)
    (by rw [g 11 (by omega)]; exact h11) (by rw [g 17 (by omega)]; exact h17)
    (by rw [g 18 (by omega)]; exact h18) (by rw [g24]; omega) hkkp hgl (by omega) hsw
    hSet.hnJw hT3 ?_
  intro σ7 r7 R7 hct hf hs7
  have hf7 : ∀ z, z < c.ct → σ7.mem z = σ1.mem z := fun z hz => by rw [hf z (Or.inl hz),m6]
  have hM7 : c.MemMid fr E rec bP rq off mem live σ7.mem r7 :=
    hM1.frame (fun z hz => hf7 z (by omega)) hs7 hl.1 hPan
  have hOk : c.Ok lim σ7.mem r7 := by
    refine hSet.toOk (fun z hz => by rw [hf7 z (by omega)]; exact hM1.low z hz) hM7.hlive
      (fun j hj => ?_) (fun i hi => ?_) (fun j hj => ?_)
    · obtain ⟨a,-,-,-,e,-,-,-⟩ := hM7.src j hj
      exact ⟨a,e⟩
    · obtain ⟨e1,e2⟩ := hv i hi
      exact ⟨by rw [hf7 _ (by omega)]; exact e1,hs7 e2⟩
    · obtain ⟨e1,e2⟩ := hct j hj
      exact ⟨by rw [e1,hSet.hcap j],e2⟩
  have hR7 : ∀ y, 1 ≤ y → y < 25 → σ7.loc y = ((vals''.getD y 0 : ℕ) : ℤ) := R7
  have hargs : List.Forall₂ (IPR lim σ7 r7) [v 10,v 11,v 2,v 7,v 24,v 17,v 18,v 19,v 22,v 23,k l2wAction.inner]
      c.args := by
    unfold L2weaJobs.args
    refine .cons (R7.ipr 10 (by decide) (by decide) (by rw [g 10 (by omega)]; exact h10)) (.cons
      (R7.ipr 11 (by decide) (by decide) (by rw [g 11 (by omega)]; exact h11)) (.cons
      (R7.ipr 2 (by decide) (by decide) (by rw [g 2 (by omega),h2,hSet.hsrc])) (.cons
      (R7.ipr 7 (by decide) (by decide) (by rw [g 7 (by omega)]; exact h7)) (.cons
      (R7.ipr 24 (by decide) (by decide) (by rw [g24]; omega)) (.cons
      (R7.ipr 17 (by decide) (by decide) (by rw [g 17 (by omega)]; exact h17)) (.cons
      (R7.ipr 18 (by decide) (by decide) (by rw [g 18 (by omega)]; exact h18)) (.cons
      (R7.ipr 19 (by decide) (by decide) (by rw [g 19 (by omega)]; exact h19)) (.cons
      (R7.ipr 22 (by decide) (by decide) (by rw [g22]; omega)) (.cons
      (R7.ipr 23 (by decide) (by decide) (by rw [g23]; omega)) (.cons ?_ .nil)))))))))) 
    exact IPR.eq (IPR.const (n := l2wAction.inner) (by rw [← hinn]; exact hinnw)) (by rw [← hinn])
  have hI := L2weaJobs.l2weaj_imeets (c := c) (lim := lim) (P := P) (d := d+1) (p := b+3)
    (pRow := b+6) (pDig := b+7) (pAct := b+8) (pDfs := b+9) hOk hPj hPr hPd hPa hPf
    (fun j hj => by have := hdep j hj; omega)
  refine IEnds.callI (x := 40) hI hargs hd0 ?_ ?_
  · simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    unfold l2weapT2 at hT; omega
  rintro ret μ' r' ⟨-,hInv⟩ σ8 a8 o8 n8
  have l19 : σ8.loc 19 = (c.pw : ℤ) := by
    rw [o8 19 (by omega)]; have := R7.reg 19 (by omega) (by omega) (w := c.pw) (by rw [g 19 (by omega)]; exact h19); exact this
  refine IEnds.setLP (IPR.subN (IPR.var l19) (IPR.const (n := 8) (by exact_mod_cast hw8)) (by omega)
    (hws _ (by omega))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; unfold l2weapT2 at hT; omega) fun σ9 a9 o9 n9 => ?_
  refine ⟨by rw [a9]; push_cast [Nat.cast_sub (show 8 ≤ c.pw by omega)]; omega,?_⟩
  rw [n9,n8]
  exact hSet.post hM7 hOk hInv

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
# L2 emit, A panels: the time of the job loop and the second half
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

namespace L2weaJobs

variable {c : L2weaJobs} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {fr E : ℕ} {ds : List ℕ}
  {rem : ℕ → ℕ}

theorem Setup.jobT_le (h : c.Setup lim mem live fr E ds rem) {w : ℕ} (hkk : c.kk ≤ 4*w)
    (hL : 2 ≤ l2weL) {j : ℕ} (hj : j < c.nJ) :
    c.jobT j+20 ≤ 624*l2weL^c.dep j+c.nr j*(1280*w+360) := by
  have hr := l2weapg_rowTime_le c.kk c.W (c.cap j) (h.cap_le hj)
  have hW := h.hWk
  have hlen : ∑ i ∈ Finset.range (c.cap j+1), c.W.choose i ≤ c.S j := h.hlenS j hj
  have hnr := h.hnr j hj
  have hd : c.dep j ≤ l2weL^c.dep j :=
    (Nat.lt_two_pow_self (n := c.dep j)).le.trans (Nat.pow_le_pow_left hL _)
  have h1 : 1 ≤ l2weL^c.dep j := Nat.one_le_pow _ _ (by omega)
  have h2 : c.nr j*(c.rowT j+60) ≤ c.nr j*(1280*w+360+144*c.S j) := by
    refine Nat.mul_le_mul_left _ ?_
    unfold rowT; omega
  have h3 : c.nr j*(1280*w+360+144*c.S j) = c.nr j*(1280*w+360)+144*(c.nr j*c.S j) := by ring
  unfold jobT
  omega

theorem Setup.time_le (h : c.Setup lim mem live fr E ds rem) {w Ent X : ℕ} (hkk : c.kk ≤ 4*w)
    (hL : 2 ≤ l2weL) (hJ : c.nJ ≤ Ent) (hR : ∑ j ∈ Finset.range c.nJ, c.nr j ≤ Ent)
    (hX : ∑ j ∈ Finset.range c.nJ, l2weL^c.dep j ≤ X) :
    l2weapT2 c ≤ 3200*((w+1)*(Ent+1)+X) := by
  have hs : c.time ≤ 624*X+(1280*w+360)*Ent+40 := by
    unfold time
    have h1 := Nat.mul_le_mul_left 624 hX
    have h2 := Nat.mul_le_mul_right (1280*w+360) hR
    rw [Nat.mul_comm (1280*w+360)] at *
    have : ∑ j ∈ Finset.range c.nJ, (c.jobT j+20) ≤
        624*∑ j ∈ Finset.range c.nJ, l2weL^c.dep j+(∑ j ∈ Finset.range c.nJ, c.nr j)*(1280*w+360) := by
      rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j hj => h.jobT_le hkk hL (Finset.mem_range.mp hj)
    omega
  have hW := h.hWk
  have h3 : c.nJ*(50*c.W+600) ≤ Ent*(200*w+600) := Nat.mul_le_mul hJ (by omega)
  unfold l2weapT2
  have e1 : (w+1)*(Ent+1) = w*Ent+w+Ent+1 := by ring
  have e2 : Ent*(200*w+600) = 200*(w*Ent)+600*Ent := by ring
  have e3 : (1280*w+360)*Ent = 1280*(w*Ent)+360*Ent := by ring
  omega

end L2weaJobs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the total time against the entries, the width and the panel work
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem L2weaJobs.Setup.total_le {c : L2weaJobs} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ}
    {fr E : ℕ} {ds : List ℕ} {rem : ℕ → ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (h : c.Setup lim mem live fr E ds rem) {w Ent X Pw : ℕ} (hkk : c.kk ≤ 4*w)
    (hpcW : pcW x hp ≤ 4*w) (hL : 2 ≤ l2weL) (hJ : c.nJ ≤ Ent)
    (hR : ∑ j ∈ Finset.range c.nJ, c.nr j ≤ Ent)
    (hX : ∑ j ∈ Finset.range c.nJ, l2weL^c.dep j ≤ X) (hXP : X ≤ Pw)
    (hAT : l2wbAllocTime l2weL ds ≤ 103*(Pw+1)) :
    l2weapT1 x hp ds+l2weapT2 c ≤ 6000*((w+1)*Ent+w+1+Pw) := by
  have h2 := h.time_le hkk hL hJ hR hX
  have hl := h.hlen
  unfold l2weapT1
  have e : (w+1)*(Ent+1) = (w+1)*Ent+w+1 := by ring
  have h3 : Ent ≤ (w+1)*Ent := Nat.le_mul_of_pos_left _ (by omega)
  rw [e] at h2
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
# L2 emit, A panels: the clock
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem l2weapg_nJ_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {D : List (L2WJob (mid x hp) (outer x hp))}
    (hOut : (outer x hp = 0 ∧ D = []) ∨ ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
      L2WPlanGood x hp hn source plan hW D) :
    D.length ≤ l2wEntries D ∧ ∑ j ∈ Finset.range D.length, l2wepNr D j ≤ l2wEntries D := by
  rcases hOut with ⟨-,rfl⟩|⟨inst,hW,hGood⟩
  · simp [l2wEntries]
  have hpos : ∀ j (h : j < D.length), 0 < D[j].rows.length ∧ 0 < D[j].cols.length := fun j h => by
    have := hGood.2.2.1 ⟨j,h⟩; exact ⟨this.2.1,this.2.2.2.1⟩
  refine ⟨l2wb_len_le_entries D fun J hJ => ?_,?_⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hJ
    exact hpos j hj
  · rw [← l2wep_entries]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    have := (hpos j hj).2
    rw [l2wepNc_eq D j hj]
    exact Nat.le_mul_of_pos_right _ this

theorem l2weapg_pow_sum {M k : ℕ} (D : List (L2WJob M k)) :
    ∑ j ∈ Finset.range D.length, l2weL^l2weapGet D (·.depth) 0 j ≤ (D.map l2wPanelWork).sum := by
  refine le_trans (le_of_eq ?_) (l2wep_pow_le_work D)
  calc ∑ j ∈ Finset.range D.length, l2weL^l2weapGet D (·.depth) 0 j
      = ∑ j ∈ Finset.range D.length, (D[j]?.map fun J => l2weL^J.depth).getD 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.mp hj
        simp [l2weapGet,List.getElem?_eq_getElem this]
    _ = _ := by rw [l2wep_sum_get D (fun J => l2weL^J.depth)]; simp [List.map_map,Function.comp_def]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: `l2weap_clock`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option maxHeartbeats 8000000 in
/-- The two halves of the body fit the clock. -/
theorem l2weap_clock (ps : PlanStage) (hPanel : L2WPanelFits ps.pairC) :
    ∃ (K N : ℕ) (g : List ℕ → ℕ), ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp)))
      (hs : 1 ≤ x.s) (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p)
      (hG : PlanGood x hp plan ps.pairC)
      (hOut : (outer x hp = 0 ∧ D = []) ∨ ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
        L2WPlanGood x hp hn source plan hW D)
      {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {fr E : ℕ} {ds : List ℕ} {rem : ℕ → ℕ}
      {tab src lt kk W inn : ℕ} {rp gp : ℕ → ℕ} {lab : ℕ → Bool → ℕ}
      (hSet : (l2weapJobsOf D tab src lt kk W inn rp gp lab).Setup lim mem live fr E ds rem)
      (hkk : kk = outer x hp) (hds : ds = D.map L2WJob.depth),
      l2weapT1 x hp ds+l2weapT2 (l2weapJobsOf D tab src lt kk W inn rp gp lab) ≤
        h2Clock K N g (foldedScratchOracleTask.pars x) := by
  obtain ⟨K₂,N₂,g₂,h₂⟩ := hPanel
  obtain ⟨K₁,N₁,g₁,h₁⟩ := l2wc_bits 1 ps.pairC
  refine ⟨6000*(K₂+(K₁+2*1)+1),max N₂ (max N₁ 1),
    fun pars => 6000*(g₂ pars+(g₁ pars+h2WMax 1 pars)+1),?_⟩
  intro x _ hp hn source plan D hs hFit hG hOut lim mem live fr E ds rem tab src lt kk W inn rp gp lab
    hSet hkk hds
  set pars := foldedScratchOracleTask.pars x with hpars
  have hpn : parN pars = x.n := rfl
  obtain ⟨hJ,hR⟩ := l2weapg_nJ_le (source := source) (plan := plan) hOut
  have hPW : (D.map l2wPanelWork).sum ≤ h2Clock K₂ N₂ g₂ pars := by
    rcases hOut with ⟨-,hD⟩|⟨inst,hW',hGd⟩
    · subst hD; simp
    · exact h₂ x hp hn source plan hW' D hG hGd
  have hQ : (h2WMax 1 pars+1)*l2wEntries D ≤ h2Clock K₁ N₁ g₁ pars := by
    refine le_trans ?_ (h₁ x hp plan hG)
    refine Nat.mul_le_mul_left _ ?_
    rcases hOut with ⟨-,hD⟩|⟨inst,hW',hGd⟩
    · subst hD; simp [l2wEntries]
    · exact l2wp_entries_le hGd
  have hWc := l2w_wMax_clock 1 pars
  have hadd := l2wb_clock_add K₁ N₁ (2*1) 1 g₁ (h2WMax 1) pars
  have hcomb := l2wb_clock_combine 6000 K₂ N₂ (K₁+2*1) (max N₁ 1) g₂
    (fun pars => g₁ pars+h2WMax 1 pars) pars
  obtain ⟨hM3,hMW,-⟩ := pcLayout_size x hp hn hs hFit
  have hpc : pcW x hp = mid x hp+outer x hp := rfl
  have hw : h2WMax 1 pars = Nat.log 2 x.n+2 := by unfold h2WMax; rw [hpn]; ring
  have h4 : 4*h2WMax 1 pars ≥ pcW x hp := by rw [hw]; omega
  have hT := (hSet.total_le (x := x) (hp := hp) (w := h2WMax 1 pars) (Ent := l2wEntries D)
    (X := (D.map l2wPanelWork).sum) (Pw := (D.map l2wPanelWork).sum)
    (by show kk ≤ _; rw [hkk]; omega) h4 l2weL_ge hJ hR (l2weapg_pow_sum D) le_rfl
    (by rw [hds]; exact l2wep_alloc_time_le D))
  refine hT.trans (le_trans ?_ hcomb)
  refine Nat.mul_le_mul_left _ ?_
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
# L2 emit, A panels: the panel entries from the written rows (`L2WEAAt`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem l2weapg_norr (c : L2weaJobs) {j a cc : ℕ} (hlen : c.len j ≤ c.S j) (hcc : cc < c.S j)
    (hno : ¬ (a < c.nr j ∧ cc < c.len j)) :
    ∀ a' < c.nr j, ¬ c.RR j a' (c.aP j+(a*c.S j+cc)) := by
  intro a' ha' hr
  unfold L2weaJobs.RR L2weaJobs.dst at hr
  obtain ⟨h1,h2⟩ := hr
  rcases Nat.lt_trichotomy a' a with hlt|heq|hgt
  · have := Nat.mul_le_mul_right (c.S j) (show a'+1 ≤ a by omega)
    rw [Nat.add_mul] at this
    omega
  · subst heq; omega
  · have := Nat.mul_le_mul_right (c.S j) (show a+1 ≤ a' by omega)
    rw [Nat.add_mul] at this
    omega

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
  {D : List (L2WJob (mid x hp) (outer x hp))}

theorem l2weapg_aat (hG : L2WPlanGood x hp hn source plan hW D)
    {tab src lt : ℕ} {rp gp : ℕ → ℕ}
    {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {fr E : ℕ} {ds : List ℕ} {rem : ℕ → ℕ}
    (hSet : (l2weapJobsOf D tab src lt (outer x hp) (l2Win x hp) l2wAction.inner rp gp
      (l2weLab x hp hn source)).Setup lim mem live fr E ds rem)
    {rec : List ℕ} {bP rq off : ℕ → ℕ} {μ : ℕ → ℤ} {r' : Set ℤ}
    (hP : (l2weapJobsOf D tab src lt (outer x hp) (l2Win x hp) l2wAction.inner rp gp
      (l2weLab x hp hn source)).Post fr E rec bP rq off mem live μ r') :
    ∀ j : Fin D.length, ∀ a < l2wAction.rows^D[j].depth, ∀ cc < l2wAction.inner^D[j].depth,
      μ ((l2weapJobsOf D tab src lt (outer x hp) (l2Win x hp) l2wAction.inner rp gp
        (l2weLab x hp hn source)).aP j+(a*l2wAction.inner^D[j].depth+cc)) =
        l2wAEntry x hp hn source plan hW D[j] a cc := by
  set c := l2weapJobsOf D tab src lt (outer x hp) (l2Win x hp) l2wAction.inner rp gp
      (l2weLab x hp hn source) with hc
  intro j a ha cc hcc
  have hj : j.val < c.nJ := j.2
  have hdep : c.dep j = D[j].depth := by simp [hc,l2weapJobsOf,l2weapGet,List.getElem?_eq_getElem j.2] <;> rfl
  have hnr : c.nr j = D[j].rows.length := by simp [hc,l2weapJobsOf,l2weapGet,List.getElem?_eq_getElem j.2] <;> rfl
  have hS : c.S j = l2wAction.inner^D[j].depth := by
    unfold L2weaJobs.S; rw [hdep]; rfl
  have hrem : c.cap j = l2wCapOf x hp D[j].grp.rem := by
    simp [hc,l2weapJobsOf,l2weapRem,l2weapGet,List.getElem?_eq_getElem j.2,l2wCapOf] <;> rfl
  have hlen : c.len j = l2wInner x hp hW D[j].grp := by
    unfold L2weaJobs.len l2wInner
    rw [hrem, Fin.sum_univ_eq_sum_range (fun i => (l2Win x hp).choose i)]
    rfl
  obtain ⟨-,-,-,-,-,hzero,hvals⟩ := hP
  by_cases hin : a < D[j].rows.length ∧ cc < l2wInner x hp hW D[j].grp
  · have hv := hvals j hj a (by omega) cc (by omega)
    have hd : c.dst j a = c.aP j+a*(l2wAction.inner^D[j].depth) := by
      unfold L2weaJobs.dst; rw [hS]
    rw [hd] at hv
    rw [show c.aP j+(a*l2wAction.inner^D[j].depth+cc) = c.aP j+a*(l2wAction.inner^D[j].depth)+cc by ring,hv]
    rw [l2wea_entry hW hG j hin.1 hin.2]
    have hact : c.act j a = l2weaActRow x hp hn source D[j] a := by
      simp [hc,L2weaJobs.act,l2weaActRow,l2weapJobsOf,l2weapGet,List.getElem?_eq_getElem j.2,
        List.getD_eq_getElem _ _ hin.1] <;> rfl
    unfold L2weaJobs.vals
    have hWc : c.W = l2Win x hp := rfl
    rw [hact,hrem,hWc,List.getD_eq_getElem _ _ (by rw [l2weaRow_length_inner hW]; exact hin.2)]
    rfl
  · have hl : l2wAEntry x hp hn source plan hW D[j] a cc = 0 := by
      unfold l2wAEntry; exact dif_neg hin
    refine Eq.trans ?_ hl.symm
    have hnb : ¬ (a < c.nr j ∧ cc < c.len j) := by rw [hnr,hlen]; exact hin
    have hSj : c.S j = _ := hS
    have hlS : c.len j ≤ c.S j := hSet.hlenS j hj
    have hq : a*c.S j+cc < l2weL^c.dep j := by
      rw [hdep,l2weL,Nat.mul_pow]
      have h1 := Nat.mul_le_mul_right (l2wAction.inner^D[j].depth) (show a+1 ≤ l2wAction.rows^D[j].depth from ha)
      rw [Nat.add_mul] at h1
      rw [hS]; omega
    have := hzero j hj _ hq (l2weapg_norr c hlS (by rw [hS]; exact hcc) hnb)
    rw [hS] at this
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
# L2 emit, A panels: the post glue (`L2WEPlaced` and the body's `Post` give `L2WEPanels`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2weapg_seg4 {μ : ℕ → ℤ} {a : ℕ} {v0 v1 v2 v3 : ℤ} (h0 : μ a = v0) (h1 : μ (a+1) = v1)
    (h2 : μ (a+2) = v2) (h3 : μ (a+3) = v3) : Seg μ a [v0,v1,v2,v3] := by
  intro i hi
  simp only [List.length_cons,List.length_nil] at hi
  interval_cases i <;> simpa

theorem l2weapg_span4 {L : Set ℤ} {a n : ℕ} (h : ∀ j < n, ((a+4*j : ℕ) : ℤ) ∈ L ∧ ((a+4*j+1 : ℕ) : ℤ) ∈ L ∧
    ((a+4*j+2 : ℕ) : ℤ) ∈ L ∧ ((a+4*j+3 : ℕ) : ℤ) ∈ L) : oracleLightDenseSpan L a (4*n : ℕ) := by
  apply l2wep_span
  intro z h1 h2
  have hz : z-a < 4*n := by push_cast at h2; omega
  obtain ⟨m0,m1,m2,m3⟩ := h ((z-a)/4) (by omega)
  have : (z-a)%4 < 4 := Nat.mod_lt _ (by norm_num)
  have e : a+4*((z-a)/4)+(z-a)%4 = z := by omega
  interval_cases hr : (z-a)%4
  · rwa [show z = a+4*((z-a)/4) by omega]
  · rwa [show z = a+4*((z-a)/4)+1 by omega]
  · rwa [show z = a+4*((z-a)/4)+2 by omega]
  · rwa [show z = a+4*((z-a)/4)+3 by omega]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the post glue
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

theorem l2weapg_panels {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem μ : ℕ → ℤ}
    {live r' : Set ℤ} {r fr E pr bt lt r₀ : ℕ}
    [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} (hG : L2WPlanGood x hp hn source plan hW D)
    {src : ℕ} {aPtr bPtr reqPtr offPtr : ℕ → ℕ}
    (hLaid : L2LaidAt ps lim x hp source plan gh mem live gh.lay) (hLay : gh.lay+11 ≤ r)
    (hrf : r+8 ≤ fr) (hr₀ : r₀ ≤ r)
    (hKept : L2WEKept x hp hn source plan gh.lay D mem live pr bt lt r₀)
    (hAlloc : L2WEAlloc D mem live src r₀ r aPtr bPtr reqPtr offPtr) (hBP : L2WEBPtr D mem bt bPtr)
    (hAp : L2WEApart D src aPtr reqPtr offPtr)
    {tab : ℕ} {rp gp : ℕ → ℕ}
    (hSet : (l2weapJobsOf D tab fr lt (outer x hp) (l2Win x hp) l2wAction.inner rp gp
      (l2weLab x hp hn source)).Setup lim mem live fr E (D.map (·.depth)) (l2weapRem D))
    (hPost : (l2weapJobsOf D tab fr lt (outer x hp) (l2Win x hp) l2wAction.inner rp gp
      (l2weLab x hp hn source)).Post fr E [E+8,pr,bt,gh.lay,
        (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card,lt,fr,
        l2weWid (foldedScratchOracleTask.pars x)] bPtr reqPtr offPtr mem live μ r') :
    L2WEPanels ps lim x hp hn source plan gh μ r' E (E+8) := by
  set c := l2weapJobsOf D tab fr lt (outer x hp) (l2Win x hp) l2wAction.inner rp gp
      (l2weLab x hp hn source) with hc
  have hP2 := hPost
  obtain ⟨hlive,hlow,hrec,hsrc,hspan,hzero,hvals⟩ := hPost
  have hl := hSet.layout
  have hg := hSet.aP_ge
  have hnJ : c.nJ = D.length := rfl
  have hEfr : fr+5*D.length ≤ E := hl.1
  have hsame : ∀ z < fr, μ z = mem z := hlow
  have hAL := hAlloc
  obtain ⟨hAs,hAlow,hAtop,hAspan,hAj⟩ := hAlloc
  have hL : ∀ j : Fin D.length, l2weL^c.dep j = (l2wAction.rows*l2wAction.inner)^D[j].depth := by
    intro j; simp [hc,l2weapJobsOf,l2weapGet,List.getElem?_eq_getElem j.2,l2weL] <;> rfl
  refine ⟨frontierL2Bd_laidTransport hLaid (fun z hz => hsame z (by omega)) hlive,by omega,
    pr,bt,lt,fr,r₀,D,c.aP,bPtr,reqPtr,offPtr,?_,?_,by omega,by omega,
    l2weKept_transport hKept (fun z hz => hsame z (by omega)) hlive,?_,?_,?_,?_⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    have h := (hrec i (by omega)).1
    interval_cases i <;> simpa using h
  · apply l2wep_span
    intro z h1 h2
    have := (hrec (z-E) (by push_cast at h2; omega)).2
    rwa [show E+(z-E) = z by omega] at this
  · -- the allocation
    refine ⟨fun j hj => ?_,by omega,by omega,?_,fun j => ?_⟩
    · obtain ⟨a1,a2,a3,a4,-⟩ := hsrc j hj
      exact l2weapg_seg4 a1 a2 a3 a4
    · refine l2weapg_span4 fun j hj => ?_
      obtain ⟨-,-,-,-,b1,b2,b3,b4⟩ := hsrc j hj
      exact ⟨b1,b2,b3,b4⟩
    · obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := hAj j
      have h1 := hSet.aP_le j.2
      have h2 := hg j
      rw [hL j] at h1
      refine ⟨by omega,h1,by omega,by omega,by omega,by omega,by have e := congrArg (Nat.cast : ℕ → ℤ) (hL j); push_cast at e; rw [← e]; exact hspan j j.2,
        fun i h0 h1 => hlive (o8 i h0 h1),fun i h0 h1 => hlive (o9 i h0 h1)⟩
  · intro j hj
    have := hBP j hj
    rw [hsame (bt+j) ?_]; exact this
    rcases hKept.2.2.2.1 with ⟨-,hD⟩|⟨i,hW',hG',hb,-⟩
    · rw [hD] at hj; simp at hj
    · omega
  · intro i j
    have hAi := hAj i
    have hAjj := hAj j
    have hapart : ∀ i j : Fin D.length, i ≠ j →
        c.aP i+(l2wAction.rows*l2wAction.inner)^D[i].depth ≤ c.aP j ∨
        c.aP j+(l2wAction.rows*l2wAction.inner)^D[j].depth ≤ c.aP i := by
      intro i j hij
      rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt|hgt
      · left; have := hSet.aP_apart i.2 hlt; rwa [hL i] at this
      · right; have := hSet.aP_apart j.2 hgt; rwa [hL j] at this
    obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9⟩ := hAp i j
    have g1 := hg i
    obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := hAi
    obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9⟩ := hAjj
    refine ⟨hapart i j,q2,q3,Or.inr (by omega),Or.inr (by omega),q6,Or.inr (by omega),
      Or.inl (by omega),Or.inl (by omega)⟩
  · rcases hKept.2.2.2.1 with ⟨h0,h1⟩|⟨i,hW',hG',-⟩
    · exact Or.inl ⟨h0,h1⟩
    · refine Or.inr ⟨i,hW',hG',fun j a ha cc hcc => ?_⟩
      exact l2weapg_aat hG' hSet (hP := hP2) j a ha cc hcc

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the run of the body (`l2weapBody_iends`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

theorem l2weapLib_get {P : Program} {b : ℕ} (h : Installed P b (l2weapLib b)) :
    P[b]? = some (l2weapBody b) ∧ P[b+1]? = some pcClog4Body ∧ P[b+2]? = some pcCeilBody ∧
    P[b+3]? = some (l2weajBody (b+6)) ∧ P[b+4]? = some (l2wbAllocBody (b+5) l2weL) ∧
    P[b+5]? = some fillBody ∧ P[b+6]? = some (l2weaRowBody (b+7) (b+8) (b+9)) ∧
    P[b+7]? = some l2weaDigBody ∧ P[b+8]? = some l2weaActBody ∧
    P[b+9]? = some (l2weaDfsBody (b+9)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> [skip; skip; skip; skip; skip; skip; skip; skip; skip; skip]
  all_goals first
    | simpa [l2weapLib] using h 0 (by simp [l2weapLib])
    | simpa [l2weapLib] using h 1 (by simp [l2weapLib])
    | simpa [l2weapLib] using h 2 (by simp [l2weapLib])
    | simpa [l2weapLib] using h 3 (by simp [l2weapLib])
    | simpa [l2weapLib] using h 4 (by simp [l2weapLib])
    | simpa [l2weapLib] using h 5 (by simp [l2weapLib])
    | simpa [l2weapLib] using h 6 (by simp [l2weapLib])
    | simpa [l2weapLib] using h 7 (by simp [l2weapLib])
    | simpa [l2weapLib] using h 8 (by simp [l2weapLib])
    | simpa [l2weapLib] using h 9 (by simp [l2weapLib])

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem l2weapBody_iends {b : ℕ} (hL : Installed P b (l2weapLib b))
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    (hs : 1 ≤ x.s) (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p)
    (hwN : (((2*x.n)^132 : ℕ) : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    {c : L2weaJobs} {fr E : ℕ} {ds : List ℕ} {rem : ℕ → ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    (hSet : c.Setup lim mem live fr E ds rem)
    {r pr bt lay B lt src w stop : ℕ} {bP rq off : ℕ → ℕ}
    (hkk : c.kk = outer x hp) (hW : c.W = l2Win x hp) (hlt : c.lt = lt)
    (hinn : c.inn = l2wAction.inner) (hinnw : (c.inn : ℤ) ≤ lim.word)
    (m1 : mem (r+1) = pr) (m2 : mem (r+2) = bt) (m3 : mem (r+3) = lay)
    (m4 : mem (r+4) = B) (m5 : mem (r+5) = lt) (m6 : mem (r+6) = src) (m7 : mem (r+7) = w)
    (p1 : mem (pr+1) = c.tab) (p2 : mem (pr+2) = c.nJ)
    (y10 : mem (lay+10) = stop) (c5 : mem (stop+5) = x.s) (c6 : mem (stop+6) = x.p)
    (L1 : ((r+1 : ℕ) : ℤ) ∈ live) (L2 : ((r+2 : ℕ) : ℤ) ∈ live) (L3 : ((r+3 : ℕ) : ℤ) ∈ live)
    (L4 : ((r+4 : ℕ) : ℤ) ∈ live) (L5 : ((r+5 : ℕ) : ℤ) ∈ live) (L6 : ((r+6 : ℕ) : ℤ) ∈ live)
    (L7 : ((r+7 : ℕ) : ℤ) ∈ live) (Lp1 : ((pr+1 : ℕ) : ℤ) ∈ live) (Lp2 : ((pr+2 : ℕ) : ℤ) ∈ live)
    (Ly : ((lay+10 : ℕ) : ℤ) ∈ live) (Lc5 : ((stop+5 : ℕ) : ℤ) ∈ live) (Lc6 : ((stop+6 : ℕ) : ℤ) ∈ live)
    (hs1 : r+7 < lim.space) (hs2 : pr+2 < lim.space) (hs3 : lay+10 < lim.space)
    (hs4 : stop+6 < lim.space) (hprfr : pr+3 ≤ fr)
    (hLc : (l2weL : ℤ) ≤ lim.word)
    (hOld : ∀ j < c.nJ, mem (src+4*j+1) = (bP j : ℤ) ∧ mem (src+4*j+2) = (rq j : ℤ) ∧
      mem (src+4*j+3) = (off j : ℤ) ∧ ((src+4*j+1 : ℕ) : ℤ) ∈ live ∧ ((src+4*j+2 : ℕ) : ℤ) ∈ live ∧
      ((src+4*j+3 : ℕ) : ℤ) ∈ live ∧ src+4*j+3 < fr)
    (hdep : ∀ j < c.nJ, d+1+2+c.cap j ≤ lim.depth) :
    IEnds lim P d (l2weapBody b) ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live
      (l2weapT1 x hp ds+l2weapT2 c) fun σ' r' => σ'.loc 0 = (E : ℤ) ∧
        c.Post fr E [E+8,pr,bt,lay,B,lt,fr,w] bP rq off mem live σ'.mem r' := by
  obtain ⟨-,hClog,hCeil,hPj,hb4,hb5,hPr,hPd,hPa,hPf⟩ := l2weapLib_get hL
  unfold l2weapBody
  refine l2weap_stage1 (b := b) (x := x) (hp := hp) (hn := hn) hs hFit hwN hClog hCeil hb4 hb5 hd hSet
    hkk hW hlt (σ := ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩) (by simp [frame]) (by simp [frame]) rfl
    m1 m2 m3 m4 m5 m6 m7 p1 p2 y10 c5 c6 L1 L2 L3 L4 L5 L6 L7 Lp1 Lp2 Ly Lc5 Lc6 hs1 hs2 hs3 hs4 hprfr hLc
    hOld (by omega) ?_
  intro σ' r' hR hM
  refine l2weap_stage2 (b := b) (c := c) (vals' := l2weapVals r fr pr bt lay B lt src w c.tab c.nJ stop x.s x.p
    (mid x hp) (pcW x hp) (outer x hp) (l2Win x hp) ++ [E+8]) hSet (by simp [l2weapVals]) rfl
    (by simp [l2weapVals,hlt]) (by simp [l2weapVals]) (by simp [l2weapVals]) (by simp [l2weapVals,hkk])
    (by simp [l2weapVals,hW]) (by simp [l2weapVals,hSet.hpw]) hPj hPr hPd hPa hPf (by omega) hdep hinn hinnw hR hM
    (by omega)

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
# L2 emit, A panels: the setup of the job loop from the placed state (`l2weap_setup`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open scoped Matrix Polynomial

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The setup of the job loop: the job record built from the plan satisfies `Setup`, given the
kept plan table, the label table, the words and the space of the stage. -/
private theorem span_pt {L : Set ℤ} {a : ℕ} {len : ℤ} (h : oracleLightDenseSpan L a len) {z : ℕ}
    (h1 : a ≤ z) (h2 : (z : ℤ) < a+len) : (z : ℤ) ∈ L := by
  have := h ((z : ℤ)-a) (by omega) (by omega)
  rwa [show (a : ℤ)+((z : ℤ)-a) = z by ring] at this

theorem l2weap_setup {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} [inst : NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))}
    (hG : L2WPlanGood x hp hn source plan hW D) {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ}
    {fr r₀ lay B pr lt : ℕ}
    (hPlan : L2WPlanAt D lay B mem live pr r₀)
    (hLab : L2WELabAt x hp hn source mem live lt r₀) (hr₀ : r₀ ≤ fr)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw8 : (8 : ℤ) ≤ lim.word)
    (hw : ((4^(2*outer x hp) : ℕ) : ℤ) ≤ lim.word)
    (hwC : ((l2Win x hp+outer x hp*l2Win x hp+outer x hp+4 : ℕ) : ℤ) ≤ lim.word)
    (hsp : l2weapE D fr+8+2*outer x hp+2*outer x hp+l2Win x hp+D.length ≤ lim.space) :
    ∃ (tab : ℕ) (rp gp : ℕ → ℕ), mem (pr+1) = (tab : ℤ) ∧ ((pr+1 : ℕ) : ℤ) ∈ live ∧
      (l2weapJobsOf D tab fr lt (outer x hp) (l2Win x hp) l2wAction.inner rp gp
        (l2weLab x hp hn source)).Setup lim mem live fr (l2weapE D fr) (D.map (·.depth))
        (l2weapRem D) := by
  obtain ⟨tab,hpr1,hpr2,htab,rp,gp,hP⟩ := l2weaps_ptrs hPlan
  refine ⟨tab,rp,gp,hpr1,hpr2,?_⟩
  set ds := D.map (·.depth) with hds
  have hlen : ds.length = D.length := List.length_map _
  have hL : ∀ i (h : i < D.length), l2weL^ds[i]'(by rw [hlen]; exact h) =
      (l2wAction.rows*l2wAction.inner)^D[i].depth := by
    intro i h; simp [hds,l2weL]
  have hA0 : l2wbAPtr l2weL ds (fr+4*D.length) 0 = fr+4*D.length+D.length := by
    simp [l2wbAPtr,hlen]
  have hE : l2weapE D fr = l2wbAPtr l2weL ds (fr+4*D.length) D.length := rfl
  have hEfr : fr+4*D.length+D.length ≤ l2weapE D fr := by
    rw [hE,← hA0]; exact l2wbAPtr_mono _ _ _ (Nat.zero_le _)
  have hPan : ∀ j (hj : j < D.length), l2wbAPtr l2weL ds (fr+4*D.length) j+
      (l2wAction.rows*l2wAction.inner)^D[j].depth ≤ l2weapE D fr := by
    intro j hj
    rw [← hL j hj,← l2wbAPtr_succ _ _ _ _ (by rw [hlen]; exact hj),hE]
    exact l2wbAPtr_mono _ _ _ (by omega)
  have hspfr : fr ≤ lim.space := by omega
  have hinn := ev_inner_ge
  have hrows := l2wAction_rows_pos
  have hS : ∀ j (hj : j < D.length), l2wAction.inner^D[j].depth ≤ (l2wAction.rows*l2wAction.inner)^D[j].depth :=
    fun j hj => Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hrows) _
  have hDep : ∀ j (hj : j < D.length), D[j].depth ≤ (l2wAction.rows*l2wAction.inner)^D[j].depth := by
    intro j hj
    have : D[j].depth < (l2wAction.rows*l2wAction.inner)^D[j].depth :=
      Nat.lt_pow_self (by have := Nat.mul_le_mul hrows hinn; omega)
    exact this.le
  have hg : ∀ {α : Type} (f : L2WJob (mid x hp) (outer x hp) → α) (a : α) j (hj : j < D.length),
      l2weapGet D f a j = f D[j] := by
    intro α f a j hj; simp [l2weapGet,List.getElem?_eq_getElem hj]
  have rd : ∀ (z : ℕ) (v : ℤ), mem z = v → ((z : ℕ) : ℤ) ∈ live → z < fr →
      L2weaJobs.Rd0 fr lim mem live z v := fun z v h1 h2 h3 => ⟨h3,by omega,h2,h1⟩
  have hnJ : ∀ j, j < D.length → D.length ≤ lim.space := fun j hj => by omega
  have hSp : ∀ j (hj : j < D.length), (l2wAction.rows*l2wAction.inner)^D[j].depth ≤ lim.space := by
    intro j hj
    have := hPan j hj
    omega
  have hLabN := hLab.1
  have hLabE := hLab.2.1
  have hLabS := hLab.2.2
  refine
    { hlen := hlen
      hds := fun j h => ?_
      hsrc := rfl, haP := fun j => rfl, hE := rfl, hpw := rfl, hdg := rfl, hac := rfl, hct := rfl
      hcap := fun j => rfl
      hnr := fun j hj => ?_
      hkk := Nat.pos_of_ne_zero inst.out
      hWk := hW
      hrem := fun j hj => l2weaps_rem_le hG hj
      hsw := hsw, hw8 := hw8, hw := hw, hwC := hwC
      hinn := by show 1 ≤ l2wAction.inner; omega
      hspace := hsp
      hlenS := fun j hj => ?_
      hSw := fun j hj => ?_
      hcode := fun j hj a ha => ?_
      hst := fun j hj => l2weaps_st_lt hG hj
      hdepw := fun j hj => ?_
      hnJw := ?_
      hfr := ?_
      rTab := fun j hj => ?_
      rRem := fun j hj => ?_
      rGrp := fun j hj => ?_
      rPid := fun j hj a ha => ?_
      rLab := fun j hj a ha => ?_ }
  · have hj : j < D.length := hlen ▸ h
    show ds[j] = l2weapGet D (·.depth) 0 j
    rw [hg (·.depth) 0 j hj]; simp [hds]
  · show l2weapGet D (·.rows.length) 0 j * l2wAction.inner^(l2weapGet D (·.depth) 0 j) ≤
      l2weL^(l2weapGet D (·.depth) 0 j)
    rw [hg (·.depth) 0 j hj]
    exact l2weaps_nr_le hG hj
  · show ∑ i ∈ Finset.range (l2weapRem D j*l2Win x hp/outer x hp+1), (l2Win x hp).choose i ≤
      l2wAction.inner^(l2weapGet D (·.depth) 0 j)
    rw [hg (·.depth) 0 j hj]
    exact l2weaps_len_le hG hj
  · show ((l2wAction.inner^(l2weapGet D (·.depth) 0 j) : ℕ) : ℤ) ≤ lim.word
    rw [hg (·.depth) 0 j hj]
    have := (hS j hj).trans (hSp j hj)
    have h2 : ((l2wAction.inner^D[j].depth : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  · show l2weLab x hp hn source _ _ < 4^(2*outer x hp)
    unfold l2weLab
    rw [two_mul]
    exact l2wKeyCode_lt' _
  · show ((l2weapGet D (·.depth) 0 j : ℕ) : ℤ) ≤ lim.word
    rw [hg (·.depth) 0 j hj]
    have := (hDep j hj).trans (hSp j hj)
    have h2 : ((D[j].depth : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  · show ((D.length : ℕ) : ℤ) ≤ lim.word
    have : D.length ≤ lim.space := by omega
    have h2 : ((D.length : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  · show tab+8*D.length ≤ fr
    omega
  · have hj' : j < D.length := hj
    obtain ⟨⟨e0,l0⟩,⟨e1,l1⟩,⟨e4,l4⟩,⟨e5,l5⟩,-⟩ := hP j hj'
    have hb : tab+8*j+5 < fr := by clear * - htab hr₀ hj'; omega
    have hb0 : tab+8*j < fr := by omega
    have hb1 : tab+8*j+1 < fr := by omega
    have hb4 : tab+8*j+4 < fr := by omega
    exact ⟨rd _ _ e0 l0 hb0,rd _ _ e1 l1 hb1,rd _ _ e4 l4 hb4,rd _ _ e5 l5 hb⟩
  · have hj' : j < D.length := hj
    obtain ⟨-,-,-,-,-,-,-,⟨e7,l7,b7⟩,-⟩ := hP j hj'
    have : gp j+7 < fr := by omega
    exact rd _ _ e7 l7 this
  · have hj' : j < D.length := hj
    obtain ⟨-,-,-,-,-,⟨e5,l5,b5⟩,⟨e6,l6,b6⟩,-,⟨e8,l8,b8⟩⟩ := hP j hj'
    have c5 : gp j+5 < fr := by omega
    have c6 : gp j+6 < fr := by omega
    have c8 : gp j+8 < fr := by omega
    exact ⟨rd _ _ e5 l5 c5,rd _ _ e6 l6 c6,rd _ _ e8 l8 c8⟩
  · have hj' : j < D.length := hj
    obtain ⟨-,-,-,-,hR,-⟩ := hP j hj'
    obtain ⟨e,l,b⟩ := hR a ha
    have : rp j+a < fr := by omega
    exact rd _ _ e l this
  · have hj' : j < D.length := hj
    have ha' : a < D[j].rows.length := by
      have : a < l2weapGet D (·.rows.length) 0 j := ha
      rwa [hg (·.rows.length) 0 j hj'] at this
    have hq := l2weaps_pair_lt hG hj' ha'
    have hpid : l2weapGet D (·.rows.getD a 0) 0 j = D[j].rows[a] := by
      rw [hg (fun x => x.rows.getD a 0) 0 j hj']
      simp [List.getElem?_eq_getElem ha']
    show L2weaJobs.Rd0 fr lim mem live (lt+(l2weapGet D (·.rows.getD a 0) 0 j)*2+
      (if l2weapGet D (·.grp.side) false j then 1 else 0)) (l2weLab x hp hn source (l2weapGet D (·.rows.getD a 0) 0 j)
        (l2weapGet D (·.grp.side) false j))
    rw [hpid]
    have hm := hLabN D[j].rows[a] hq (l2weapGet D (·.grp.side) false j)
    have hlv : ((lt+2*D[j].rows[a]+(if l2weapGet D (·.grp.side) false j then 1 else 0) : ℕ) : ℤ) ∈ live := by
      refine span_pt hLabS (by omega) ?_
      have : (if l2weapGet D (·.grp.side) false j then 1 else 0) ≤ 1 := by split_ifs <;> omega
      push_cast
      have h3 : D[j].rows[a]+1 ≤ x.n*x.n := hq
      have h4 : ((D[j].rows[a] : ℕ) : ℤ)+1 ≤ ((x.n*x.n : ℕ) : ℤ) := by exact_mod_cast h3
      split_ifs <;> push_cast at h4 ⊢ <;> omega
    have e : lt+D[j].rows[a]*2+(if l2weapGet D (·.grp.side) false j then 1 else 0) =
        lt+2*D[j].rows[a]+(if l2weapGet D (·.grp.side) false j then 1 else 0) := by ring
    rw [e]
    refine rd _ _ hm hlv ?_
    have : (if l2weapGet D (·.grp.side) false j then 1 else 0) ≤ 1 := by split_ifs <;> omega
    clear * - hq hLabE hr₀ this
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
# L2 emit, A panels: the need
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The need of the A panels stage. -/
def l2weapNeed (sC kC : ℕ) (pars : List ℕ) : Need :=
  ⟨(2*parN pars)^132+l2weL+100,2*polyBound sC kC pars+20*Nat.log 2 (parN pars)+60,
    4*Nat.log 2 (parN pars)+8⟩

theorem l2weapNeed_poly (sC kC : ℕ) : PolyNeedN (l2weapNeed sC kC) := by
  set s := max (max (sC+3) 7) (133+l2weL+100) with hs
  set k := max (max kC 1) 132 with hk
  refine ⟨s+7,k,fun pars => ?_⟩
  have hN := l2wm_parN_le pars
  have hlg := Nat.log_le_self 2 (parN pars)
  set Q := (pars.map (·+1)).prod with hQ
  have hQ1 : 1 ≤ Q := by omega
  have hPB : ∀ a b, polyBound a b pars = 2^a*Q^b := fun a b => rfl
  have hQk : ∀ b, 1 ≤ b → Q ≤ Q^b := fun b hb => by
    simpa using Nat.pow_le_pow_right hQ1 hb
  have hQ132 : Q^1 ≤ Q^k := Nat.pow_le_pow_right hQ1 (by omega)
  have hQ132' : Q^132 ≤ Q^k := Nat.pow_le_pow_right hQ1 (by omega)
  have hQC : Q^kC ≤ Q^k := Nat.pow_le_pow_right hQ1 (by omega)
  have hp1 : polyBound (s+7) k pars = 128*(2^s*Q^k) := by rw [hPB]; ring
  have hA : 2^s*Q^k ≥ 2^s := Nat.le_mul_of_pos_right _ (by positivity)
  have hnQ : parN pars ≤ Q := by omega
  have hW1 : (2*parN pars)^132 ≤ 2^132*Q^132 := by
    rw [Nat.mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnQ _)
  have hC0 : l2weL+100 < 2^(l2weL+100) := Nat.lt_two_pow_self
  have hP132 : 2^132*Q^132 ≤ 2^s*Q^k := by
    have : 2^132 ≤ 2^s := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.mul_le_mul this hQ132'
  have hP0 : 2^(l2weL+100) ≤ 2^s*Q^k := by
    have : 2^(l2weL+100) ≤ 2^s := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact this.trans hA
  have hPC : polyBound sC kC pars ≤ 2^s*Q^k := by
    rw [hPB]; exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans le_rfl) hQC
  have hQs : Q ≤ 2^s*Q^k := by
    have : 1 ≤ 2^s := Nat.one_le_two_pow
    calc Q ≤ Q^k := by simpa using hQ132
      _ ≤ 2^s*Q^k := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨?_,?_,?_⟩ <;> simp only [l2weapNeed] <;> rw [hp1]
  · have hh : (2*parN pars)^132+l2weL+100 ≤ 2^s*Q^k+2^s*Q^k := by omega
    omega
  · have : 20*Nat.log 2 (parN pars)+60 ≤ 80*Q := by omega
    omega
  · omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the word bounds of the setup
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem l2weapg_words {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) (hWo : l2Win x hp ≤ outer x hp)
    {w : ℕ} (hw : (2*x.n)^132 ≤ w) :
    4^(2*outer x hp) ≤ w ∧ l2Win x hp+outer x hp*l2Win x hp+outer x hp+4 ≤ w ∧
      outer x hp ≤ 4*Nat.log 2 x.n+4 := by
  obtain ⟨h3,hMW,hMP,-,h2p,-⟩ := pcLayout_size x hp hn hs hFit
  have hpc : pcW x hp = mid x hp+outer x hp := rfl
  set o := outer x hp
  set u := (2*x.n)^4 with hu
  have hn2 : 2 ≤ 2*x.n := by omega
  have hu16 : 16 ≤ u := by
    calc 16 = 2^4 := by norm_num
      _ ≤ (2*x.n)^4 := Nat.pow_le_pow_left hn2 4
  have hop : o < u := by
    have : pcW x hp < 2^pcW x hp := Nat.lt_two_pow_self
    omega
  have e1 : u^3 ≤ (2*x.n)^132 := by
    rw [hu,← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have e2 : (2*x.n)^16 ≤ (2*x.n)^132 := Nat.pow_le_pow_right (by omega) (by norm_num)
  refine ⟨?_,?_,by omega⟩
  · have : 4^(2*o) ≤ (2^pcW x hp)^4 := by
      calc 4^(2*o) = 2^(4*o) := by rw [show 4 = 2^2 by norm_num,← pow_mul]; ring_nf
        _ ≤ 2^(4*pcW x hp) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = (2^pcW x hp)^4 := by rw [← pow_mul]; ring_nf
    have h4 : (2^pcW x hp)^4 ≤ ((2*x.n)^4)^4 := Nat.pow_le_pow_left h2p 4
    have : ((2*x.n)^4)^4 = (2*x.n)^16 := by rw [← pow_mul]
    omega
  · have hq : l2Win x hp+o*l2Win x hp+o+4 ≤ (o+1)*(o+1)+3 := by
      have := Nat.mul_le_mul_left o hWo
      nlinarith
    have h5 : (o+1)*(o+1) ≤ u*u := Nat.mul_le_mul (by omega) (by omega)
    have h6 : u*u+3 ≤ u^3 := by nlinarith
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
# L2 emit, A panels: small facts for the final theorem
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem l2weapg_outer_pos {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hs : 1 ≤ x.s)
    (hp1 : 1 < x.p) : 0 < outer x hp := by
  have h2 : 1 < x.s*x.p := lt_of_lt_of_le hp1 (Nat.le_mul_of_pos_left _ hs)
  have hm : 0 < mid x hp := by
    show 0 < Nat.clog 4 (x.s*x.p)
    exact Nat.clog_pos (by norm_num) h2
  have : mid x hp < ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
    rw [Nat.lt_ceil]
    have : (0 : ℝ) < (mid x hp : ℕ) := by exact_mod_cast hm
    linarith
  show 0 < ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ - mid x hp
  omega

theorem l2weapg_E {M k : ℕ} (D : List (L2WJob M k)) (fr : ℕ) :
    l2weapE D fr = fr+5*D.length+((D.map (·.depth)).map (l2weL^·)).sum := by
  unfold l2weapE l2wbAPtr
  rw [show D.length = (D.map (·.depth)).length from (List.length_map _).symm,List.take_length]
  ring

theorem l2weapg_inner_le : l2wAction.inner ≤ l2weL := by
  have := l2wAction_rows_pos
  unfold l2weL; exact Nat.le_mul_of_pos_left _ this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: `frontierL2WE_apanels_done`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

set_option maxHeartbeats 64000000 in
/-- The A panels stage, `type_of% @frontierL2WE_apanels`. -/
theorem frontierL2WE_apanels_done : stub_pi% @APSPResearch.Frontier.frontierL2WE_apanels.stmt := by
  intro ps hPanel
  obtain ⟨sC,kC,hCells⟩ := l2wep_cells ps.pairC
  obtain ⟨K,N,g,hClock⟩ := l2weap_clock ps hPanel
  refine ⟨{
    lib := l2weapLib
    entry := 0
    K := K
    N := N
    g := g
    need := l2weapNeed sC kC
    need_poly := l2weapNeed_poly sC kC
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hLaid,hLay,pr,bt,lt,src,r₀,D,aPtr,bPtr,reqPtr,offPtr,hRec,hSpR,hrf,hr₀,hKept,hAlloc,hBP,hAp,-⟩ :=
    hPre
  obtain ⟨hlp,hpr,hPlan,hPan,hLab⟩ := id hKept
  obtain ⟨⟨hIn,-,-,hFree⟩,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,-⟩ := id hLaid
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hFit := hIn.guard.2
  have hp1 : 1 < x.p := hIn.guard.1.2
  have hPG : PlanGood x hp plan ps.pairC := hLaid.1.2.2.1
  have hopos := l2weapg_outer_pos (hp := hp) hs hp1
  obtain ⟨inst,hW,hG,-⟩ : ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
      L2WPlanGood x hp hn source plan hW D ∧ True := by
    rcases hPan with ⟨h0,-⟩|⟨i,hW,hG,-⟩
    · omega
    · exact ⟨i,hW,hG,trivial⟩
  have hOut : (outer x hp = 0 ∧ D = []) ∨ ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
      L2WPlanGood x hp hn source plan hW D := Or.inr ⟨inst,hW,hG⟩
  set pars := foldedScratchOracleTask.pars x with hpars
  have hpn : parN pars = x.n := rfl
  have hDc := hCells x hp hn source plan D hPG hOut
  rw [← hpars] at hDc
  have hword := hOk.word
  have hcells := hOk.cells
  have hsw := hOk.space
  have hDp := hOk.depth
  simp only [l2weapNeed] at hword hcells hDp
  rw [hpn] at hword hcells hDp
  have hwN : (((2*x.n)^132 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : (2*x.n)^132 ≤ (2*x.n)^132+l2weL+100)) hword
  have hLw : (l2weL : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : l2weL ≤ (2*x.n)^132+l2weL+100)) hword
  obtain ⟨hw4,hwC,hoL⟩ := l2weapg_words (hp := hp) (hn := hn) hs hFit hW
    (w := (2*x.n)^132) le_rfl
  have hW4 : ((4^(2*outer x hp) : ℕ) : ℤ) ≤ lim.word := by
    have : ((4^(2*outer x hp) : ℕ) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by exact_mod_cast hw4
    omega
  have hWC : ((l2Win x hp+outer x hp*l2Win x hp+outer x hp+4 : ℕ) : ℤ) ≤ lim.word := by
    have : ((l2Win x hp+outer x hp*l2Win x hp+outer x hp+4 : ℕ) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by
      exact_mod_cast hwC
    omega
  have hw8 : (8 : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : 8 ≤ (2*x.n)^132+l2weL+100)) hword
  have hE := l2weapg_E D fr
  have hlenD : (D.map (·.depth)).length = D.length := List.length_map _
  have hsp : l2weapE D fr+8+2*outer x hp+2*outer x hp+l2Win x hp+D.length ≤ lim.space := by
    have h5 : 5*D.length ≤ polyBound sC kC pars := by omega
    have hSum : ((D.map (·.depth)).map (l2weL^·)).sum = ((D.map L2WJob.depth).map (l2weL^·)).sum := rfl
    rw [hE,hSum]; omega
  have hr₀' : r₀ ≤ fr := by omega
  obtain ⟨tab,rp,gp,hp1m,hp1l,hSet⟩ := l2weap_setup hG hPlan hLab hr₀' hsw hw8 hW4 hWC hsp
  -- the record and the plan
  have m1 : mem (r+1) = pr := by simpa using hRec 1 (by simp)
  have m2 : mem (r+2) = bt := by simpa using hRec 2 (by simp)
  have m3 : mem (r+3) = gh.lay := by simpa using hRec 3 (by simp)
  have m4 : mem (r+4) = ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ) := by
    simpa using hRec 4 (by simp)
  have m5 : mem (r+5) = lt := by simpa using hRec 5 (by simp)
  have m6 : mem (r+6) = src := by simpa using hRec 6 (by simp)
  have m7 : mem (r+7) = (l2weWid (foldedScratchOracleTask.pars x) : ℤ) := by simpa using hRec 7 (by simp)
  have lr : ∀ i < 8, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hSpR (i : ℤ) (by positivity) (by exact_mod_cast hi); push_cast; exact this
  obtain ⟨tab',hSeg,hSpP,hpt,htr,hSpT,hJ⟩ := hPlan
  have p2 : mem (pr+2) = (D.length : ℤ) := by simpa using hSeg 2 (by simp)
  have lp2 : ((pr+2 : ℕ) : ℤ) ∈ live := by
    have := hSpP 2 (by norm_num) (by norm_num); push_cast; exact this
  have c5 : mem (gh.stop+5) = x.s := by
    have := hCtx 5 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have c6 : mem (gh.stop+6) = x.p := by
    have := hCtx 6 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have ly : ((gh.lay+10 : ℕ) : ℤ) ∈ live := by
    have := hLayL 10 (by norm_num) (by norm_num); push_cast; exact this
  have lc5 : ((gh.stop+5 : ℕ) : ℤ) ∈ live := by
    have := hCtxL 5 (by norm_num) (by norm_num); push_cast; exact this
  have lc6 : ((gh.stop+6 : ℕ) : ℤ) ∈ live := by
    have := hCtxL 6 (by norm_num) (by norm_num); push_cast; exact this
  have hdepth : d+(4*Nat.log 2 x.n+8) ≤ lim.depth := hDp
  have hOld : ∀ j < D.length, mem (src+4*j+1) = (bPtr j : ℤ) ∧ mem (src+4*j+2) = (reqPtr j : ℤ) ∧
      mem (src+4*j+3) = (offPtr j : ℤ) ∧ ((src+4*j+1 : ℕ) : ℤ) ∈ live ∧ ((src+4*j+2 : ℕ) : ℤ) ∈ live ∧
      ((src+4*j+3 : ℕ) : ℤ) ∈ live ∧ src+4*j+3 < fr := by
    intro j hj
    obtain ⟨hAs,hAlow,hAtop,hAspan,hAj⟩ := hAlloc
    have e1 := hAs j hj 1 (by simp)
    have e2 := hAs j hj 2 (by simp)
    have e3 := hAs j hj 3 (by simp)
    simp only [List.getElem_cons_succ,List.getElem_cons_zero] at e1 e2 e3
    have sp : ∀ i < 4, ((src+4*j+i : ℕ) : ℤ) ∈ live := fun i hi =>
      l2wep_span_pt hAspan (src+4*j+i) (by omega) (by push_cast; omega)
    exact ⟨e1,e2,e3,sp 1 (by norm_num),sp 2 (by norm_num),sp 3 (by norm_num),by omega⟩
  have hprfr : pr+3 ≤ fr := by omega
  have key := l2weapBody_iends (P := P) (d := d) (b := base) hInst (x := x) (hp := hp) (hn := hn)
    hs hFit hwN (by omega) hSet (r := r) (pr := pr) (bt := bt) (lay := gh.lay)
    (B := (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card) (lt := lt) (src := src)
    (w := l2weWid (foldedScratchOracleTask.pars x)) (stop := gh.stop) (bP := bPtr) (rq := reqPtr)
    (off := offPtr) rfl rfl rfl rfl
    (le_trans (by exact_mod_cast l2weapg_inner_le) hLw) m1 m2 m3 m4 m5 m6 m7 hp1m p2 h10 c5 c6
    (by simpa using lr 1 (by norm_num)) (by simpa using lr 2 (by norm_num))
    (by simpa using lr 3 (by norm_num)) (by simpa using lr 4 (by norm_num))
    (by simpa using lr 5 (by norm_num)) (by simpa using lr 6 (by norm_num))
    (by simpa using lr 7 (by norm_num)) hp1l lp2 ly lc5 lc6
    (by omega) (by omega) (by omega) (by omega) hprfr hLw hOld
    (fun j hj => by
      have h1 := hSet.cap_le hj
      have h2 := hSet.hWk
      have h3 : (l2weapJobsOf D tab fr lt (outer x hp) (l2Win x hp) l2wAction.inner rp gp
        (l2weLab x hp hn source)).kk ≤ 4*Nat.log 2 x.n+4 := hoL
      omega)
  obtain ⟨σ',t,r',hExec,ht,hloc,hPost⟩ := key
  have hPost' := hPost
  obtain ⟨hlive,hlow,hrec,-⟩ := hPost'
  have hl := hSet.layout
  refine ⟨_,by simpa using (l2weapLib_get hInst).1,σ',t,r',l2weapE D fr,l2weapE D fr+8,
    ht.trans (hClock x hp hn source plan D hs hFit hPG hOut hSet rfl rfl),hExec,hloc,by omega,by omega,
    ?_,by simpa using (hrec 0 (by norm_num)).1,by simpa using (hrec 0 (by norm_num)).2,hlow,?_⟩
  · have hSum : ((D.map (·.depth)).map (l2weL^·)).sum = ((D.map L2WJob.depth).map (l2weL^·)).sum := rfl
    simp only [l2weapNeed]
    rw [hpn,hE,hSum]
    omega
  · exact l2weapg_panels hG hLaid hLay hrf hr₀ hKept hAlloc hBP hAp hSet hPost

end

end Frontier
end APSPResearch


end
