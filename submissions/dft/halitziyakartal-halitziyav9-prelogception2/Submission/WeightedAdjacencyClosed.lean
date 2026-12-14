import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Submission.CostCalculus
import Submission.EngineCost
import Submission.RAM

section


namespace OAI.PowerSaving.GlobalReformulation

open RAM RAM.Ty Finset

universe U V

theorem able_gatherApplyScatter_occurrence {m : Bool} {ι : Type U}
    {env req ans out : Ty} (bank : Bank (some (req, ans)) ι)
    {x : ι → env.T} {y : ι → out.T} {n Wcount Wscatter : ι → ℕ}
    {requests : ι → ℕ → req.T} {answers : ι → ℕ → ans.T} {Wgather : ι → ℕ → ℕ}
    (count : Can m bank.B env w x n Wcount)
    (countSmall : Small bank.B n)
    (gather : Can m (fun d : During n => bank.B d.i) (p env w) req
      (fun d => (x d.i, d.j)) (fun d => requests d.i d.j) (fun d => Wgather d.i d.j))
    (scatter : Can m bank.B (p env (a ans)) out
      (fun i => (x i, Tape.tab (n i) (answers i))) y Wscatter)
    (charge : ι → ℕ → ℕ) (handlerDegree : ℕ)
    (calls : ∀ i j, j < n i →
      (bank.use i (requests i j)).OK (answers i j)
        (charge i j) (bank.cap handlerDegree i)) :
    Able m bank env out x y
      (fun i => Wcount i + n i + (∑ j ∈ range (n i), Wgather i j) + Wscatter i)
      (fun i => ∑ j ∈ range (n i), charge i j) := by
  have call : Able m (bank.comap (During.i (n:=n))) req ans (fun d => requests d.i d.j)
      (fun d => answers d.i d.j) (fun _ => 0) (fun d => charge d.i d.j) :=
    ⟨.call, 1, handlerDegree, fun d => (calls d.i d.j d.hj).tick (by dsimp only; omega)⟩
  have body := (Able.of_can (b := bank.comap (During.i (n:=n))) gather).comp call
  exact ((Able.tab (Wb := fun i j => Wgather i j + 0) (Zb := fun i j => 0 + charge i j)
      (Able.of_can count) body countSmall).save (Able.of_can scatter)).mono
    (fun i => by simp) (fun i => by simp)



end OAI.PowerSaving.GlobalReformulation

end

section


namespace Pro8.CubeCommutator

open scoped BigOperators

variable {I X R : Type*} [Fintype I] [CommRing R]

def action (move : I → X → X) (coefficient : I → X → R)
    (input : X → R) (x : X) : R :=
  ∑ i, coefficient i x * input (move i x)

theorem double_commutator (move : I → X → X) (coefficient : I → X → R)
    (f g input : X → R) (x : X) :
    f x * (g x * action move coefficient input x)
      - f x * action move coefficient (fun y => g y * input y) x
      - g x * action move coefficient (fun y => f y * input y) x
      + action move coefficient (fun y => g y * (f y * input y)) x =
    ∑ i, coefficient i x * (f x - f (move i x)) *
      (g x - g (move i x)) * input (move i x) := by
  simp only [action, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

section Cube

variable [DecidableEq I]







end Cube

end Pro8.CubeCommutator


end

section


namespace Pro8.WeightedAdjacency
open Finset OAI.PowerSaving OAI.PowerSaving.RAM
noncomputable section

abbrev Line := ℕ → ℂ
abbrev Edges := ℕ → ℕ → ℂ
abbrev Diagonals := ℂ × ℂ

def flip (x j : ℕ) := x ^^^ (2^j)
def subset (n : ℕ) (w : Line) (x : ℕ) :=
  ∑ i ∈ range n, if x.testBit i then w i else 0
def unity : Line := fun _ => 1
def factors (n : ℕ) (w : Line) (x : ℕ) : Diagonals := (subset n w x,subset n unity x)
def adj (n : ℕ) (edge : Edges) (f : Line) (x : ℕ) :=
  ∑ j ∈ range n, edge x j * f (flip x j)
def weighted (n : ℕ) (edge : Edges) (w f : Line) (x : ℕ) :=
  ∑ j ∈ range n, w j * (edge x j * f (flip x j))

theorem valid_flip {n x j : ℕ} (hx : x < 2^n) (hj : j<n) : flip x j < 2^n :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hj)

theorem delta {n j : ℕ} (hj : j<n) (w : Line) (x : ℕ) :
    subset n w x - subset n w (flip x j) =
      if x.testBit j then w j else -w j := by
  rw [subset,subset,←sum_sub_distrib,sum_eq_single_of_mem j (mem_range.mpr hj)]
  · simp only [flip,Nat.testBit_xor,Nat.testBit_two_pow,decide_true,Bool.xor_true]
    cases x.testBit j <;> simp
  · intro k _ h
    simp [flip,Nat.testBit_xor,h.symm]

theorem edge_weight {n j : ℕ} (hj : j<n) (w : Line) (x : ℕ) :
    (subset n w x - subset n w (flip x j)) *
      (subset n unity x - subset n unity (flip x j)) = w j := by
  rw [delta hj,delta hj]
  split <;> simp [unity]

def feed (d : Diagonals) (j : ℕ) (v : ℂ) : ℂ :=
  if j=0 then v else if j=1 then d.1*v else if j=2 then d.2*v else (d.1*d.2)*v
def input (n : ℕ) (w f : Line) (j x : ℕ) : ℂ := feed (factors n w x) j (f x)
def combine (d : Diagonals) (q₀ q₁ q₂ q₃ : ℂ) : ℂ :=
  d.1*d.2*q₀ - d.2*q₁ - d.1*q₂ + q₃
def answer (n : ℕ) (edge : Edges) (w f : Line) (j : ℕ) :=
  adj n edge (input n w f j)

private theorem action_eq (n : ℕ) (e : Edges) (f : Line) (x : ℕ) :
    CubeCommutator.action (fun i : Fin n => fun y => flip y i.val) (fun i y => e y i.val) f x =
      adj n e f x :=
  Fin.sum_univ_eq_sum_range (fun j => e x j * f (flip x j)) _

theorem four (n : ℕ) (edge : Edges) (w f : Line) (x : ℕ) :
    combine (factors n w x) (answer n edge w f 0 x) (answer n edge w f 1 x)
      (answer n edge w f 2 x) (answer n edge w f 3 x) =
      weighted n edge w f x := by
  have h := CubeCommutator.double_commutator (fun i : Fin n => fun y => flip y i.val)
    (fun i y => edge y i.val) (subset n unity) (subset n w) f x
  simp only [action_eq,←mul_assoc] at h
  unfold combine factors answer input
  simp [feed,mul_comm (subset n w x) (subset n unity x)]
  apply h.trans
  rw [weighted,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [←edge_weight j.isLt w x]
  ring

def ordinary : Edges := fun _ _ => 1
def signed : Edges := fun x j => (-1)^((∑ i ∈ range j, if x.testBit i then 1 else 0) : ℕ)



theorem subset_step (n : ℕ) (w : Line) (x : ℕ) (hx : x<2^(n+1)) :
    subset (n+1) w x = subset n w (x%2^n) + if x/2^n=0 then 0 else w n := by
  have lo (i : ℕ) (hi : i∈range n) :
      (if (x%2^n).testBit i then w i else 0) = if x.testBit i then w i else 0 := by
    simp [Nat.testBit_mod_two_pow,mem_range.mp hi]
  rw [subset,subset,sum_range_succ,sum_congr rfl lo]
  have bound : x/2^n<2 := by
    rw [pow_succ] at hx
    exact Nat.div_lt_of_lt_mul hx
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.mod_eq_of_lt bound]
  simp only [decide_eq_true_eq]
  have cases2 (r : ℕ) (h : r<2) : r=0 ∨ r=1 := by omega
  rcases cases2 _ bound with h|h <;> simp [h]

end
end Pro8.WeightedAdjacency

end

section


namespace Pro8.WeightedAdjacency
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 1200000
universe U

abbrev diagTy := p sc sc
def table (n : ℕ) (v : Line) := Tape.tab (2^n) (factors n v)

theorem pair_step (n : ℕ) (v : Line) {x : ℕ} (hx : x<2^(n+1)) :
    factors (n+1) v x =
      let p := factors n v (x%2^n)
      if x/2^n=0 then p else (p.1+v n,p.2+1) := by
  rw [factors,subset_step n v x hx,subset_step n unity x hx]
  split <;> simp [factors,unity, *]

variable {mode : Bool} {ι : Type U} {b : Bench mode ι} {n : ι → ℕ} {v : ι → Line}

theorem prepare_table (hn : b.FreeWord n) (hw : Small b.size fun i => 2^n i)
    (hv : b.Moves (fun _ => 0) (a sc) fun i => Tape.tab (n i) (v i)) :
    b.Moves (fun i => 2^n i) (a diagTy) fun i => table (n i) (v i) := by
  let acc (i : ι) (k : ℕ) := table k (v i)
  let C := b.climbs n (a diagTy) acc
  let E := FreeReads.climbs (t := a diagTy) b n acc
  have init : b.Moves (fun _ => 0) (a diagTy) (fun i => acc i 0) := by
    have c : b.Moves (fun _ => 1) (a diagTy)
        (fun _ => Tape.tab 1 fun _ => (0,0)) :=
      arrayNow (t := diagTy) (.wc 1) (fun _ _ => (0,0)) (Can.zero.pair Can.zero)
    exact (c.weaken (Dom.const _ 1)).congr fun i =>
      tape_congr_sized fun j _ => by simp [factors,subset]
  refine geometricLoop (t := a diagTy) 2 (by decide) acc hn init ?_
  have read := tokenNow (t := a diagTy) b n acc
  have size : Small C.size (fun d => 2^d.j) :=
    (hw.reindex During.i).mono fun d => Nat.pow_le_pow_right (by decide) d.hj.le
  have old : C.FreeWord (fun d => 2^d.j) := ⟨(Can.len read size).toPoly _,size⟩
  have next : C.FreeWord (fun d => 2^(d.j+1)) :=
    (old.mul (.wc 2)).congr fun _ => (pow_succ ..).symm
  let count (d : During n) := 2^(d.j+1)
  let D := C.scan count
  let F := FreeReads.scan C count
  have t : C.FreeWord During.j := climbIndex (t := a diagTy) hn acc
  have x : D.FreeWord During.j := scanIndex next
  have prior := old.transfer F
  have bit := x.div prior
  have idx := x.residue prior
  have word : D.Moves (fun _ => 0) sc (fun e => v e.i.i e.i.j) :=
    Can.pick (t := sc) (n := fun e : During count => n e.i.i) (fun e => v e.i.i)
      (hv.transfer (F.next E)) (t.transfer F).toMoves fun e => e.i.hj
  have diag : D.Moves (fun _ => 0) diagTy
      (fun e => factors e.i.j (v e.i.i) (e.j%2^e.i.j)) :=
    Can.pick (t := diagTy) (n := fun e : During count => 2^e.i.j) (fun e => factors e.i.j (v e.i.i))
      (read.transfer F) idx.toMoves fun _ => Nat.mod_lt _ (Nat.pow_pos (by decide))
  have cell := bit.toMoves.branch diag ((diag.fst.add word).pair (diag.snd.add Can.one))
  exact arrayNow (t := diagTy) next (fun d => factors (d.j+1) (v d.i))
    (cell.congr fun e => (pair_step _ _ e.hj).symm)

theorem weighted_input {cl : Paint} {f : ι → Line} {r : ι → ℕ}
    (len : b.FreeWord (fun i => 2^n i))
    (ht : b.Moves (fun _ => 0) (a diagTy) (fun i => table (n i) (v i)))
    (hr : b.FreeWord r)
    (hf : b.Moves (fun _ => 0) (a (c cl)) (fun i => Tape.tab (2^n i) (f i))) :
    b.Moves (fun i => 2^n i) (a (c cl))
      (fun i => Tape.tab (2^n i) (input (n i) (v i) (f i) (r i))) := by
  let N i := 2^n i
  let D := b.scan N
  let E := FreeReads.scan b N
  have k := scanIndex len
  have a := Can.pick (n := fun e : During N => N e.i) (t := diagTy)
    (fun e => factors (n e.i) (v e.i)) (ht.transfer E) k.toMoves fun e => e.hj
  have x := Can.pick (n := fun e : During N => N e.i) (t := c cl)
    (fun e => f e.i) (hf.transfer E) k.toMoves fun e => e.hj
  have j : D.FreeWord (fun e => r e.i) := hr.transfer E
  have low := (j.sub (.wc 1)).toMoves.branch (a.fst.mul x)
    ((j.sub (.wc 2)).toMoves.branch (a.snd.mul x) ((a.fst.mul a.snd).mul x))
  exact arrayNow (t := c cl) len (fun i => input (n i) (v i) (f i) (r i))
    ((j.toMoves.branch x low).congr fun e => by
      change (if r e.i=0 then _ else if r e.i-1=0 then _ else if r e.i-2=0 then _ else _) =
        feed _ (r e.i) _
      unfold feed
      split_ifs <;> first | rfl | omega)

end
end Pro8.WeightedAdjacency

end

section


namespace Pro8.WeightedAdjacency
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 1800000
universe U

abbrev ary (cl : Paint) := a (c cl)
abbrev ports (cl : Paint) (hdr : Ty) : Port := some (p hdr (ary cl),ary cl)
abbrev resultTy (cl : Paint) := p (ary cl) (ary cl)
def result (n : ℕ) (e : Edges) (v x y : Line) :=
  (Tape.tab (2^n) x, Tape.tab (2^n) fun j => y j + weighted n e v x j)

def response (n : ℕ) (e : Edges) (v x : Line) (j : ℕ) :=
  Tape.tab (2^n) (answer n e v x j)
def request {hdr : Ty} (h : hdr.T) (n : ℕ) (v x : Line) (j : ℕ) :=
  (h,Tape.tab (2^n) (input n v x j))

variable {mode : Bool} {cl : Paint} {ι : Type U} {b : Bench mode ι}
  {hdr : Ty} {n : ι → ℕ} {v x y : ι → Line} {e : ι → Edges}

theorem scatter (len : b.FreeWord (fun i => 2^n i))
    (ht : b.Moves (fun _ => 0) (a diagTy) (fun i => table (n i) (v i)))
    (hx : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (2^n i) (x i)))
    (hy : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (2^n i) (y i)))
    (hq : b.Moves (fun _ => 0) (a (ary cl))
      (fun i => Tape.tab 4 (response (n i) (e i) (v i) (x i)))) :
    b.Moves (fun i => 2^n i) (resultTy cl) (fun i => result (n i) (e i) (v i) (x i) (y i)) := by
  let N i := 2^n i
  let D := b.scan N
  let E := FreeReads.scan b N
  have k := scanIndex len
  have d := Can.pick (t := diagTy) (n := fun t : During N => N t.i)
    (fun t => factors (n t.i) (v t.i)) (ht.transfer E) k.toMoves fun t => t.hj
  have z := Can.pick (t := c cl) (n := fun t : During N => N t.i)
    (fun t => y t.i) (hy.transfer E) k.toMoves fun t => t.hj
  have q (j : ℕ) (hj : j<4) : D.Moves (fun _ => 0) (c cl)
      (fun t => answer (n t.i) (e t.i) (v t.i) (x t.i) j t.j) := by
    have a := Can.pick (t := ary cl) (n := fun _ => 4)
      (fun i => response (n i) (e i) (v i) (x i)) hq (Can.wc j) (fun _ => hj)
    exact Can.pick (t := c cl) (n := fun t : During N => N t.i)
      (fun t => answer (n t.i) (e t.i) (v t.i) (x t.i) j)
      (Moves.transfer a E) k.toMoves fun t => t.hj
  have cell := (((d.fst.mul d.snd).mul (q 0 (by decide))).sub
    (d.snd.mul (q 1 (by decide)))).sub (d.fst.mul (q 2 (by decide)))
  exact hx.anyCost.pair (arrayNow (t := c cl) len
    (fun i j => y i j + weighted (n i) (e i) (v i) (x i) j)
    ((z.add (cell.add (q 3 (by decide)))).congr
      fun t => congrArg (fun r => y t.i t.j + r) (four ..)))

abbrev ctx {r : Port} (mode : Bool) (bank : Bank r ι) {s : Ty} (u : ι → s.T) :
    Bench mode ι := ⟨bank.B,s,u⟩

variable {s : Ty} {bank : Bank (ports cl hdr) ι} {u : ι → s.T} {head : ι → hdr.T}

theorem prepared (hw : Small bank.B (fun i => 2^n i))
    (hh : (ctx mode bank u).Moves (fun _ => 0) hdr head)
    (ht : (ctx mode bank u).Moves (fun _ => 0) (a diagTy) (fun i => table (n i) (v i)))
    (hx : (ctx mode bank u).Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (2^n i) (x i)))
    (hy : (ctx mode bank u).Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (2^n i) (y i)))
    (fee : ι → ℕ → ℕ) (D : ℕ)
    (calls : ∀ i j, j<4 → (bank.use i (request (hdr := hdr) (head i) (n i) (v i) (x i) j)).OK
      (response (n i) (e i) (v i) (x i) j) (fee i j) (bank.cap D i)) :
    Able mode bank s (resultTy cl) u (fun i => result (n i) (e i) (v i) (x i) (y i))
      (fun i => 5*2^n i+4) (fun i => ∑ j ∈ range 4, fee i j) := by
  let b := ctx mode bank u
  let k (_ : ι) := 4
  let E := FreeReads.scan b k
  have width : b.FreeWord (fun i => 2^n i) := ⟨(Can.len ht hw).toPoly _,hw⟩
  have count : b.FreeWord k := .wc 4
  have row := weighted_input (cl := cl) (n := fun t : During k => n t.i)
    (v := fun t => v t.i) (f := fun t => x t.i) (width.transfer E)
    (ht.transfer E) (scanIndex count) (hx.transfer E)
  have gather := (hh.transfer E).anyCost.pair row
  let q i := Tape.tab 4 (response (n i) (e i) (v i) (x i))
  let F := FreeReads.extend (t := a (ary cl)) b q
  have out := scatter (b := b.extend (a (ary cl)) q) (cl := cl) (n := n) (v := v) (e := e)
    (x := x) (y := y) (width.transfer F) (ht.transfer F) (hx.transfer F)
    (hy.transfer F) (newestMoves (t := a (ary cl)) b q)
  have act := GlobalReformulation.able_gatherApplyScatter_occurrence
    (m := mode) (x := u) (n := k) (Wcount := fun _ => 0)
    (Wgather := fun i _ => 2^n i) (Wscatter := fun i => 2^n i)
    (requests := fun i => request (hdr := hdr) (head i) (n i) (v i) (x i))
    (answers := fun i => response (n i) (e i) (v i) (x i))
    bank count.toMoves count.small gather out fee D calls
  exact act.mono (fun i => by simp [k]; omega) fun _ => le_rfl

theorem weighted_paid (hn : (ctx mode bank u).FreeWord n)
    (hw : Small bank.B (fun i => 2^n i))
    (hh : (ctx mode bank u).Moves (fun _ => 0) hdr head)
    (hv : (ctx mode bank u).Moves (fun _ => 0) (a sc) (fun i => Tape.tab (n i) (v i)))
    (hx : (ctx mode bank u).Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (2^n i) (x i)))
    (hy : (ctx mode bank u).Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (2^n i) (y i)))
    (fee : ι → ℕ → ℕ) (D : ℕ)
    (calls : ∀ i j, j<4 → (bank.use i (request (hdr := hdr) (head i) (n i) (v i) (x i) j)).OK
      (response (n i) (e i) (v i) (x i) j) (fee i j) (bank.cap D i)) :
    Able mode bank s (resultTy cl) u (fun i => result (n i) (e i) (v i) (x i) (y i))
      (fun i => 6*2^n i+4) (fun i => ∑ j ∈ range 4, fee i j) := by
  let b := ctx mode bank u
  let t i := table (n i) (v i)
  let F := FreeReads.extend (t := a diagTy) b t
  have make := Able.of_can (b := bank) (prepare_table (v := v) hn hw hv)
  have go := prepared (mode := mode) (s := p s (a diagTy))
    (bank := bank) (u := fun i => (u i,t i)) (head := head) (e := e) (n := n) (v := v)
    (x := x) (y := y) hw (hh.transfer F) (newestMoves (t := a diagTy) b t)
    (hx.transfer F) (hy.transfer F) fee D calls
  exact (make.save go).mono (fun _ => by omega) (fun _ => by simp)

end
end Pro8.WeightedAdjacency

end

section


namespace Pro8.WeightedAdjacency
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 1500000

theorem xor_one (x : ℕ) : x ^^^ 1 = 1-x%2 + 2*(x/2) := by
  have he := Nat.mod_add_div (x ^^^ 1) (2^1)
  rw [Nat.xor_mod_two_pow,Nat.xor_div_two_pow,pow_one,
    show 1%2=1 by decide,show 1/2=0 by decide,Nat.xor_zero] at he
  have hb : x%2=0 ∨ x%2=1 := by omega
  rcases hb with h|h <;> rw [h] at he ⊢ <;> exact he.symm

def changed (x p : ℕ) := x%p + p*(1-x/p%2 + 2*(x/p/2))

theorem changed_eq (x j : ℕ) : changed x (2^j) = flip x j := by
  have h := Nat.mod_add_div (x ^^^ 2^j) (2^j)
  rw [Nat.xor_mod_two_pow,Nat.xor_div_two_pow,Nat.mod_self,
    Nat.div_self (Nat.pow_pos (by decide)),Nat.xor_zero,xor_one] at h
  exact h

def orientation (negative : Bool) := if negative then signed else ordinary
def advance (negative : Bool) (r : ℕ) (z : ℂ) :=
  if negative then (if r=0 then z else -z) else z

theorem phase_step (negative : Bool) (x j : ℕ) :
    advance negative (x/2^j%2) (orientation negative x j) =
      orientation negative x (j+1) := by
  cases negative
  · rfl
  · simp only [advance,orientation,ite_true,signed,sum_range_succ,pow_add,
      Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
    have hb (x : ℕ) : x%2=0 ∨ x%2=1 := by omega
    rcases hb (x/2^j) with h|h <;> simp [h]

def state (negative : Bool) (f : Line) (x j : ℕ) :=
  ((2^j : ℕ),orientation negative x j,adj j (orientation negative) f x)

abbrev stateTy (cl : Paint) := p w (p sc (c cl))

universe U
variable {mode : Bool} {cl : Paint} {ι : Type U} {b : Bench mode ι} {n x : ι → ℕ}
  {f : ι → Line}

theorem direct_cell (negative : Bool) (hn : b.FreeWord n)
    (hw : Small b.size fun i => 2^n i)
    (hx : b.FreeWord x) (hxlt : ∀ i, x i<2^n i)
    (hf : b.Moves (fun _ => 0) (ary cl) fun i => Tape.tab (2^n i) (f i)) :
    b.Moves n (c cl) fun i => adj (n i) (orientation negative) (f i) (x i) := by
  let v i := state negative (f i) (x i)
  let C := b.climbs n (stateTy cl) v
  let E := FreeReads.climbs (t := stateTy cl) b n v
  have init : b.Moves (fun _ => 0) (stateTy cl) (fun i => v i 0) := by
    exact ((Can.wc 1).pair (Can.one.pair (Can.zero (cl := cl)))).congr
      fun i => by cases negative <;> simp [v,state,orientation,ordinary,signed,adj]
  have tk : C.Moves (fun _ => 0) (stateTy cl) (fun d => v d.i d.j) :=
    tokenNow (t := stateTy cl) b n v
  have size : Small C.size (fun d => 2^d.j) :=
    (hw.reindex During.i).mono fun d => Nat.pow_le_pow_right (by decide) d.hj.le
  have p0 : C.FreeWord (fun d => 2^d.j) := ⟨tk.fst.toPoly _,size⟩
  have row := hx.transfer E
  have q := row.div p0
  have r := q.residue (.wc 2)
  have hi := (WordIn.wc 1).sub r
  have bit := (row.residue p0).add (p0.mul (hi.add ((WordIn.wc 2).mul (q.div (.wc 2)))))
  have addr : C.FreeWord (fun d => flip (x d.i) d.j) := bit.congr fun _ => changed_eq ..
  have data := Can.pick (t := c cl) (n := fun d : During n => 2^n d.i)
    (fun d => f d.i) (hf.transfer E) addr.toMoves
    (fun d => valid_flip (hxlt _) d.hj)
  have next : C.Moves (fun _ => 0) sc (fun d => orientation negative (x d.i) (d.j+1)) := by
    have step : C.Moves (fun _ => 0) sc
        (fun d => advance negative (x d.i/2^d.j%2) (orientation negative (x d.i) d.j)) := by
      cases negative
      · exact tk.snd.fst
      · exact r.toMoves.branch tk.snd.fst
          ((Can.zero.sub tk.snd.fst).congr fun _ => zero_sub _)
    exact step.congr fun _ => phase_step ..
  have last := tk.snd.snd.add (tk.snd.fst.mul data)
  have total : C.Moves (fun _ => 0) (c cl)
      (fun d => adj (d.j+1) (orientation negative) (f d.i) (x d.i)) :=
    last.congr fun d => (sum_range_succ _ _).symm
  have body : C.Moves (fun _ => 0) (stateTy cl) (fun d => v d.i (d.j+1)) :=
    ((p0.mul (.wc 2)).toMoves.congr fun _ => (pow_succ ..).symm).pair (next.pair total)
  have act := repeatM (t := stateTy cl) (u := fun _ _ => 0) hn v init body
  exact act.snd.snd.mono fun _ => by simp

abbrev Base := ℕ × Line
def basic (i : Base) := (i.1,Tape.tab (2^i.1) i.2)
def directFee (n : ℕ) := (n+1)*2^n

theorem direct (mode : Bool) (cl : Paint) (negative : Bool) :
    Can mode (fun i : Base => 2^i.1) (p w (ary cl)) (ary cl) basic
      (fun i => Tape.tab (2^i.1) (adj i.1 (orientation negative) i.2))
      (fun i => directFee i.1) := by
  let b : Bench mode Base := ⟨fun i => 2^i.1,p w (ary cl),basic⟩
  let N (i : Base) := 2^i.1
  let E := FreeReads.scan b N
  have hw : Small b.size N := Small.self _
  have n : b.FreeWord Prod.fst :=
    ⟨Can.first.toPoly _,hw.mono fun _ => Nat.lt_two_pow_self.le⟩
  have f : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N i) i.2) := Can.second
  have len : b.FreeWord N := ⟨(Can.len f hw).toPoly _,hw⟩
  have cell := direct_cell (b := b.scan N) (cl := cl) (f := fun d => d.i.2) negative
    (n.transfer E) (hw.reindex During.i) (scanIndex len) (fun d => d.hj) (f.transfer E)
  exact (arrayM (t := c cl) (u := fun i _ => i.1) len
    (fun i => adj i.1 (orientation negative) i.2) cell).mono fun i => by
      simp [N,directFee,Nat.succ_mul,Nat.mul_comm,Nat.add_comm]

theorem signed_direct (mode : Bool) (cl : Paint) :
    Can mode (fun i : Base => 2^i.1) (p w (ary cl)) (ary cl) basic
      (fun i => Tape.tab (2^i.1) (adj i.1 signed i.2)) (fun i => directFee i.1) :=
  direct mode cl true


end
end Pro8.WeightedAdjacency

end

section


namespace Pro8.JointSelector
open Finset
noncomputable section
universe u v
variable {I : Type u} [Fintype I] {R : Type v} [Ring R]

structure Chart (I : Type u) (R : Type v) [Ring R] where
  height : ℕ
  factor : ℕ → I → R
  tag : ℕ → I → R
  weight : I → R
  separate : ∀ p q i j, p < q → Commute (factor p i) (factor q j)
  tt : ∀ d e i j, d < e → e < height → Commute (tag d i) (tag e j)
  tf : ∀ d p i j, d < height → Commute (tag d i) (factor p j)
  tw : ∀ d i j, d < height → Commute (tag d i) (weight j)
  wf : ∀ p i j, Commute (weight i) (factor p j)
  square : ∀ d i, d < height → tag d i * tag d i = 1
  skew : ∀ d i j, d < height → i ≠ j → tag d i * tag d j = -(tag d j * tag d i)

variable (c : Chart I R)






omit [Fintype I] in
section






end

omit [Fintype I] in
theorem exchange {x z : R} (g h : R) (hz : Commute x h) :
    g * x * (h * z) = g * h * (x * z) := by
  rw [mul_assoc,←mul_assoc x,hz.eq,mul_assoc,mul_assoc]

theorem matched_on {E : Type*} (g x : I → R) (s : Finset E) (project : E → I) (y : E → R)
    (sq : ∀ i, g i * g i = 1)
    (sk : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (gx : ∀ i j, Commute (g i) (x j))
    (gy : ∀ i e, e ∈ s → Commute (g i) (y e))
    (xy : ∀ i e, e ∈ s → Commute (x i) (y e)) :
    let A := ∑ i, g i * x i
    let B := ∑ e ∈ s, g (project e) * y e
    A * B + B * A = 2 * ∑ e ∈ s, x (project e) * y e := by
  dsimp only
  rw [mul_sum, sum_mul, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [sum_mul, mul_sum, ← sum_add_distrib, sum_eq_single_of_mem (project e) (mem_univ _)]
  · rw [exchange _ _ (gx _ _).symm, exchange _ _ (gy _ e he).symm,
      sq, one_mul, one_mul, (xy _ e he).eq, two_mul]
  · intro i _ hi
    rw [exchange _ _ (gx _ _).symm, exchange _ _ (gy _ e he).symm,
      sk _ _ hi, neg_mul, (xy _ e he).eq, neg_add_cancel]

theorem matched (g x y : I → R)
    (sq : ∀ i, g i * g i = 1) (sk : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (gx : ∀ i j, Commute (g i) (x j)) (gy : ∀ i j, Commute (g i) (y j))
    (xy : ∀ i j, Commute (x i) (y j)) :
    (∑ i, g i * x i) * (∑ i, g i * y i) + (∑ i, g i * y i) * (∑ i, g i * x i) =
      (∑ i, x i * y i) + (∑ i, x i * y i) := by
  simpa only [id_eq, two_mul] using
    matched_on g x univ id y sq sk gx (fun i j _ => gy i j) (fun i j _ => xy i j)


end
end Pro8.JointSelector

end

section


namespace Pro8.JointSelector
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 1600000
universe u v

abbrev Line := ℕ → ℂ
abbrev Op := Module.End ℂ Line
abbrev ary (cl : Paint) := a (c cl)

variable {mode : Bool} {cl : Paint} {ι : Type u} {hdr hdr' s : Ty} {r : Port}
  {bank : Bank r ι} {u : ι → s.T}
  {N : ι → ℕ} {x y z : ι → Line} {v : ι → hdr.T} {w' : ι → hdr'.T}
  {b : Bench mode ι} {A B C : ι → Op}

theorem average (len : Small b.size N)
    (hx : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N i) (x i)))
    (hy : b.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N i) (y i)))
    (hz : ∀ i j, x i j + y i j = z i j + z i j) :
    b.Moves N (ary cl) (fun i => Tape.tab (N i) (z i)) := by
  have n : b.FreeWord N := ⟨(Can.len hx len).toPoly _,len⟩
  let E := FreeReads.scan b N
  have j := scanIndex n
  have a := Can.pick (t := c cl) (n := fun t : During N => N t.i)
    (fun t => x t.i) (hx.transfer E) j.toMoves fun t => t.hj
  have c' := Can.pick (t := c cl) (n := fun t : During N => N t.i)
    (fun t => y t.i) (hy.transfer E) j.toMoves fun t => t.hj
  have h : (b.scan N).Moves (fun _ => 0) sc (fun _ => ((1:ℂ)+1)⁻¹) :=
    (Can.one.add Can.one).inv fun _ => by norm_num
  refine arrayNow (t := c cl) n z ((h.mul (a.add c')).congr fun t => ?_)
  rw [hz,one_add_one_eq_two,←two_mul,inv_mul_cancel_left₀ (by norm_num)]

abbrev antimix (mode : Bool) (bank : Bank r ι) {s : Ty} (u : ι → s.T) :
    Bench mode ι := ⟨bank.B,s,u⟩

def Act (mode : Bool) (cl : Paint) (bank : Bank r ι) (N : ι → ℕ)
    {hdr : Ty} (v : ι → hdr.T) (x y : ι → Line) (work fee : ι → ℕ) : Prop :=
  Able mode bank (p hdr (ary cl)) (ary cl) (fun i => (v i,Tape.tab (N i) (x i)))
    (fun i => Tape.tab (N i) (y i)) work fee

theorem receive (hv : (antimix mode bank u).Moves (fun _ => 0) hdr v)
    (hx : (antimix mode bank u).Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N i) (x i)))
    {cost work : ι → ℕ} (ok : Act mode cl bank N (hdr := hdr) v x y work cost) :
    Able mode bank s (ary cl) u (fun i => Tape.tab (N i) (y i)) work cost := by
  exact ((Able.of_can (hv.pair hx)).comp ok).mono (fun _ => by simp) fun _ => by simp

theorem twice (hv : (antimix mode bank u).Moves (fun _ => 0) hdr v)
    (hw : (antimix mode bank u).Moves (fun _ => 0) hdr' w')
    (hx : (antimix mode bank u).Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N i) (x i)))
    {work₁ work₂ cost₁ cost₂ : ι → ℕ}
    (one : Act mode cl bank N (hdr := hdr) v x y work₁ cost₁)
    (two : Act mode cl bank N (hdr := hdr') w' y z work₂ cost₂) :
    Able mode bank s (ary cl) u (fun i => Tape.tab (N i) (z i))
      (fun i => work₁ i + work₂ i) (fun i => cost₁ i + cost₂ i) := by
  let b := antimix mode bank u
  let t i := Tape.tab (N i) (y i)
  let E := FreeReads.extend (t := ary cl) b t
  have second := receive (mode := mode) (s := p s (ary cl))
    (u := fun i => (u i,t i)) (hw.transfer E) (newestMoves (t := ary cl) b t) two
  exact (receive hv hx one).save second

theorem anticommutatorAble (len : Small bank.B N)
    (hv : (antimix mode bank u).Moves (fun _ => 0) hdr v)
    (hw : (antimix mode bank u).Moves (fun _ => 0) hdr' w')
    (hx : (antimix mode bank u).Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (N i) (x i)))
    (eq : ∀ i, A i * B i + B i * A i = C i + C i)
    {W₀ W₁ W₂ W₃ f₀ f₁ f₂ f₃ : ι → ℕ}
    (a : Act mode cl bank N (hdr := hdr') w' x (fun i => B i (x i)) W₀ f₀)
    (b : Act mode cl bank N (hdr := hdr) v (fun i => B i (x i))
      (fun i => A i (B i (x i))) W₁ f₁)
    (c : Act mode cl bank N (hdr := hdr) v x (fun i => A i (x i)) W₂ f₂)
    (e : Act mode cl bank N (hdr := hdr') w' (fun i => A i (x i))
      (fun i => B i (A i (x i))) W₃ f₃) :
    Able mode bank s (ary cl) u (fun i => Tape.tab (N i) (C i (x i)))
      (fun i => W₀ i + W₁ i + W₂ i + W₃ i + N i)
      (fun i => f₀ i + f₁ i + f₂ i + f₃ i) := by
  have pair := (twice hw hv hx a b).fork (twice hv hw hx c e)
  have finish := average (cl := cl) (N := N)
    (x := fun i => A i (B i (x i))) (y := fun i => B i (A i (x i))) (z := fun i => C i (x i))
    (b := ⟨bank.B,p (ary cl) (ary cl),
      fun i => (Tape.tab (N i) (A i (B i (x i))),Tape.tab (N i) (B i (A i (x i))))⟩)
    (mode := mode) len Can.first Can.second
    (fun i j => congrArg (fun f : Op => f (x i) j) (eq i))
  exact (pair.comp (Able.of_can finish)).mono (fun _ => by omega) fun _ => by omega

end
end Pro8.JointSelector

end

section
set_option linter.all false


namespace OAI
namespace PowerSaving.EngineRecursion

noncomputable section

universe U V W


section

open RAM Ty
structure Desc {Job : Type V} {Form : Type W} {s t : Ty}
    (enc : Job → T s) (res : Job → T t) (shape : Job → Form)
    (allowed : Job → Job → Prop) where
  job : Job
  run : Handler (some (s,t))
  price : Form → ℕ
  room : ℕ
  ok : ∀ c,allowed job c → (run (enc c)).OK (res c) (price (shape c)) room

def descBank {Job : Type V} {Form : Type W} {s t : Ty}
    {enc : Job → T s} {res : Job → T t} {shape : Job → Form}
    {allowed : Job → Job → Prop} (bd : Job → ℕ) :
    Bank (some (s,t)) (Desc enc res shape allowed) :=
  ⟨fun D => bd D.job,fun D => D.room,fun D => D.run⟩

theorem closed_of_body {Job : Type V} {Form : Type W} {s t : Ty} {mode : Bool}
    {enc : Job → T s} {res : Job → T t} (shape : Job → Form)
    (allowed : Job → Job → Prop) (requests : Form → Multiset Form)
    (Inv : Job → Prop) (bd localWork fuel : Job → ℕ) (rank cost : Form → ℕ)
    (body : Able mode ((descBank (enc:=enc) (res:=res) (shape:=shape)
        (allowed:=allowed) bd).comap
        (fun D : {D : Desc enc res shape allowed // Inv D.job} => D.1)) s t
      (fun D => enc D.1.job) (fun D => res D.1.job)
      (fun D => localWork D.1.job)
      (fun D => ((requests (shape D.1.job)).map D.1.price).sum))
    (hchild : ∀ j,Inv j → ∀ c,allowed j c →
      Inv c ∧ rank (shape c)<rank (shape j) ∧ bd c≤bd j)
    (hstep : ∀ j,Inv j → localWork j+1+
      ((requests (shape j)).map cost).sum≤cost (shape j))
    (hfuel : Can mode (fun j : {j // Inv j} => bd j.1) s w
      (fun j => enc j.1) (fun j => fuel j.1) (fun j => cost (shape j.1)))
    (hrank : ∀ j,Inv j → rank (shape j)<fuel j)
    (hsmall : Small (fun j : {j // Inv j} => bd j.1) (fun j => fuel j.1))
    {ι : Type U} (x : ι → Job) (hx : ∀ i,Inv (x i)) :
    Can mode (fun i => bd (x i)) s t (fun i => enc (x i))
      (fun i => res (x i)) (fun i => cost (shape (x i))) := by
  obtain ⟨f,C,d,hf⟩ := body
  let step := f.run
  let base := (Code.inert (r:=none) (m:=mode) s t).run ()
  have deep : ∀ N j,Inv j → rank (shape j)<N →
      (depthRun base step N (enc j)).OK (res j) ((C+1)*cost (shape j))
        (max ((bd j+2)^d) N) := by
    intro N
    induction N with
    | zero => intro j _ h;exact absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro j hj hr
      let D : Desc enc res shape allowed :=
        ⟨j,depthRun base step N,fun a => (C+1)*cost a,max ((bd j+2)^d) N,
          fun c hc => by
            obtain ⟨hc1,hc2,hc3⟩ := hchild j hj c hc
            exact (ih c hc1 (by omega)).mono le_rfl
              (max_le_max (Nat.pow_le_pow_left (by omega) d) le_rfl)⟩
      have h := hf ⟨D,hj⟩
      have hs := hstep j hj
      have hsum : ((requests (shape j)).map (fun a => (C+1)*cost a)).sum=
          (C+1)*((requests (shape j)).map cost).sum := Multiset.sum_map_mul_left
      refine ((h.mono le_rfl ?_).pay (t:=1) (le_max_right _ _)).mono ?_ le_rfl
      · show max ((bd j+2)^d) (max ((bd j+2)^d) N)≤max ((bd j+2)^d) (N+1)
        exact max_le (le_max_left _ _) (max_le (le_max_left _ _)
          (le_max_of_le_right (Nat.le_succ N)))
      · show C*(localWork j+1)+
          ((requests (shape j)).map (fun a => (C+1)*cost a)).sum+1≤
            (C+1)*cost (shape j)
        rw [hsum]
        have hh := Nat.mul_le_mul_left (C+1) hs
        rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at hh
        have hl : C*(localWork j+1)+1≤(C+1)*localWork j+(C+1) := by
          rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
          omega
        omega
  obtain ⟨e,he⟩ := hsmall
  have run : Can mode (fun j : {j // Inv j} => bd j.1) (p w s) t
      (fun j => (fuel j.1,enc j.1)) (fun j => res j.1) (fun j => cost (shape j.1)) :=
    ⟨Code.descend (Code.inert s t) f,C+2,d+e,fun j => by
      have h := deep (fuel j.1) j.1 j.2 (hrank j.1 j.2)
      refine ((h.mono le_rfl (max_le_max le_rfl (le_refl (fuel j.1)))).pay (t:=1)
        (le_max_right _ _)).mono ?_ ?_
      · show (C+1)*cost (shape j.1)+1≤(C+2)*(cost (shape j.1)+1)+0
        rw [Nat.add_zero,Nat.mul_add,Nat.mul_one]
        have hh := Nat.mul_le_mul_right (cost (shape j.1)) (show C+1≤C+2 by omega)
        omega
      · show max ((bd j.1+2)^d) (fuel j.1)≤max ((bd j.1+2)^(d+e)) 0
        exact le_max_of_le_left (max_le
          (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
          ((he j).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))))⟩
  exact (((hfuel.fork (Can.id (W:=fun _ => 0))).pipe run).weaken
    (by simpa only [Nat.add_zero] using
      (Dom.two (fun j : {j // Inv j} => cost (shape j.1))))).reindex (fun i => (⟨x i,hx i⟩ : {j // Inv j}))


end
end
end PowerSaving.EngineRecursion
end OAI


end

section

namespace Pro8.CliffordCNOT
open Finset Pro8.WeightedAdjacency
noncomputable section
set_option maxHeartbeats 1200000

theorem signs (x i j : ℕ) :
    signed (WeightedAdjacency.flip x i) j = if i<j then -signed x j else signed x j := by
  induction j with
  | zero => simp [signed]
  | succ j ih =>
    have step (y : ℕ) : signed y (j+1) =
        signed y j * (if y.testBit j then -1 else 1) := by
      rw [signed,signed,sum_range_succ,pow_add]
      split <;> simp
    rw [step,step,ih]
    by_cases h : i=j
    · subst i
      simp only [WeightedAdjacency.flip,Nat.testBit_xor,Nat.testBit_two_pow,decide_true,Bool.xor_true]
      cases x.testBit j <;> simp
    · have eq : (WeightedAdjacency.flip x i).testBit j=x.testBit j := by simp [WeightedAdjacency.flip,Nat.testBit_xor,h]
      rw [eq]
      split_ifs <;> first | omega | ring

theorem clifford (x j k : ℕ) :
    signed x j * signed (WeightedAdjacency.flip x j) k + signed x k * signed (WeightedAdjacency.flip x k) j =
      if j=k then 2 else 0 := by
  rw [signs,signs]
  rcases lt_trichotomy j k with h|h|h
  · rw [ite_eq_left h,ite_eq_right h.not_gt,ite_eq_right h.ne]; ring
  · subst k
    have hs : signed x j * signed x j = 1 := by
      rw [←sq,signed,←pow_mul,Nat.mul_comm,pow_mul]
      norm_num
    simp [hs]
    norm_num
  · rw [ite_eq_right h.not_gt,ite_eq_left h,ite_eq_right h.ne']; ring

theorem flip_comm (x j k : ℕ) : WeightedAdjacency.flip (WeightedAdjacency.flip x j) k = WeightedAdjacency.flip (WeightedAdjacency.flip x k) j := by
  rw [WeightedAdjacency.flip,WeightedAdjacency.flip,WeightedAdjacency.flip,WeightedAdjacency.flip,Nat.xor_assoc,Nat.xor_assoc,Nat.xor_comm (2^j)]

variable {α : Type}




abbrev Plane := ℕ → Line


end
end Pro8.CliffordCNOT

end

section

namespace Pro8.JordanWigner
open Finset Pro8.WeightedAdjacency Pro8.CliffordCNOT
noncomputable section
set_option maxHeartbeats 1600000
universe u

abbrev Op := Module.End ℂ Line

def generator (a j : ℕ) : Op where
  toFun f x := signed (x / 2^a) j * f (WeightedAdjacency.flip x (a+j))
  map_add' f g := by funext x; exact mul_add _ _ _
  map_smul' z f := by funext x; exact mul_left_comm _ z _

def gamma := generator 0

theorem apply (a j : ℕ) (f : Line) (x : ℕ) :
    generator a j f x = signed (x/2^a) j * f (WeightedAdjacency.flip x (a+j)) := rfl

theorem shift (x a i : ℕ) :
    WeightedAdjacency.flip x (a+i) / 2^a = WeightedAdjacency.flip (x/2^a) i := by
  rw [WeightedAdjacency.flip,Nat.xor_div_two_pow,pow_add,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  rfl

theorem square (a j : ℕ) : generator a j * generator a j = 1 := by
  apply LinearMap.ext
  intro f
  funext x
  rw [Module.End.mul_apply,Module.End.one_apply,apply,apply,shift,signs,ite_eq_right (lt_irrefl j)]
  have unit : signed (x/2^a) j * signed (x/2^a) j = 1 := by
    rw [←sq,signed,←pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  rw [←mul_assoc,unit,one_mul]
  simp [WeightedAdjacency.flip,Nat.xor_assoc]

theorem skew (a i j : ℕ) (h : i ≠ j) :
    generator a i * generator a j = -(generator a j * generator a i) := by
  apply LinearMap.ext
  intro f
  funext x
  rw [Module.End.mul_apply,LinearMap.neg_apply,Module.End.mul_apply,Pi.neg_apply,apply,apply,
    apply,apply,shift,shift,flip_comm,←mul_assoc,←mul_assoc]
  have hh := clifford (x / 2^a) i j
  rw [ite_eq_right h] at hh
  rw [eq_neg_of_add_eq_zero_left hh,neg_mul]

theorem separate {a b i : ℕ} (j : ℕ) (h : a+i<b) :
    Commute (generator a i) (generator b j) := by
  show generator a i * generator b j = generator b j * generator a i
  apply LinearMap.ext
  intro f
  funext x
  have lo : WeightedAdjacency.flip x (a+i) / 2^b = x / 2^b := by
    rw [WeightedAdjacency.flip,Nat.xor_div_two_pow,Nat.div_eq_of_lt
      (Nat.pow_lt_pow_right (by decide) h),Nat.xor_zero]
  have hi : signed (WeightedAdjacency.flip x (b+j) / 2^a) i = signed (x/2^a) i := by
    rw [show b+j=a+(b+j-a) by omega,shift,signs,ite_eq_right (by omega : ¬ (b+j-a < i))]
  rw [Module.End.mul_apply,Module.End.mul_apply,apply,apply,apply,apply,lo,hi,flip_comm,
    mul_left_comm]


variable {I : Type u} {m : ℕ}





def eval (f : Line) (x : ℕ) : Op →+ ℂ where
  toFun a := a f x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sum_eq (m : ℕ) (f : Line) : (∑ j : Fin m, gamma j.val) f = adj m signed f := by
  funext x
  change eval f x (∑ j : Fin m, gamma j.val) = _
  rw [map_sum,adj,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  change generator 0 j.val f x = _
  simp [apply]



end
end Pro8.JordanWigner

end

section

namespace Pro8.ListCode64
open Finset OAI.PowerSaving

def slots (a : ℕ) := 6*a
def volume (a : ℕ) := 64 ^ slots a
def queries (a : ℕ) := 2^a-1
def digit (x i : ℕ) := x/64^i%64
def agree (l x y : ℕ) := ∑ i ∈ range l, if digit x i = digit y i then 1 else 0

theorem agree_comm (l x y : ℕ) : agree l x y = agree l y x := by
  unfold agree
  exact sum_congr rfl fun _ _ => by split_ifs <;> grind

theorem first_digit (l x y b : ℕ) (hb : b < 64) :
    agree (l+1) (64*x+b) y = agree l x (y/64) + (if b=y%64 then 1 else 0) := by
  have hi : (64*x+b)/64=x := by omega
  have hj : (64*x+b)%64=b := by omega
  unfold agree digit
  rw [sum_range_succ']
  simp only [pow_succ', ←Nat.div_div_eq_div_mul, hi, pow_zero, Nat.div_one, hj]

private theorem split_digits (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (64*n), f i = ∑ x ∈ range n, ∑ b ∈ range 64, f (64*x+b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ n]

private theorem one_digit (b : ℕ) (hb : b<64) :
    ∑ e ∈ range 64, (16:ℕ)^(if e=b then 1 else 0 : ℕ) = 79 := by
  have h (e : ℕ) :
      (16:ℕ)^(if e=b then 1 else 0 : ℕ) = 1+(if e=b then 15 else 0) := by
    split <;> decide
  simp_rw [h]
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_range.mpr hb)]
  simp

theorem moment (l y : ℕ) :
    ∑ x ∈ range (64^l), (16:ℕ)^agree l x y = 79^l := by
  induction l generalizing y with
  | zero => simp [agree]
  | succ l ih =>
    rw [pow_succ', split_digits, pow_succ, ←ih (y/64), sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [←one_digit (y%64) (by omega), mul_sum]
    exact sum_congr rfl fun b hb => by
      rw [first_digit _ _ _ _ (mem_range.mp hb), pow_add]

def rejects (a : ℕ) (t : Tape ℕ) (x j : ℕ) :=
  ∑ r ∈ range j, if agree (slots a) x (t.look r 0) < a then 0 else 1

theorem rejects_zero (a : ℕ) (t : Tape ℕ) (x j : ℕ) :
    rejects a t x j = 0 ↔ ∀ r, r < j → agree (slots a) x (t.look r 0) < a := by
  induction j with
  | zero => simp [rejects]
  | succ j ih =>
    rw [show rejects a t x (j+1) = rejects a t x j +
      (if agree (slots a) x (t.look j 0) < a then 0 else 1) from sum_range_succ _ j]
    rw [Nat.add_eq_zero_iff,ih]
    split <;> rename_i h
    · constructor
      · rintro ⟨u,_⟩ r hr
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl|h'
        · exact h
        · exact u _ h'
      · exact fun u => ⟨fun r hr => u r (by omega), rfl⟩
    · exact ⟨by simp, fun u => (h (u j (by omega))).elim⟩

theorem fresh (a : ℕ) (t : Tape ℕ) {j : ℕ} (hj : j < 2^a) :
    ∃ x < volume a, rejects a t x j = 0 := by
  have total : (∑ x ∈ range (volume a), (16:ℕ)^a * rejects a t x j) ≤
      j * 79^slots a := by
    calc
      _ ≤ ∑ x ∈ range (volume a), ∑ r ∈ range j,
          (16:ℕ)^agree (slots a) x (t.look r 0) := by
        refine sum_le_sum fun x _ => ?_
        rw [rejects,mul_sum]
        refine sum_le_sum fun r _ => ?_
        split
        · simp
        · rename_i h
          rw [mul_one]
          exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)
      _ = _ := by
        rw [sum_comm]
        simp only [volume,moment,sum_const,card_range,smul_eq_mul]
  have limit : j * 79^slots a < volume a * 16^a := by
    apply (Nat.mul_lt_mul_of_pos_right hj (by exact Nat.pow_pos (by decide))).trans_le
    unfold volume slots
    rw [pow_mul,pow_mul,←mul_pow,←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  by_contra! h
  have all : volume a * 16^a ≤ ∑ x ∈ range (volume a), (16:ℕ)^a * rejects a t x j := by
    rw [←OAI.PowerSaving.RAM.sum_const' (volume a) (16^a)]
    exact sum_le_sum fun x hx => Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (h x (mem_range.mp hx)))
  exact (total.trans_lt limit).not_ge all

def lastHit (test : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if test n = 0 then n+1 else lastHit test n

theorem lastHit_le (test : ℕ → ℕ) (n : ℕ) : lastHit test n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [lastHit]; split <;> omega

theorem lastHit_ge {test : ℕ → ℕ} {x n : ℕ} (h : x<n) (hit : test x=0) :
    x+1 ≤ lastHit test n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lastHit]
    split
    · omega
    · rename_i hs
      exact ih (by
                   by_contra! hx
                   have hh : x=n := by omega
                   exact hs (hh ▸ hit))

theorem lastHit_spec {test : ℕ → ℕ} {n : ℕ} (h : 0 < lastHit test n) :
    test (lastHit test n - 1) = 0 := by
  induction n with
  | zero => simp [lastHit] at h
  | succ n ih =>
    rw [lastHit] at h ⊢
    split <;> rename_i ht
    · exact ht
    · rw [ite_eq_right ht] at h
      exact ih h

def chooseWord (a j : ℕ) (t : Tape ℕ) :=
  lastHit (fun x => rejects a t x j) (volume a) - 1

theorem chosen (a : ℕ) (t : Tape ℕ) {j : ℕ} (hj : j<2^a) :
    chooseWord a j t < volume a ∧
    ∀ r, r<j → agree (slots a) (chooseWord a j t) (t.look r 0) < a := by
  obtain ⟨x,hx,hit⟩ := fresh a t hj
  let test := fun x => rejects a t x j
  have hp : 0 < lastHit test (volume a) :=
    (Nat.succ_pos x).trans_le (lastHit_ge hx (show test x=0 from hit))
  have hb := lastHit_le test (volume a)
  exact ⟨show lastHit test (volume a)-1 < volume a from by omega,
    (rejects_zero ..).mp (lastHit_spec hp)⟩

def book (a : ℕ) : ℕ → Tape ℕ
  | 0 => Tape.tab 0 (fun _ => 0)
  | j+1 =>
    let t := book a j
    Tape.tab (j+1) fun r => if r < j then t.look r 0 else chooseWord a j t


theorem book_old {a j r : ℕ} (hr : r<j) :
    (book a (j+1)).look r 0 = (book a j).look r 0 := by
  rw [book,Tape.look_tab,ite_eq_left (Nat.lt_succ_of_lt hr),ite_eq_left hr]

theorem book_new (a j : ℕ) :
    (book a (j+1)).look j 0 = chooseWord a j (book a j) := by
  rw [book,Tape.look_tab,ite_eq_left (Nat.lt_succ_self j),ite_eq_right (lt_irrefl j)]

theorem book_bound {a j : ℕ} (hj : j≤2^a) (r : ℕ) :
    (book a j).look r 0 < volume a := by
  induction j with
  | zero => simpa [book,Tape.look_tab] using (show 0<volume a from Nat.pow_pos (by decide))
  | succ j ih =>
    rcases lt_trichotomy r j with h|h|h
    · rw [book_old h]
      exact ih (by omega)
    · subst r
      rw [book_new]
      exact (chosen a _ hj).1
    · rw [book,Tape.look_tab,ite_eq_right (by omega : ¬r<j+1)]
      exact Nat.pow_pos (by decide)

theorem separated {a j r s : ℕ} (hj : j≤2^a) (hr : r<j) (hs : s<j) (hne : r≠s) :
    agree (slots a) ((book a j).look r 0) ((book a j).look s 0) < a := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl|hr'
    · rw [book_new,book_old (by omega : s<r)]
      exact (chosen a _ hj).2 s (by omega)
    · rw [book_old hr']
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl|hs'
      · rw [book_new,agree_comm]
        exact (chosen a _ hj).2 r hr'
      · rw [book_old hs']
        exact ih (by omega) hr' hs'

end Pro8.ListCode64

end

section


namespace Pro8.ListCode64
open Finset OAI.PowerSaving
set_option maxHeartbeats 800000

def code (a : ℕ) := book a (queries a)
def row (a j : ℕ) := (code a).look (j-1) 0
def weight (l x : ℕ) := ∑ i ∈ range l, if digit x i = 0 then 0 else 1
def frequency (a d j : ℕ) := d ^^^ row a j

theorem volume_binary (a : ℕ) : volume a = 2^(6*slots a) := by
  rw [pow_mul]
  rfl

theorem row_lt (a j : ℕ) : row a j < volume a :=
  book_bound (show queries a ≤ 2^a from Nat.sub_le ..) _

theorem address_lt {a k : ℕ} (j : ℕ) (hk : k < volume a) :
    k ^^^ row a j < volume a := by
  have hr := row_lt a j
  rw [volume_binary] at hk hr ⊢
  exact Nat.xor_lt_two_pow hk hr

theorem invert_address (a k j : ℕ) : frequency a (k ^^^ row a j) j = k := by
  simp [frequency, Nat.xor_assoc]

theorem digit_xor (x y i : ℕ) : digit (x ^^^ y) i = digit x i ^^^ digit y i := by
  unfold digit
  rw [show 64=(2:ℕ)^6 from rfl, ←pow_mul, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]

private theorem zero_iff (x y : ℕ) : x ^^^ y = 0 ↔ x=y := by
  constructor
  · intro h
    have := congrArg (fun z => z ^^^ y) h
    simpa [Nat.xor_assoc] using this
  · rintro rfl
    exact Nat.xor_self _

theorem match_count (l x y : ℕ) : agree l x y + weight l (x ^^^ y) = l := by
  rw [agree,weight,←sum_add_distrib]
  have fact (i : ℕ) :
      (if digit x i = digit y i then 1 else 0 : ℕ) +
      (if digit (x ^^^ y) i = 0 then 0 else 1 : ℕ) = 1 := by
    simp only [digit_xor,zero_iff]; split <;> rfl
  simp only [fact,sum_const,card_range,smul_eq_mul,mul_one]

theorem triple (l d x y z : ℕ) :
    agree l d x + agree l d y + agree l d z ≤
    l + agree l x y + agree l x z + agree l y z := by
  have point (d x y z : ℕ) :
      (if d=x then 1 else 0 : ℕ) + (if d=y then 1 else 0) +
      (if d=z then 1 else 0) ≤
      1 + (if x=y then 1 else 0) + (if x=z then 1 else 0) +
      (if y=z then 1 else 0) := by grind
  induction l with
  | zero => simp [agree]
  | succ l ih =>
    unfold agree at ih ⊢
    simp only [sum_range_succ]
    have := point (digit d l) (digit x l) (digit y l) (digit z l)
    omega

def miss (a d r : ℕ) :=
  if agree (slots a) d ((code a).look r 0) < 3*a then 1 else 0

def Candidate (a d j : ℕ) := 0<j ∧ j≤queries a ∧ miss a d (j-1)=0

theorem candidate_iff (a d j : ℕ) : Candidate a d j ↔
    0<j ∧ j≤queries a ∧ weight (slots a) (frequency a d j) ≤ 3*a := by
  have h := match_count (slots a) d (row a j)
  unfold Candidate miss frequency
  unfold slots row at *
  split <;> omega

theorem at_most_two {a d i j k : ℕ}
    (hi : Candidate a d i) (hj : Candidate a d j) (hk : Candidate a d k) :
    i=j ∨ i=k ∨ j=k := by
  by_contra! neq
  obtain ⟨hi,hi',mi⟩ := hi
  obtain ⟨hj,hj',mj⟩ := hj
  obtain ⟨hk,hk',mk⟩ := hk
  have sep (r s : ℕ) (hr : r<queries a) (hs : s<queries a) (hne : r≠s) :
      agree (slots a) ((code a).look r 0) ((code a).look s 0) < a :=
    separated (show queries a ≤ 2^a from Nat.sub_le ..) hr hs hne
  have xy := sep (i-1) (j-1) (by omega) (by omega) (by omega)
  have xz := sep (i-1) (k-1) (by omega) (by omega) (by omega)
  have yz := sep (j-1) (k-1) (by omega) (by omega) (by omega)
  have t := triple (slots a) d ((code a).look (i-1) 0)
    ((code a).look (j-1) 0) ((code a).look (k-1) 0)
  unfold miss at mi mj mk
  unfold slots at *
  split at mi <;> split at mj <;> split at mk <;> omega

def high (a d : ℕ) := lastHit (miss a d) (queries a)
def low (a d : ℕ) := lastHit (miss a d) (high a d-1)
def ids (a d : ℕ) := (high a d,low a d)

theorem high_le (a d : ℕ) : high a d ≤ queries a := lastHit_le .. 
theorem low_le (a d : ℕ) : low a d ≤ high a d-1 := lastHit_le ..
theorem low_lt {a d : ℕ} (h : 0<low a d) : low a d < high a d := by
  have := low_le a d; omega

theorem high_ok {a d : ℕ} (h : 0<high a d) : Candidate a d (high a d) :=
  ⟨h, high_le .., lastHit_spec h⟩

theorem low_ok {a d : ℕ} (h : 0<low a d) : Candidate a d (low a d) :=
  ⟨h, (low_lt h).le.trans (high_le ..), lastHit_spec h⟩

theorem complete {a d j : ℕ} (h : Candidate a d j) :
    j=high a d ∨ j=low a d := by
  obtain ⟨hp,hj,hm⟩ := h
  have bound : j-1+1 ≤ high a d := lastHit_ge (by omega) hm
  by_cases eq : j=high a d
  · exact Or.inl eq
  have bound' : j-1+1 ≤ low a d := lastHit_ge (by omega) hm
  have hlo : 0 < low a d := by omega
  have key := at_most_two ⟨hp,hj,hm⟩ (high_ok (by omega)) (low_ok hlo)
  have := low_lt hlo
  omega


end Pro8.ListCode64

end

section


namespace Pro8.ListCode64
open Finset OAI.PowerSaving
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

abbrev Pair := ℂ × ℂ
abbrev Matrix2 := Pair × Pair

def dot (u v : Pair) := u.1*v.1+u.2*v.2
def action (m : Matrix2) (u : Pair) : Pair := (dot m.1 u,dot m.2 u)
def transpose (m : Matrix2) : Matrix2 := ((m.1.1,m.2.1),(m.1.2,m.2.2))

theorem transpose_law (m : Matrix2) (u v : Pair) :
    dot (action m u) v = dot u (action (transpose m) v) := by
  simp only [dot,action,transpose]
  ring

def atLabel (f : ℕ → ℂ) (j : ℕ) := if j=0 then 0 else f j
def values (a d : ℕ) (f : ℕ → ℂ) : Pair :=
  (atLabel f (high a d),atLabel f (low a d))
def retained (a d : ℕ) (f : ℕ → ℂ) :=
  ∑ j ∈ range (queries a+1), if Candidate a d j then f j else 0
def moments (a d : ℕ) (f : ℕ → ℂ) : Pair :=
  (retained a d f,retained a d (fun j => j*f j))

theorem retained_eq (a d : ℕ) (f : ℕ → ℂ) :
    retained a d f = atLabel f (high a d) + atLabel f (low a d) := by
  have hi := high_le a d
  have lo := low_le a d
  have hh : high a d ∈ range (queries a+1) := mem_range.mpr (by omega)
  have hl : low a d ∈ range (queries a+1) := mem_range.mpr (by omega)
  rw [retained,←sum_ite_eq_of_mem _ _ (atLabel f) hh,←sum_ite_eq_of_mem _ _ (atLabel f) hl,
    ←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : Candidate a d j
  · rw [ite_eq_left hj]
    have hp := hj.1
    rcases complete hj with he|he
    · subst j
      have hne : low a d ≠ high a d := by omega
      simp [hne,atLabel,hp.ne']
    · subst j
      have hne : high a d ≠ low a d := by omega
      simp [hne,atLabel,hp.ne']
  · have h1 (e : high a d = j) : high a d=0 := by
      subst j
      exact Nat.eq_zero_of_not_pos (fun h => hj (high_ok h))
    have h2 (e : low a d = j) : low a d=0 := by
      subst j
      exact Nat.eq_zero_of_not_pos (fun h => hj (low_ok h))
    rw [ite_eq_right hj]
    by_cases e : j=0
    · subst j
      simp [atLabel]
    · have hh' : high a d≠j := fun he => e (he.symm.trans (h1 he))
      have hl' : low a d≠j := fun he => e (he.symm.trans (h2 he))
      simp [hh',hl']

def divisor (a d : ℕ) := high a d - low a d + (if high a d=0 then 1 else 0)

theorem divisor_pos (a d : ℕ) : 0 < divisor a d := by
  have := low_le a d
  unfold divisor
  split <;> omega

def decoder (a d : ℕ) : Matrix2 :=
  let z := (divisor a d : ℂ)⁻¹
  let p := (low a d : ℂ) * z
  if high a d=0 then ((0,0),(0,0))
  else if low a d=0 then ((1,0),(0,0))
  else ((-p,z),(1+p,-z))

theorem decode (a d : ℕ) (f : ℕ → ℂ) :
    action (decoder a d) (moments a d f) = values a d f := by
  simp only [moments,retained_eq,values,atLabel,action,dot,decoder]
  have hle := low_le a d
  by_cases hh : high a d=0
  · have hl : low a d=0 := by omega
    simp [hh,hl]
  by_cases hl : low a d=0
  · simp [hh,hl]
  have he : (divisor a d : ℂ) = (high a d : ℂ) - low a d := by
    rw [divisor,ite_eq_right hh,add_zero,Nat.cast_sub (by omega)]
  have hz : (high a d : ℂ) - low a d ≠ 0 := by
    rw [←he]
    exact Nat.cast_ne_zero.mpr (divisor_pos ..).ne'
  simp only [ite_eq_right hh,ite_eq_right hl,he]
  apply Prod.ext <;> simp only <;> field_simp <;> ring

theorem return_law (a d : ℕ) (f : ℕ → ℂ) (v : Pair) :
    dot (moments a d f) (action (transpose (decoder a d)) v) = dot (values a d f) v :=
  (transpose_law ..).symm.trans (congrArg (fun x => dot x v) (decode a d f))


end
end Pro8.ListCode64

end

section


namespace Pro8.ListCode64
open Finset
noncomputable section
set_option maxHeartbeats 1400000

def node (s : ℕ) := ((2^s:ℕ):ℂ)

theorem node_inj : Function.Injective node := by
  intro x y h
  have he : (2:ℕ)^x = 2^y := Nat.cast_injective h
  rcases lt_trichotomy x y with h|h|h
  · exact ((Nat.pow_lt_pow_right (by decide : 1<2) h).ne he).elim
  · exact h
  · exact ((Nat.pow_lt_pow_right (by decide : 1<2) h).ne he.symm).elim

theorem node_swap (s r : ℕ) : node s ^ r = node r ^ s := by
  simp only [node,Nat.cast_pow,←pow_mul,Nat.mul_comm s r]

def denominator (u n : ℕ) : ℂ := if n=u then 1 else node u - node n

theorem denominator_ne (u n : ℕ) : denominator u n ≠ 0 := by
  unfold denominator
  split
  · exact one_ne_zero
  · rename_i h
    exact sub_ne_zero.mpr (fun he => h (node_inj he).symm)

def lagrange (u : ℕ) : ℕ → ℕ → ℂ
  | 0, j => if j=0 then 1 else 0
  | n+1, j =>
    if n=u then lagrange u n j else
      ((if j=0 then 0 else lagrange u n (j-1)) - node n * lagrange u n j) *
        (denominator u n)⁻¹

theorem support (u n j : ℕ) (h : n<j) : lagrange u n j = 0 := by
  induction n generalizing j with
  | zero => simp [lagrange,h.ne']
  | succ n ih =>
    rw [lagrange,ih j (by omega),ih (j-1) (by omega)]
    simp

theorem top_zero (u n : ℕ) (h : u<n) : lagrange u n n = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lagrange,support u n (n+1) (by omega)]
    by_cases eq : n=u
    · simp [eq]
    · simp [eq,ih (by omega)]

def value (u n : ℕ) (z : ℂ) := ∑ j ∈ range (n+1), lagrange u n j*z^j

private theorem flat (u n : ℕ) (z : ℂ) :
    ∑ j ∈ range (n+1+1), lagrange u n j*z^j = value u n z := by
  rw [sum_range_succ,support u n _ (Nat.lt_succ_self n),zero_mul,add_zero]
  rfl

private theorem shift (u n : ℕ) (z : ℂ) :
    ∑ j ∈ range (n+1+1), (if j=0 then 0 else lagrange u n (j-1))*z^j =
      value u n z * z := by
  rw [sum_range_succ', value, sum_mul]
  simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_true,zero_mul,add_zero,
    pow_succ,mul_assoc]

theorem step_value (u n : ℕ) (z : ℂ) :
    value u (n+1) z =
      if n=u then value u n z else value u n z * (z-node n) * (denominator u n)⁻¹ := by
  by_cases h : n=u
  · rw [ite_eq_left h]
    unfold value
    have hs (j : ℕ) : lagrange u (n+1) j = lagrange u n j := by rw [lagrange,ite_eq_left h]
    simp_rw [hs]
    exact flat ..
  rw [ite_eq_right h]
  calc
    _ = ((∑ j ∈ range (n+1+1), (if j=0 then 0 else lagrange u n (j-1))*z^j)
      - node n * ∑ j ∈ range (n+1+1), lagrange u n j*z^j) * (denominator u n)⁻¹ := by
      rw [mul_sum,←sum_sub_distrib,sum_mul]
      exact sum_congr rfl fun j _ => by rw [lagrange,ite_eq_right h]; ring
    _ = _ := by rw [shift,flat]; ring

theorem value_at (u n r : ℕ) (h : r=u ∨ r<n) :
    value u n (node r) = if r=u then 1 else 0 := by
  induction n with
  | zero =>
    have e : r=u := by omega
    simp [value,lagrange,e]
  | succ n ih =>
    rw [step_value]
    by_cases hr : r=u
    · subst r
      rw [ih (.inl rfl),ite_eq_left rfl]
      by_cases hn : n=u
      · exact ite_eq_left hn
      · rw [ite_eq_right hn,one_mul]
        have ht := mul_inv_cancel₀ (denominator_ne u n)
        simpa [denominator,hn] using ht
    · rw [ite_eq_right hr]
      by_cases eq : r=n
      · subst r
        simp [hr]
      · rw [ih (.inr (by omega)),ite_eq_right hr]
        simp

def coefficient (l t s : ℕ) := ∑ u ∈ range (t+1), lagrange u (l+1) s

theorem threshold (l t r : ℕ) (ht : t≤l) (hr : r≤l) :
    ∑ s ∈ range (l+1), coefficient l t s * node s ^ r =
      if r≤t then 1 else 0 := by
  have at_u (u : ℕ) (hu : u ∈ range (t+1)) :
      ∑ s ∈ range (l+1), lagrange u (l+1) s * node s ^ r =
        if u=r then 1 else 0 := by
    have hu' := mem_range.mp hu
    have h := value_at u (l+1) r (.inr (by omega))
    rw [value,sum_range_succ,top_zero _ _ (by omega),zero_mul,add_zero] at h
    simp_rw [node_swap _ r]
    exact h.trans (by split_ifs <;> grind)
  simp only [coefficient,sum_mul]
  rw [sum_comm,sum_congr rfl at_u,sum_ite_eq']
  simp only [mem_range,Nat.lt_succ_iff]

end
end Pro8.ListCode64

end

section


namespace Pro8.ListCode64
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
set_option maxHeartbeats 1400000

universe U V
variable {mode : Bool} {ι : Type U} {κ : Type V} {b : Bench mode ι}
  {A n x y : ι → ℕ}

private theorem flagSum (hn : b.PolyWord n) (f : ι → ℕ → ℕ)
    (cost : (b.scan n).Computes w fun d => f d.i d.j)
    (bit : ∀ i j, f i j ≤ 1) :
    b.PolyWord fun i => ∑ j ∈ range (n i), f i j := by
  let acc (i : ι) (k : ℕ) := ∑ j ∈ range k, f i j
  have le (i : ι) (k : ℕ) : acc i k ≤ k :=
    (sum_le_sum (s := range k) fun j _ => bit i j).trans (by simp)
  have small := hn.small.mono (G := fun i => acc i (n i)) fun i => le i _
  refine ⟨loop (t := w) hn acc ((PolyCan.wc 0).congr fun i => by simp [acc]) ?_, small⟩
  let B := b.climbs n w acc
  have scan : B.PolyReads (b.scan n) id :=
    ⟨PolyCan.first.pair PolyCan.second.fst, Small.self _⟩
  have one := pull scan cost
  have total : Small B.size (fun d => acc d.i d.j + f d.i d.j) :=
    (hn.small.reindex During.i).mono fun d => by
      rw [show acc d.i d.j + f d.i d.j = acc d.i (d.j+1) from (sum_range_succ ..).symm]
      exact (le _ _).trans d.hj
  exact (PolyCan.wadd (PolyMoves.token b n b.size (t := w) acc) one total).congr
    fun _ => (sum_range_succ ..).symm

theorem scanHits (hn : b.PolyWord n) (test : ι → ℕ → ℕ)
    (cost : (b.scan n).Computes w fun d => test d.i d.j) :
    b.PolyWord fun i => lastHit (test i) (n i) := by
  let acc (i : ι) := lastHit (test i)
  refine ⟨loop (t := w) hn acc (PolyCan.wc 0) ?_, hn.small.mono fun _ => lastHit_le ..⟩
  let B := b.climbs n w acc
  have scan : B.PolyReads (b.scan n) id :=
    ⟨PolyCan.first.pair PolyCan.second.fst, Small.self _⟩
  have ix : B.PolyWord During.j := climbIndex (t := w) hn acc
  exact ((pull scan cost).branch (ix.add (.wc 1)).dry
    (PolyMoves.token b n b.size (t := w) acc)).congr fun _ => rfl

structure Params (b : Bench mode ι) (A : ι → ℕ) : Prop where
  param : b.PolyWord A
  room : Small b.size (fun i => volume (A i))

namespace Params

variable (h : Params b A)
include h

theorem lift {c : Bench mode κ} {f : κ → ι} (r : c.PolyReads b f) :
    Params c (fun j => A (f j)) :=
  ⟨draw r h.param,(h.room.reindex f).trans r.size⟩

theorem length : b.PolyWord (fun i => slots (A i)) :=
  (WordIn.wc 6).mul h.param

theorem width : b.PolyWord (fun i => volume (A i)) := by
  have u := (WordIn.wc 6).mul h.length
  exact (u.twoPow u.small (h.room.mono fun i => (volume_binary _).ge)).congr
    fun _ => (volume_binary _).symm

theorem count : b.PolyWord (fun i => queries (A i)) := by
  have s : Small b.size (fun i => 2^A i) := h.room.mono fun i => by
    rw [volume_binary]
    exact Nat.pow_le_pow_right (by decide) (by unfold slots; omega)
  exact (h.param.twoPow h.param.small s).sub (.wc 1)

theorem agreement (hx : b.PolyWord x) (hy : b.PolyWord y) :
    b.PolyWord fun i => agree (slots (A i)) (x i) (y i) := by
  let n i := slots (A i)
  let C := b.scan n
  let E := PolyReads.scan b n
  have hi : C.PolyWord During.j := scanIndex h.length
  have exp := (WordIn.wc 6).mul hi
  have small : Small C.size (fun d => 2^(6*d.j)) :=
    (h.room.reindex During.i).mono fun d => by
      rw [volume_binary]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 6 d.hj.le)
  have pow : C.PolyWord (fun d => 64^d.j) :=
    (exp.twoPow exp.small small).congr fun d => by rw [pow_mul]; rfl
  let f i j := if digit (x i) j = digit (y i) j then 1 else 0
  have dx : C.PolyWord (fun d => digit (x d.i) d.j) :=
    ((draw E hx).div pow).residue (.wc 64)
  have dy : C.PolyWord (fun d => digit (y d.i) d.j) :=
    ((draw E hy).div pow).residue (.wc 64)
  exact flagSum h.length f (iteN (Decides.eq dx dy) (.wc 1) (.wc 0)).dry
    fun _ _ => by unfold f; split <;> omega

theorem choose {t : ι → Tape ℕ} (hn : b.PolyWord n)
    (ht : b.Computes (a w) t) (bound : ∀ i r, (t i).look r 0 < volume (A i)) :
    b.PolyWord fun i => chooseWord (A i) (n i) (t i) := by
  let W i := volume (A i)
  let C := b.scan W
  let E := PolyReads.scan b W
  have hw : C.PolyWord During.j := scanIndex h.width
  let test i j := rejects (A i) (t i) j (n i)
  suffices check : C.Computes w (fun e => test e.i e.j) from
    (scanHits h.width test check).sub (.wc 1)
  let k (e : During W) := n e.i
  let D := C.scan k
  let F := PolyReads.scan C k
  let G := F.next E
  have q := h.lift G
  have index : D.PolyWord During.j := scanIndex (draw E hn)
  have old : D.PolyWord (fun d => (t d.i.i).look d.j 0) :=
    ⟨(pull G ht).look index.dry,q.room.mono fun d => (bound _ d.j).le⟩
  have word := q.agreement (draw F hw) old
  let f (e : During W) r :=
    if agree (slots (A e.i)) e.j ((t e.i).look r 0) < A e.i then 0 else 1
  exact (flagSum (draw E hn) f (iteN (Decides.lt word q.param) (.wc 0) (.wc 1)).dry
    fun _ _ => by unfold f; split <;> omega).dry

theorem generate : b.Computes (a w) fun i => code (A i) := by
  let m i := queries (A i)
  let acc i := book (A i)
  have nil : b.Computes (a w) (fun _ => Tape.tab 0 fun _ => 0) :=
    tab (t := w) (.wc 0) (fun _ _ => 0) (PolyCan.wc 0)
  refine loop (t := a w) h.count acc nil ?_
  let C := b.climbs m (a w) acc
  let E := PolyReads.climbs (t := a w) b m acc
  have q := h.lift E
  have j : C.PolyWord During.j := climbIndex (t := a w) h.count acc
  have old : C.Computes (a w) (fun d => acc d.i d.j) :=
    PolyMoves.token (t := a w) b m b.size acc
  have bound (d : During m) (r : ℕ) : (acc d.i d.j).look r 0 < volume (A d.i) :=
    book_bound (d.hj.le.trans (Nat.sub_le ..)) _
  have next := q.choose j old bound
  let n (d : During m) := d.j+1
  let D := C.scan n
  let F := PolyReads.scan C n
  have r : D.PolyWord During.j := scanIndex (j.add (.wc 1))
  have past : D.PolyWord (fun e => (acc e.i.i e.i.j).look e.j 0) :=
    ⟨(pull F old).look r.dry,(q.lift F).room.mono fun e => (bound _ e.j).le⟩
  let f (d : During m) r :=
    if r < d.j then (acc d.i d.j).look r 0 else chooseWord (A d.i) d.j (acc d.i d.j)
  exact tab (t := w) (j.add (.wc 1)) f
    (iteN (Decides.lt r (draw F j)) past (draw F next)).dry

theorem candidates (given : b.Computes (a w) fun i => code (A i)) (hd : b.PolyWord x) :
    b.Computes (p w w) fun i => ids (A i) (x i) := by
  let test i := miss (A i) (x i)
  have find {n : ι → ℕ} (hn : b.PolyWord n) :
      b.PolyWord fun i => lastHit (test i) (n i) := by
    apply scanHits hn test
    let C := b.scan n
    let E := PolyReads.scan b n
    have q := h.lift E
    have old : C.PolyWord (fun d => (code (A d.i)).look d.j 0) :=
      ⟨(pull E given).look (scanIndex hn).dry,
        q.room.mono fun _ => (book_bound (Nat.sub_le ..) _).le⟩
    have hits := q.agreement (draw E hd) old
    exact (hits.cmp ((WordIn.wc 3).mul q.param)).dry
  have hi := find h.count
  exact hi.dry.pair (find (hi.sub (.wc 1))).dry

end Params

end Pro8.ListCode64

end

section


namespace Pro8.ListCode64
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 1600000

abbrev pairTy (cl : Paint) := p (c cl) (c cl)
abbrev matTy := p (pairTy .scalar) (pairTy .scalar)
abbrev metaTy := p (p w w) matTy
abbrev preparedTy := p w (p (a w) (a metaTy))
def entry (a d : ℕ) : metaTy.T := (ids a d,decoder a d)
def prepare (a : ℕ) : preparedTy.T :=
  (volume a,code a,Tape.tab (volume a) (entry a))

universe U
variable {mode : Bool} {ι : Type U} {b : Bench mode ι} {A x : ι → ℕ}

theorem scalarWord (hx : b.PolyWord x) : b.Computes sc fun i => (x i:ℂ) := by
  let acc (_ : ι) (j : ℕ) := (j:ℂ)
  exact loop (t := sc) hx acc (PolyCan.zero.congr fun _ => Nat.cast_zero.symm)
    (((PolyMoves.token (t := sc) b x b.size acc).add PolyCan.one).congr
      fun _ => (Nat.cast_succ _).symm)

theorem Params.matrix (h : Params b A) (d : ι → ℕ)
    (indexed : b.Computes (p w w) (fun i => ids (A i) (d i))) :
    b.Computes matTy (fun i => decoder (A i) (d i)) := by
  have hi : b.PolyWord (fun i => high (A i) (d i)) :=
    ⟨indexed.fst,h.count.small.mono fun _ => high_le ..⟩
  have lo : b.PolyWord (fun i => low (A i) (d i)) :=
    ⟨indexed.snd,hi.small.mono fun i => (low_le _ _).trans (Nat.sub_le ..)⟩
  have t : b.PolyWord (fun i => divisor (A i) (d i)) :=
    (hi.sub lo).add (iteN (Decides.eq hi (.wc 0)) (.wc 1) (.wc 0))
  have z := (scalarWord t).inv fun _ => Nat.cast_ne_zero.mpr (divisor_pos ..).ne'
  have m := (scalarWord lo).mul z
  have zero : b.Computes (pairTy .scalar) (fun _ => (0,0)) := PolyCan.zero.pair PolyCan.zero
  have one : b.Computes (pairTy .scalar) (fun _ => (1,0)) := PolyCan.one.pair PolyCan.zero
  have p := (m.neg.pair z).pair ((PolyCan.one.add m).pair z.neg)
  exact hi.dry.branch (zero.pair zero) (lo.dry.branch (one.pair zero) p)

theorem Params.table (h : Params b A)
    (given : b.Computes (a w) (fun i => code (A i))) :
    b.Computes (a metaTy) (fun i => Tape.tab (volume (A i)) (entry (A i))) := by
  let W i := volume (A i)
  let C := b.scan W
  let E := PolyReads.scan b W
  have q := h.lift E
  have hd : C.PolyWord During.j := scanIndex h.width
  have found := q.candidates (pull E given) hd
  let D := C.extend (p w w) fun e => ids (A e.i) e.j
  have R : D.PolyReads C id := ⟨PolyCan.first,Small.self _⟩
  have save : D.Computes (p w w) (fun e => ids (A e.i) e.j) := PolyCan.second
  have mat := (q.lift R).matrix During.j save
  exact tab (t := metaTy) h.width (fun i => entry (A i))
    ((PolyCan.id.pair found).pipe (save.pair mat))

theorem Params.prepare_all (h : Params b A) :
    b.Computes preparedTy (fun i => prepare (A i)) := by
  let D := b.extend (a w) (fun i => code (A i))
  have R : D.PolyReads b id := ⟨PolyCan.first,Small.self _⟩
  have save : D.Computes (a w) (fun i => code (A i)) := PolyCan.second
  have q := h.lift R
  exact (PolyCan.id.pair h.generate).pipe
    (q.width.dry.pair (save.pair (q.table save)))

theorem param_bound (a : ℕ) : a ≤ volume a := by
  rw [volume_binary]
  exact (Nat.lt_two_pow_self (n := a)).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold slots; omega))

theorem prepare_paid (m : Bool) : PolyCan m volume volume w preparedTy id prepare := by
  let b : Bench m ℕ := ⟨volume,w,id⟩
  have q : Params b id :=
    ⟨⟨PolyCan.id,(Small.self volume).mono param_bound⟩,Small.self volume⟩
  exact q.prepare_all

def direct (back : Bool) (m : Matrix2) := if back then transpose m else m







end
end Pro8.ListCode64

end

section


namespace Pro8.ListCode64
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 1600000

universe U
variable {mode : Bool} {ι : Type U} {b : Bench mode ι} {u n j t : ι → ℕ}

private theorem equalCase {s : Ty} {x y : ι → s.T}
    (hn : b.PolyWord n) (hu : b.PolyWord u)
    (hx : b.Computes s x) (hy : b.Computes s y) :
    b.Computes s fun i => if n i=u i then x i else y i :=
  (((hn.sub hu).add (hu.sub hn)).dry.branch hx hy).congr fun _ => by
    split_ifs <;> first | rfl | omega

theorem node_paid (hn : b.PolyWord n) :
    b.Computes sc fun i => node (n i) := by
  let v (_ : ι) := node
  refine loop (t := sc) hn v (PolyCan.one.congr fun _ => by simp [v,node]) ?_
  have read := PolyMoves.token (t := sc) b n b.size v
  exact (read.add read).congr fun _ => by simp [v,node,pow_succ,mul_two]

def strip (u n : ℕ) := Tape.tab (n+1) (lagrange u n)

theorem strip_look (u n j : ℕ) : (strip u n).look j 0 = lagrange u n j := by
  rw [strip,Tape.look_tab]
  split
  · rfl
  · exact (support u n j (by omega)).symm

private theorem next_entry (hu : b.PolyWord u) (hn : b.PolyWord n)
    (hj : b.PolyWord j) (ht : b.Computes (a sc) fun i => strip (u i) (n i)) :
    b.Computes sc fun i => lagrange (u i) (n i+1) (j i) := by
  have here := (ht.look hj.dry).congr fun i => strip_look (u i) (n i) (j i)
  have shift := (ht.look (hj.sub (.wc 1)).dry).congr
    fun i => strip_look (u i) (n i) (j i-1)
  have prev := hj.dry.branch PolyCan.zero shift
  have den : b.Computes sc (fun i => denominator (u i) (n i)) :=
    equalCase hn hu PolyCan.one ((node_paid hu).sub (node_paid hn))
  have prod := (prev.sub ((node_paid hn).mul here)).mul (den.inv fun _ => denominator_ne _ _)
  exact (equalCase hn hu here prod).congr fun _ => by rw [lagrange]

theorem strip_paid (hu : b.PolyWord u) (hn : b.PolyWord n) :
    b.Computes (a sc) fun i => strip (u i) (n i) := by
  let acc (i : ι) := strip (u i)
  have init : b.Computes (a sc) (fun i => acc i 0) := by
    refine tab (t := sc) (n := fun _ => 1) (.wc 1) (fun i j => lagrange (u i) 0 j) ?_
    exact (PolyCan.second.branch PolyCan.one PolyCan.zero).congr fun _ => by rw [lagrange]; rfl
  refine loop (t := a sc) hn acc init ?_
  let C := b.climbs n (a sc) acc
  let E := PolyReads.climbs (t := a sc) b n acc
  have k : C.PolyWord During.j := climbIndex (t := a sc) hn acc
  have old : C.Computes (a sc) (fun d => acc d.i d.j) :=
    PolyMoves.token (t := a sc) b n b.size acc
  let count (d : During n) := d.j+1+1
  let F := PolyReads.scan C count
  have len := (k.add (.wc 1)).add (.wc 1)
  exact tab (t := sc) len (fun d r => lagrange (u d.i) (d.j+1) r)
    (next_entry (draw (F.next E) hu) (draw F k) (scanIndex len) (pull F old))

private theorem sum_paid (hn : b.PolyWord n) (f : ι → ℕ → ℂ)
    (hf : (b.scan n).Computes sc fun d => f d.i d.j) :
    b.Computes sc fun i => ∑ k ∈ range (n i), f i k := by
  let acc (i : ι) (j : ℕ) := ∑ k ∈ range j, f i k
  refine loop (t := sc) hn acc (PolyCan.zero.congr fun _ => by simp [acc]) ?_
  let C := b.climbs n sc acc
  have scan : C.PolyReads (b.scan n) id :=
    ⟨PolyCan.first.pair PolyCan.second.fst,Small.self _⟩
  exact ((PolyMoves.token (t := sc) b n b.size acc).add (pull scan hf)).congr
    fun _ => (sum_range_succ ..).symm

theorem coefficient_paid (hl : b.PolyWord n) (ht : b.PolyWord t) (hj : b.PolyWord j) :
    b.Computes sc fun i => coefficient (n i) (t i) (j i) := by
  let count i := t i + 1
  let E := PolyReads.scan b count
  have len := ht.add (.wc 1)
  have old := strip_paid (scanIndex len) (draw E (hl.add (.wc 1)))
  exact sum_paid len (fun i u => lagrange u (n i+1) (j i))
    ((old.look (draw E hj).dry).congr fun _ => strip_look ..)

def filterTable (a : ℕ) := Tape.tab (slots a+1) fun s =>
  (node s,coefficient (slots a) (3*a) s)

theorem Params.filter_paid {A : ι → ℕ} (h : Params b A) :
    b.Computes (a (pairTy .scalar)) fun i => filterTable (A i) := by
  let E := PolyReads.scan b (fun i => slots (A i)+1)
  have q := h.lift E
  have len := h.length.add (.wc 1)
  have j := scanIndex len
  exact tab (t := pairTy .scalar) len
    (fun i s => (node s,coefficient (slots (A i)) (3*A i) s))
    ((node_paid j).pair (coefficient_paid q.length ((WordIn.wc 3).mul q.param) j))

abbrev packetTy := p preparedTy (a (pairTy .scalar))
def packet (a : ℕ) : packetTy.T := (prepare a,filterTable a)

theorem packet_paid (m : Bool) : PolyCan m volume volume w packetTy id packet := by
  let b : Bench m ℕ := ⟨volume,w,id⟩
  have q : Params b id :=
    ⟨⟨PolyCan.id,(Small.self volume).mono param_bound⟩,Small.self volume⟩
  exact (prepare_paid m).pair q.filter_paid

end
end Pro8.ListCode64

end

section


namespace Pro8.ListCode64
open Finset OAI.PowerSaving OAI.PowerSaving.RAM
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000

def pulse (s k i : ℕ) : ℂ := if digit k i = 0 then 1 else node s

theorem pulse_product (s k l : ℕ) :
    ∏ i ∈ range l, pulse s k i = node s ^ weight l k := by
  induction l with
  | zero => simp [weight]
  | succ l ih =>
    rw [prod_range_succ,ih,weight,weight,sum_range_succ,pow_add]
    unfold pulse
    split <;> simp











end
end Pro8.ListCode64

end

section


namespace Pro8.ChargedChart
open Finset Pro8.ListCode64 Pro8.JointSelector
noncomputable section
set_option maxHeartbeats 1800000

abbrev Index (a : ℕ) := Fin (slots a + 1) × Fin (queries a)
def depth (a : ℕ) := Nat.clog 2 (slots a)
def width (a : ℕ) := (slots a + 1) * queries a
def place {a : ℕ} (i : Index a) := i.1.val * queries a + i.2.val
def offset (a d : ℕ) := 6*slots a + width a*d
def bit {a : ℕ} (d : ℕ) (i : Index a) := offset a d + place i
def gen {a : ℕ} (d : ℕ) (i : Index a) : Op := JordanWigner.generator (offset a d) (place i)
def diag (z : Line) : Op where
  toFun f t := z t * f t
  map_add' f g := by funext t; exact mul_add _ _ _
  map_smul' r f := by funext t; exact mul_left_comm _ _ _

variable {a : ℕ}

theorem place_lt (i : Index a) : place i < width a := by
  have h := Nat.mul_le_mul_right (queries a) i.1.isLt
  rw [Nat.succ_mul] at h
  exact (Nat.add_lt_add_left i.2.isLt _).trans_le h

theorem place_inj : Function.Injective (place (a := a)) := by
  intro i j h
  have ord (p q : Index a) (hp : p.1.val < q.1.val) : place p < place q := by
    have a := Nat.mul_le_mul_right (queries a) hp
    rw [Nat.succ_mul] at a
    unfold place
    have := p.2.isLt
    omega
  have e : i.1.val = j.1.val := by
    rcases lt_trichotomy i.1.val j.1.val with h'|h'|h'
    · exact absurd h (ord i j h').ne
    · exact h'
    · exact absurd h.symm (ord j i h').ne
  exact Prod.ext (Fin.ext e) (Fin.ext (by unfold place at h; rw [e] at h; omega))



theorem diag_apply (u f : Line) (t : ℕ) : diag u f t = u t * f t := rfl

theorem diag_mul (u v : Line) : diag (fun t => u t * v t) = diag u * diag v := by
  apply LinearMap.ext
  intro f
  funext t
  exact mul_assoc _ _ _

theorem diag_commute (u v : Line) : Commute (diag u) (diag v) := by
  unfold Commute SemiconjBy
  rw [←diag_mul,←diag_mul]
  simp only [mul_comm]

theorem diag_one : diag (fun _ => 1) = 1 := by
  apply LinearMap.ext
  intro f
  funext t
  exact one_mul _




def phase (r : ℕ) (i : Index a) (t : ℕ) :=
  if r < slots a then pulse i.1.val (frequency a (t % volume a) (i.2.val+1)) r else 1


structure Local (a : ℕ) where
  F : ℕ → ℕ → Op
  pad : ∀ r j, slots a ≤ r → F r j = 1
  disjoint : ∀ r q j k, r<q → Commute (F r j) (F q k)
  other : ∀ r q j (i : Index a), r ≠ q → Commute (F r j) (diag (phase q i))
  external : ∀ d r j (i : Index a), d < depth a → Commute (gen d i) (F r j)

variable (P : Local a)










end
end Pro8.ChargedChart

end

section


namespace Pro8.ChargedChart
open Finset Pro8.ListCode64 Pro8.JointSelector
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 2400000
universe u



structure Batch (ι : Type u) (hdr : Ty) where
  a : ι → ℕ
  copies : ι → ℕ
  extra : ι → hdr.T
  family : ∀ i, Local (a i)
  size : ι → ℕ
  work : ι → ℕ
  room : Small size (fun i => volume (a i))
  count : Small size copies


variable {mode : Bool} {cl : Paint} {ι : Type u} {hdr : Ty}
variable (E : Batch ι hdr)

def seat (i : ι) := E.copies i * volume (E.a i)





def selectWork (i : ι) := (2*4^depth (E.a i)-1)*(seat E i + E.work i + 1)
def price (d : ℕ) (i : ι) := (volume (E.a i)+2)^d + selectWork E i + 3*seat E i











theorem add_lines {size n : ι → ℕ} (len : Small size n) (x y : ι → Line) :
    Can mode size (p (ary cl) (ary cl)) (ary cl)
      (fun i => (Tape.tab (n i) (x i),Tape.tab (n i) (y i)))
      (fun i => Tape.tab (n i) (x i + y i)) n := by
  let q : Bench mode ι := ⟨size,p (ary cl) (ary cl),
    fun i => (Tape.tab (n i) (x i),Tape.tab (n i) (y i))⟩
  have l : q.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (n i) (x i)) := Can.first
  have r : q.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (n i) (y i)) := Can.second
  have n' : q.FreeWord n := ⟨(Can.len l len).toPoly _,len⟩
  let F := FreeReads.scan q n
  have cell (z : ι → Line)
      (h : q.Moves (fun _ => 0) (ary cl) (fun i => Tape.tab (n i) (z i))) :=
    Can.pick (t := c cl) (n := fun t : During n => n t.i)
      (fun t => z t.i) (h.transfer F) (scanIndex n').toMoves fun t => t.hj
  exact arrayNow (t := c cl) n' (fun i => x i + y i) ((cell x l).add (cell y r))


end
end Pro8.ChargedChart

end

section


namespace Pro8.CodedWalsh
open Finset Pro8.ListCode64 Pro8.JointSelector Pro8.ChargedChart
noncomputable section
set_option maxHeartbeats 1800000

def character (k x : ℕ) := ∏ i ∈ range 6, if k.testBit i then
  (if x.testBit i then (-1:ℂ) else 1) else 1

def mask (r δ : ℕ) := δ * 64^r
def move (r δ t : ℕ) := t ^^^ mask r δ
def kword (a r j t : ℕ) := digit (frequency a (t%volume a) j) r
def gain (a r j δ : ℕ) (back : Bool) (t : ℕ) :=
  if back then character (kword a r j (move r δ t)) (digit (t%volume a) r)
  else character (kword a r j t) (digit (move r δ t%volume a) r)



variable {a q r δ : ℕ}

theorem mask_lt (hr : r<q) (hd : δ<64) : mask r δ < 64^q := by
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (n := 64) (by decide) hr)
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_right hd (Nat.pow_pos (by decide))





theorem other_mask (hq : r ≠ q) (hd : δ<64) : digit (mask r δ) q = 0 := by
  rcases lt_or_gt_of_ne hq with h|h
  · simp [digit,Nat.div_eq_of_lt (mask_lt h hd)]
  · have : 64^(q+1) ∣ mask r δ :=
      dvd_mul_of_dvd_right (pow_dvd_pow 64 h) _
    obtain ⟨x,hx⟩ := this
    rw [digit,hx,pow_succ, mul_assoc,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)



theorem move_commute (r δ q ε t : ℕ) : move r δ (move q ε t) = move q ε (move r δ t) := by
  simp only [move,Nat.xor_assoc,Nat.xor_comm (mask q ε) (mask r δ)]









end
end Pro8.CodedWalsh

end

section


namespace Pro8.CodedWalsh
open Finset Pro8.ListCode64 Pro8.JointSelector Pro8.ChargedChart
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 2000000
universe u
variable {mode : Bool} {cl : Paint} {ι : Type u} {b : Bench mode ι}
  {A r j t k n x y δ : ι → ℕ}

theorem xor_bit (x y : ℕ) : x ^^^ y = (x%2+y%2)%2 + 2*((x/2) ^^^ (y/2)) := by
  have e := Nat.mod_add_div (x ^^^ y) (2^1)
  rw [Nat.xor_mod_two_pow,Nat.xor_div_two_pow,pow_one] at e
  have binary (v : ℕ) : v%2=0 ∨ v%2=1 := by omega
  rw [←e]
  rcases binary x with h|h <;> rcases binary y with g|g <;> rw [h,g] <;> rfl

theorem xor_small (w : ℕ) (hx : b.PolyWord x) (hy : b.PolyWord y)
    (px : ∀ i, x i < 2^w) (py : ∀ i, y i < 2^w) :
    b.PolyWord (fun i => x i ^^^ y i) := by
  induction w generalizing x y with
  | zero =>
    exact (WordIn.wc 0).congr fun i => by
      have X : x i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (px i))
      have Y : y i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (py i))
      simp [X,Y]
  | succ w ih =>
    have h := ih (hx.div (.wc 2)) (hy.div (.wc 2))
      (fun i => Nat.div_lt_of_lt_mul (by rw [←pow_succ']; exact px i))
      (fun i => Nat.div_lt_of_lt_mul (by rw [←pow_succ']; exact py i))
    have lo := ((hx.residue (.wc 2)).add (hy.residue (.wc 2))).residue (.wc 2)
    exact (lo.add ((WordIn.wc 2).mul h)).congr fun _ => (xor_bit ..).symm

theorem power_digit (h : Params b A) (hr : b.PolyWord r) (p : ∀ i, r i < slots (A i)) :
    b.PolyWord fun i => 64^r i := by
  have e := (WordIn.wc 6).mul hr
  have hb : Small b.size (fun i => 2^(6*r i)) := h.room.mono fun i => by
    rw [volume_binary]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (p i).le)
  exact (e.twoPow e.small hb).congr fun i => by rw [pow_mul]; rfl

theorem digit_paid (hu : b.PolyWord (fun i => 64^r i)) (hx : b.PolyWord x) :
    b.PolyWord fun i => digit (x i) (r i) :=
  (hx.div hu).residue (.wc 64)




theorem character_paid (hk : b.PolyWord k) (hx : b.PolyWord x) :
    b.Computes sc fun i => character (k i) (x i) := by
  let v (i : ι) (z : ℕ) := ∏ h ∈ range z, if (k i).testBit h then
    (if (x i).testBit h then (-1:ℂ) else 1) else 1
  suffices ∀ z, b.Computes sc (fun i => v i z) from this 6
  intro z
  induction z with
  | zero => exact PolyCan.one.congr fun _ => by simp [v]
  | succ z ih =>
    have e (t : ℕ) (f : ℂ) : (if t/2^z%2 = 0 then 1 else f) =
        if t.testBit z then f else 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hp : t/2^z%2=0 ∨ t/2^z%2=1 := by omega
      rcases hp with h|h <;> simp [h]
    have s := ((hx.div (.wc (2^z))).residue (.wc 2)).dry.branch PolyCan.one PolyCan.one.neg
    have k' := ((hk.div (.wc (2^z))).residue (.wc 2)).dry.branch PolyCan.one s
    exact (ih.mul k').congr fun _ => by rw [e,e]; exact (prod_range_succ ..).symm

theorem sum_cells (hn : b.PolyWord n) (f : ι → ℕ → ℂ)
    (hf : (b.scan n).Computes (c cl) (fun d => f d.i d.j)) :
    b.Computes (c cl) (fun i => ∑ j ∈ range (n i), f i j) := by
  let acc (i : ι) (j : ℕ) := ∑ k ∈ range j, f i k
  refine loop (t := c cl) hn acc (PolyCan.zero.congr fun _ => by simp [acc]) ?_
  let C := b.climbs n (c cl) acc
  have scan : C.PolyReads (b.scan n) id :=
    ⟨PolyCan.first.pair PolyCan.second.fst,Small.self _⟩
  exact ((PolyMoves.token (t := c cl) b n b.size acc).add (pull scan hf)).congr
    fun _ => (sum_range_succ ..).symm


theorem row_paid (h : Params b A) (codebook : b.Computes (a w) (fun i => code (A i)))
    (hj : b.PolyWord j) : b.PolyWord (fun i => row (A i) (j i)) :=
  ⟨codebook.look (hj.sub (.wc 1)).dry,h.room.mono fun _ => (row_lt ..).le⟩


end
end Pro8.CodedWalsh

end

section


namespace Pro8.ChargedChart
open Finset Pro8.ListCode64 Pro8.JointSelector
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
noncomputable section
set_option maxHeartbeats 2000000
universe u v


variable {a : ℕ}

def next (d : ℕ) (i : Index a) (old : ℕ × ℂ) : ℕ × ℂ :=
  (WeightedAdjacency.flip old.1 (bit d i),
    old.2*WeightedAdjacency.signed (old.1/2^offset a d) (place i))
def walk (i : Index a) (t : ℕ) : ℕ → ℕ × ℂ
  | 0 => (t,1)
  | d+1 => next d i (walk i t d)




variable {mode : Bool} {cl : Paint} {ι : Type u} {b : Bench mode ι}
    {A n h t k : ι → ℕ}







variable {l : ∀ i, Index (A i)}




variable {K T : ι → ℕ}



end
end Pro8.ChargedChart

end

section


namespace Pro8.CodedWalsh
open Finset Pro8.ListCode64 Pro8.JointSelector Pro8.ChargedChart
noncomputable section
set_option maxHeartbeats 2200000


theorem same_word {u v m : ℕ} (hu : u<64^m) (hv : v<64^m)
    (h : ∀ r, r<m → digit u r = digit v r) : u=v := by
  induction m generalizing u v with
  | zero => simp at hu hv; omega
  | succ m ih =>
    rw [pow_succ'] at hu hv
    have a := h 0 (by omega)
    simp [digit] at a
    have b := ih (Nat.div_lt_of_lt_mul hu) (Nat.div_lt_of_lt_mul hv)
      (fun r hr => by
        have e := h (r+1) (by omega)
        simp only [digit,pow_succ',←Nat.div_div_eq_div_mul] at e
        exact e)
    omega



variable {a r δ : ℕ}









end
end Pro8.CodedWalsh

end

section


namespace Pro8.CliffordLift

open scoped BigOperators

variable {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq I] [Ring A]

theorem strip_term (generator : I → A)
    (clifford : ∀ i j, generator i * generator j + generator j * generator i =
      if i = j then (2 : A) else 0)
    (j : I) (payload : A)
    (commutes : ∀ i, payload * generator i = generator i * payload) :
    (∑ i, generator i) * (generator j * payload) +
      (generator j * payload) * (∑ i, generator i) = 2 * payload := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i, (generator i * generator j + generator j * generator i) * payload := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc (generator j) payload (generator i), commutes i]
      simp only [← mul_assoc, add_mul]
    _ = ∑ i, (if i = j then (2 : A) else 0) * payload := by
      simp only [clifford]
    _ = 2 * payload := by simp

theorem strip_sum (generator : I → A)
    (clifford : ∀ i j, generator i * generator j + generator j * generator i =
      if i = j then (2 : A) else 0)
    (select : J → I) (payload : J → A)
    (commutes : ∀ j i, payload j * generator i = generator i * payload j) :
    (∑ i, generator i) * (∑ j, generator (select j) * payload j) +
      (∑ j, generator (select j) * payload j) * (∑ i, generator i) =
    2 * ∑ j, payload j := by
  have left : (∑ i, generator i) * (∑ j, generator (select j) * payload j) =
      ∑ j, (∑ i, generator i) * (generator (select j) * payload j) :=
    Finset.mul_sum _ _ _
  have right : (∑ j, generator (select j) * payload j) * (∑ i, generator i) =
      ∑ j, (generator (select j) * payload j) * (∑ i, generator i) :=
    Finset.sum_mul _ _ _
  rw [left, right, ← Finset.sum_add_distrib]
  simp_rw [strip_term generator clifford _ _ (commutes _)]
  exact (Finset.mul_sum _ _ _).symm

end Pro8.CliffordLift


end

section

namespace Pro8.MixedLifts
open Finset Pro8.JordanWigner
noncomputable section
set_option maxHeartbeats 1800000
universe u v w
variable {I : Type u} {J : Type v} {R : Type w} [Ring R]

structure Clifford (g : I → R) : Prop where
  unit : ∀ i, g i * g i = 1
  skew : ∀ i j, i ≠ j → g i * g j = -(g j * g i)

theorem Clifford.law {g : I → R} [DecidableEq I] (h : Clifford g) (i j : I) :
    g i * g j + g j * g i = if i=j then 2 else 0 := by
  by_cases e : i=j
  · subst j
    rw [h.unit,ite_eq_left rfl,one_add_one_eq_two]
  · rw [h.skew _ _ e,neg_add_cancel,ite_eq_right e]

theorem concrete {m : ℕ} (q : I ≃ Fin m) (a : ℕ) :
    Clifford (fun i => generator a (q i).val) :=
  ⟨fun _ => square ..,fun _ _ h => skew _ _ _ (fun e => h (q.injective (Fin.ext e)))⟩

def marked (on : Bool) (g : I → R) (s : J → I) (x : J → R) (j : J) :=
  if on then g (s j) * x j else x j

theorem strip [Fintype I] [Fintype J] {g : I → R} (h : Clifford g)
    (s : J → I) (x : J → R) (fresh : ∀ i j, Commute (g i) (x j)) :
    (∑ i, g i) * (∑ j, marked true g s x j) + (∑ j, marked true g s x j) * (∑ i, g i) =
      (∑ j, x j) + (∑ j, x j) := by
  classical
  rw [←two_mul]
  exact CliffordLift.strip_sum g h.law s x fun j i => (fresh i j).symm.eq





variable [DecidableEq I]



end
end Pro8.MixedLifts

end

section

namespace Pro8.Orbit
open Finset WeightedAdjacency JordanWigner
noncomputable section
set_option maxHeartbeats 1600000

def word (g : ℕ → Op) : ℕ → ℕ → Op
  | 0,_ => 1
  | d+1,x => if x.testBit d then g d * word g d x else word g d x

structure Laws (n : ℕ) (g : ℕ → Op) : Prop where
  unit : ∀ j, j<n → g j * g j = 1
  skew : ∀ i j, i<n → j<n → i≠j → g i * g j = -(g j * g i)

variable {n : ℕ} {g : ℕ → Op} {d j : ℕ}

theorem stationary (g : ℕ → Op) (x : ℕ) (h : d≤j) :
    word g d (WeightedAdjacency.flip x j) = word g d x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have bit : (WeightedAdjacency.flip x j).testBit d = x.testBit d := by
      simp [WeightedAdjacency.flip,Nat.testBit_xor,show j≠d by omega]
    rw [word,word,bit,ih (by omega)]

private theorem neg_shift {R : Type*} [Ring R] (a b c : R) : -(a*b)*c = -(a*(b*c)) := by
  rw [neg_mul,mul_assoc]

theorem pass (h : Laws n g) (x : ℕ) (hd : d≤j) (hj : j<n) :
    word g d x * g j = signed x d • (g j * word g d x) := by
  induction d with
  | zero => simp [word,signed]
  | succ d ih =>
    have step : signed x (d+1) = signed x d * (if x.testBit d then -1 else 1) := by
      rw [signed,signed,sum_range_succ,pow_add]
      split <;> simp
    rw [step,word]
    split
    · rw [mul_assoc,ih (by omega),mul_smul_comm,←mul_assoc,h.skew d j (by omega) hj
        (by omega)]
      rw [mul_smul,neg_one_smul]
      exact congrArg (fun p : Op => signed x d • p) (neg_shift _ _ _)
    · rw [mul_one,ih (by omega)]

theorem shift (h : Laws n g) (x : ℕ) (hj : j<d) (hd : d≤n) :
    word g d x * g j = signed x j • word g d (WeightedAdjacency.flip x j) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [word,word]
    by_cases eq : j=d
    · subst j
      rw [stationary g x (le_refl d)]
      have bit : (WeightedAdjacency.flip x d).testBit d = !(x.testBit d) := by
        simp [WeightedAdjacency.flip,Nat.testBit_xor]
      rw [bit]
      cases x.testBit d
      · simpa using pass h x (le_refl d) hd
      · simp only [ite_true,Bool.not_true,Bool.false_eq_true,ite_false]
        rw [mul_assoc,pass h x (le_refl d) hd,mul_smul_comm,←mul_assoc,h.unit d hd,one_mul]
    · have bit : (WeightedAdjacency.flip x j).testBit d = x.testBit d := by
        simp [WeightedAdjacency.flip,Nat.testBit_xor,eq]
      rw [bit]
      split
      · rw [mul_assoc,ih (by omega) (by omega),mul_smul_comm]
      · exact ih (by omega) (by omega)

end
end Pro8.Orbit

end

section

namespace OAI.PowerSaving.DirectDriver
open RAM RAM.Ty
set_option linter.unusedSimpArgs false
noncomputable section

def inlinePort {mode : Bool} {req ans : Ty} {port : Port}
    (adapter : Code mode port req ans) :
    {s t : Ty} → Code mode (some (req,ans)) s t → Code mode port s t
  | _,_,.atom op => .atom op
  | _,_,.comp f g => .comp (inlinePort adapter f) (inlinePort adapter g)
  | _,_,.fork f g => .fork (inlinePort adapter f) (inlinePort adapter g)
  | _,_,.ifz q f g => .ifz (inlinePort adapter q) (inlinePort adapter f) (inlinePort adapter g)
  | _,_,.loop n i f => .loop (inlinePort adapter n) (inlinePort adapter i) (inlinePort adapter f)
  | _,_,.tab n f => .tab (inlinePort adapter n) (inlinePort adapter f)
  | _,_,.sow n k f => .sow (inlinePort adapter n) (inlinePort adapter k) (inlinePort adapter f)
  | _,_,.importClosed f => .importClosed f
  | _,_,.call => adapter
  | _,_,.descend b f => .descend b f

theorem inlinePort_run {mode : Bool} {req ans : Ty} {port : Port}
    (adapter : Code mode port req ans) (h : Handler port)
    (g : Handler (some (req,ans)))
    (hcall : ∀ q, adapter.run h q = (g q).pay 1 0)
    {s t : Ty} (code : Code mode (some (req,ans)) s t) (x : T s) :
    (inlinePort adapter code).run h x = code.run g x := by
  fun_induction inlinePort adapter code <;>
    simp_all only [Code.run, Bill.pass, hcall]

end
end OAI.PowerSaving.DirectDriver

end

section


namespace Pro8.WeightedAdjacency
open Finset OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Ty
open OAI.PowerSaving.DirectDriver
noncomputable section
set_option maxHeartbeats 2000000

abbrev Operand := ℕ × Line × Line × Line
abbrev sourceTy (cl : Paint) := p w (p (a sc) (resultTy cl))
def encode (t : Operand) := (t.1,Tape.tab t.1 t.2.1,
  Tape.tab (2^t.1) t.2.2.1,Tape.tab (2^t.1) t.2.2.2)




end
end Pro8.WeightedAdjacency

end
