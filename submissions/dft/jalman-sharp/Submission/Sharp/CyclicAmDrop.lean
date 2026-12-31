import Submission.Sharp.CyclicAmRun

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # A contiguous cut with cubic balance -/
namespace Sharp.Cyclic.Pass
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Pro9.B10.Q64

open Sharp.Uniform
noncomputable section
variable {d M k A B P : ℕ}
variable {r : Axes}

def reach (r : Axes) (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if extent r k * extent r k < N then k+1 else reach r N k

theorem reach_le (r : Axes) (N k : ℕ) : reach r N k ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [reach];split <;> omega

theorem reach_high (r : Axes) {N k : ℕ} (h : N ≤ extent r k ^ 2) :
    N ≤ extent r (reach r N k)^2 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [reach]
    split
    · exact h
    · exact ih (by rw [pow_two];omega)

theorem reach_low {N : ℕ} (p : 0 < N) (m : 1 ≤ M)
    (rad : ∀ i < k, r i ≤ M) : extent r (reach r N k)^2 ≤ N*M^2 := by
  induction k with
  | zero => exact (show 1 ≤ N*M^2 from Nat.mul_pos p (pow_pos m _))
  | succ k ih =>
    rw [reach]
    split
    · rename_i h
      rw [extent,mul_pow]
      exact Nat.mul_le_mul (by rw [pow_two];exact h.le) (Nat.pow_le_pow_left (rad _ k.lt_succ_self) _)
    · exact ih fun i hi => rad i (Nat.lt_succ_of_lt hi)

namespace Cut
variable (s : Shape)

def pivot := reach s.r s.N s.l

theorem fits : pivot s ≤ s.l := reach_le ..

def left : Shape := ⟨pivot s,s.r,s.good.cut (fits s)⟩
def right : Shape := ⟨s.l-pivot s,shiftedAxes s.r (pivot s),by
  intro i hi
  exact s.good (pivot s+i) (by omega)⟩

theorem total : s.N = (left s).N * (right s).N := by
  exact (congrArg (extent s.r) (Nat.add_sub_of_le (fits s)).symm).trans (extent_append ..)

theorem left_small : (left s).N ≤ s.N := s.good.extent_le (fits s)

theorem right_le : (right s).N ≤ (left s).N := by
  apply Nat.le_of_mul_le_mul_left _ (left s).good.extent_pos
  rw [←total,←pow_two]
  exact reach_high s.r (Nat.le_self_pow (by decide) _)

theorem balance (rad : ∀ i < s.l, s.r i ≤ M) (m : 1 ≤ M) (h : M^6 ≤ s.N) :
    (left s).N ≤ (right s).N ^ 2 := by
  let A := (left s).N
  let B := (right s).N
  have eq : s.N=A*B := total s
  have p : 0 < A := (left s).good.extent_pos
  have a : A ≤ B*M^2 := by
    apply Nat.le_of_mul_le_mul_left _ p
    rw [←mul_assoc,←eq,←pow_two]
    exact reach_low s.good.extent_pos m rad
  have t : (M^2)^2 ≤ B^2 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos m 2)
    rw [←pow_succ,←pow_mul]
    apply h.trans
    rw [eq]
    exact (Nat.mul_le_mul_right _ a).trans_eq (by ring)
  have u := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp t
  exact a.trans ((Nat.mul_le_mul_left B u).trans_eq (pow_two B).symm)

theorem left_cube : s.N ≤ (left s).N^3 := by
  rw [total]
  exact (Nat.mul_le_mul_left _ (right_le s)).trans
    (by rw [←pow_two]; exact Nat.pow_le_pow_right (left s).good.extent_pos (by decide))

theorem right_cube (a : (left s).N ≤ (right s).N^2) : s.N ≤ (right s).N^3 := by
  rw [total]
  exact (Nat.mul_le_mul_right _ a).trans_eq (pow_succ _ 2).symm
end Cut

theorem spectator (a : A ≤ B^2) (b : 0 < B) (p : (A*B)^d ≤ P^2) :
    A^(d+1) ≤ (B*P)^2 := by
  rw [mul_pow] at p
  rw [pow_succ',mul_pow]
  exact Nat.mul_le_mul a ((Nat.le_mul_of_pos_right _ (pow_pos b _)).trans p)
end
end Sharp.Cyclic.Pass

/-! # The induction hypotheses survive a balanced contiguous cut -/
namespace Sharp.Cyclic.Pass
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Pro9.B10.Q64

open Sharp.Uniform
noncomputable section
variable {j N₀ d M n P : ℕ}
open Filter Cut

def Admits (N₀ K : ℕ) : Prop :=
  ∀ N : ℕ, K ≤ N → N₀^3 ≤ N ∧ N.log2^6 ≤ N ∧ (2*N.log2.log2).factorial^3 ≤ N

theorem admits (N₀ : ℕ) : ∃ K, Admits N₀ K := by
  have f := ((((Poly.const Nat.log2 2).mul (Poly.self Nat.log2)).pow 2).mul
    (Poly.const Nat.log2 3)).small
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop (N₀^3),((Poly.self Nat.log2).pow 6).small,
    logTop.eventually f,eventually_ge_atTop 1] with n p l u live
  refine ⟨p,l,?_⟩
  let a := 2*n.log2.log2
  have t : a.factorial ≤ 2^(a^2) := by
    apply (Nat.factorial_le_pow a).trans
    rw [pow_two a,pow_mul 2]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  apply (Nat.pow_le_pow_left t 3).trans
  rw [←pow_mul]
  exact (Nat.pow_le_pow_right (by decide) u).trans (Nat.log2_self_le (Nat.ne_of_gt live))

theorem log_m (j : ℕ) : Monotone (logs j) := by
  induction j with
  | zero => exact fun _ _ h => h
  | succ j ih => exact fun _ _ h => ih (log_mono h)

theorem log_v (j n : ℕ) : logs j n ≤ n := by
  induction j generalizing n with
  | zero => exact le_rfl
  | succ j ih => exact (ih _).trans (Nat.log2_le_self _)
variable {K : ℕ} (h : Admits N₀ K) (u : Key (j+1) K)

theorem order_small : u.M ≤ u.N.log2.log2 := u.hi.trans (log_v j _)
include h in
theorem left_cap : (left u.s).N ≤ (right u.s).N^2 :=
  balance u.s u.rad (le_trans (by decide) u.lo)
    ((Nat.pow_le_pow_left ((order_small u).trans (Nat.log2_le_self _)) 6).trans
      (h _ u.large).2.1)

def restrict (s : Shape) (rad : ∀ i < s.l, s.r i ≤ u.M) (p : u.N ≤ s.N^3) : Key j N₀ where
  s := s
  M := u.M
  lo := u.lo
  rad := rad
  large := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp ((h u.N u.large).1.trans p)
  hi := by
    have f : u.N.log2^3 ≤ u.N := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (by
      rw [←pow_mul]
      exact (h _ u.large).2.1)
    have a := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (f.trans p)
    exact u.hi.trans (log_m j (log_mono a))
  room := by
    have f := Nat.factorial_le (Nat.mul_le_mul_left 2 (order_small u))
    exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
      ((Nat.pow_le_pow_left f _).trans ((h u.N u.large).2.2.trans p))

def firstKey : Key j N₀ :=
  restrict h u (left u.s) (fun i hi => u.rad i (hi.trans_le (fits u.s))) (left_cube u.s)

def lastKey : Key j N₀ :=
  restrict h u (right u.s) (fun i hi => u.rad _ (show pivot u.s+i < u.s.l from by
    change i < u.s.l-pivot u.s at hi;omega)) (right_cube u.s (left_cap h u))

theorem splitN : u.N = (firstKey h u).N * (lastKey h u).N := total u.s

theorem leftFit (p : u.N^d ≤ P^2) : (firstKey h u).N^(d+1) ≤ ((lastKey h u).N*P)^2 :=
  spectator (left_cap h u) (right u.s).good.extent_pos (by rw [←splitN h u];exact p)

theorem rightFit (p : u.N^d ≤ P^2) : (lastKey h u).N^(d+1) ≤ ((firstKey h u).N*P)^2 :=
  spectator ((right_le u.s).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
    (left u.s).good.extent_pos (by rw [mul_comm,←splitN h u];exact p)
end
end Sharp.Cyclic.Pass

/-! # Splitting the matrix action into two batched transforms -/
namespace Sharp.Cyclic.Pass
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Pro9.B10.Q64

open Sharp.Ram (Grid rows)
open Sharp.Uniform
noncomputable section
variable {j N₀ d n k A B P : ℕ}
open DigitArith

def startGrid (B P : ℕ) (X : Grid) : Grid := fun i j => X (j/P*B+i) (j%P)

def changeGrid (P : ℕ) (X : Grid) : Grid := fun i j => X (j/P) (i*P+j%P)

def endGrid (B P : ℕ) (X : Grid) : Grid := fun i j => X (i/B) (i%B*P+j)

/-- Apply the suffix transform first, keeping the prefix as part of the
column label. The final permutation restores the mixed-radix order. -/
theorem apply_split (r : Axes) (a b : ℕ) (X : Grid) (i j : ℕ) (hj : j < P) :
    let B := extent (shiftedAxes r a) b
    tensor r a (fun k => tensor (shiftedAxes r a) b
      (fun t => startGrid B P X t (k*P+(i%B*P+j)%P)) ((i%B*P+j)/P)) (i/B)
    = tensor r (a+b) (fun t => X t j) i := by
  dsimp only
  simp only [startGrid,mod_join hj,div_join hj]
  unfold tensor idxApply
  rw [extent_append,Venue.blocks]
  refine Venue.S_congr fun k hk => ?_
  rw [Venue.S_lmul]
  refine Venue.S_congr fun t ht => ?_
  simp only [axisKron_split,div_join ht,mod_join ht,mul_assoc,shiftedAxes]
variable {K : ℕ} (h : Admits N₀ K) (z : Task d (j+1) K)

def onRight : Task (d+1) j N₀ where
  u := lastKey h z.u
  P := (firstKey h z.u).N*z.P
  pos := Nat.mul_pos (firstKey h z.u).pos z.pos
  X := startGrid (lastKey h z.u).N z.P z.X
  fits := rightFit h z.u z.fits

def onLeft : Task (d+1) j N₀ where
  u := firstKey h z.u
  P := (lastKey h z.u).N*z.P
  pos := Nat.mul_pos (lastKey h z.u).pos z.pos
  X := changeGrid z.P (transform (onRight h z).u.s (onRight h z).X)
  fits := leftFit h z.u z.fits

theorem tensor_split :
    rows z.u.N z.P (endGrid (lastKey h z.u).N z.P
      (transform (onLeft h z).u.s (onLeft h z).X)) = z.output := by
  apply rows_ext
  intro i _ a ha
  have g := apply_split z.u.s.r (Cut.pivot z.u.s) (z.u.s.l-Cut.pivot z.u.s) z.X i a ha
  rw [Nat.add_sub_of_le (Cut.fits z.u.s)] at g
  exact g

theorem child_price (eq : n = A*B) (p : 1 ≤ B) (P : ℕ) :
    A*(A.log2.sqrt+1)*(B*P+1) ≤ n*(n.log2.sqrt+1)*(P+1) := by
  have l : A ≤ n := (Nat.le_mul_of_pos_right _ p).trans_eq eq.symm
  apply (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt (log_mono l)) 1))
    (show B*P+1 ≤ B*(P+1) by rw [mul_add,mul_one];omega)).trans
  rw [eq];exact le_of_eq (by ring)

theorem right_price : (onRight h z).W ≤ z.W :=
  child_price ((splitN h z.u).trans (mul_comm ..)) (firstKey h z.u).pos _

theorem left_price : (onLeft h z).W ≤ z.W :=
  child_price (splitN h z.u) (lastKey h z.u).pos _
end
end Sharp.Cyclic.Pass

/-! # Locating the cut and building the two public descriptors in one pass -/
namespace Sharp.Cyclic.Pass
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Pro9.B10.Q64

open Sharp.Uniform
noncomputable section
variable {j N₀ d n : ℕ} {cl : Paint}
open Cut
namespace Task

abbrev markTy := p w (p w w)
abbrev metaTy := p w w

def frontier (z : Task d j N₀) (i : ℕ) : Cell markTy :=
  (extent z.u.s.r i,reach z.u.s.r z.u.N i,extent z.u.s.r (reach z.u.s.r z.u.N i))

def splitData (z : Task d j N₀) : Cell metaTy := (pivot z.u.s,(left z.u.s).N)

def splitEnv (d j N₀ : ℕ) (cl : Paint) := (env d j N₀ cl).extend metaTy splitData

theorem access (d j N₀ : ℕ) (cl : Paint) :
    (splitEnv d j N₀ cl).FreeReads (env d j N₀ cl) id :=
  FreeReads.extend _ (t:=metaTy) _

theorem locate (cl : Paint) : (env d j N₀ cl).Moves W metaTy splitData := by
  let I := Task d j N₀
  let l (z : I) := z.u.s.l
  let b := env d j N₀ cl
  have a : b.Moves l markTy (fun z => frontier z (l z)) := by
    refine sweep (t:=markTy) (lenWord cl) frontier
      ((Can.wc 1).pair ((Can.wc 0).pair (Can.wc 1))) ?_
    intro c e f ix v
    have sz := (sizeWord cl).transfer e
    have r : c.FreeWord (fun t => t.i.u.s.r t.j) :=
      ⟨(Moves.transfer (scanNow (t:=w) (x:=fun z => z.u.s.r)
        (keyNow cl).snd.snd.fst) f).toPoly _,
        sz.small.mono fun t => (t.i.u.rad _ t.hj).trans t.i.u.m_le⟩
    have x : c.FreeWord (fun t => extent t.i.u.s.r t.j) :=
      ⟨v.fst.toPoly _,sz.small.mono fun t => t.i.u.s.good.extent_le t.hj.le⟩
    have y := x.mul r
    have q := (x.mul x).cmp sz
    refine (y.toMoves.pair (q.toMoves.branch v.snd (((ix.add (.wc 1)).toMoves).pair
      y.toMoves))).congr ?_
    intro t
    simp only [frontier,reach,extent]
    split <;> simp [extent]
  exact a.snd.mono fun z => z.u.len_le.trans z.shape_le

theorem pivotWord (cl : Paint) :
    (splitEnv d j N₀ cl).FreeWord (fun z => pivot z.u.s) :=
  ⟨Can.second.fst,((lenWord cl).transfer (access ..)).small.mono fun z => Cut.fits z.u.s⟩

theorem leftWord (cl : Paint) :
    (splitEnv d j N₀ cl).FreeWord (fun z => (left z.u.s).N) :=
  ⟨Can.second.snd,((sizeWord cl).transfer (access ..)).small.mono fun z => left_small z.u.s⟩

theorem rightWord (cl : Paint) :
    (splitEnv d j N₀ cl).FreeWord (fun z => (right z.u.s).N) := by
  apply (((sizeWord cl).transfer (access ..)).div (leftWord cl)).congr
  intro z
  change z.u.s.N/(left z.u.s).N = _
  rw [total z.u.s,Nat.mul_div_cancel_left _ (left z.u.s).good.extent_pos]
variable {K : ℕ} (h : Admits N₀ K)

theorem first_key (cl : Paint) : (splitEnv d (j+1) K cl).Moves W keyTy
    (fun z => (firstKey h z.u).key) := by
  let b := splitEnv d (j+1) K cl
  let l (z : Task d (j+1) K) := pivot z.u.s
  have t := (keyNow cl).transfer (access d (j+1) K cl)
  have v : b.Moves l (a w) (fun z => Tape.tab (l z) z.u.s.r) := by
    refine arrayNow (t:=w) (pivotWord cl) (fun z => z.u.s.r) ?_
    exact Can.pick (t:=w) (n:=fun i : During l => i.i.u.s.l) (fun i => i.i.u.s.r)
      (Moves.transfer t.snd.snd.fst (FreeReads.scan b l)) Can.second
      (fun i => i.hj.trans_le (Cut.fits _))
  have g := v.mono (W':=W) (fun z => (Cut.fits z.u.s).trans (z.u.len_le.trans z.shape_le))
  exact (pivotWord cl).toMoves.anyCost.pair
    (t.snd.fst.anyCost.pair (g.pair t.snd.snd.snd.anyCost))

theorem last_key (cl : Paint) : (splitEnv d (j+1) K cl).Moves W keyTy
    (fun z => (lastKey h z.u).key) := by
  let b := splitEnv d (j+1) K cl
  let l (z : Task d (j+1) K) := z.u.s.l-pivot z.u.s
  have t := (keyNow cl).transfer (access d (j+1) K cl)
  have p : b.FreeWord l := ((lenWord cl).transfer (access ..)).sub (pivotWord cl)
  have v : b.Moves l (a w) (fun z => Tape.tab (l z) (shiftedAxes z.u.s.r (pivot z.u.s))) := by
    refine arrayNow (t:=w) p (fun z => shiftedAxes z.u.s.r (pivot z.u.s)) ?_
    have a := FreeReads.scan b l
    have q := ((pivotWord cl).transfer a).add (scanIndex p)
    exact Can.pick (t:=w) (n:=fun i : During l => i.i.u.s.l) (fun i => i.i.u.s.r)
      (Moves.transfer t.snd.snd.fst a) q.toMoves (fun i => by
        have u := i.hj
        change pivot i.i.u.s+i.j < _
        unfold l at u
        omega)
  have g := v.mono (W':=W) fun z => (Nat.sub_le ..).trans (z.u.len_le.trans z.shape_le)
  exact p.toMoves.anyCost.pair
    (t.snd.fst.anyCost.pair (g.pair t.snd.snd.snd.anyCost))
end Task
end
end Sharp.Cyclic.Pass

/-! # Linear-cost grid permutations for the two child calls -/
namespace Sharp.Cyclic.Pass
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Pro9.B10.Q64
open Walsh.BatchGates (tableTy wireTy)
open Sharp.Ram (Grid rows)
open Sharp.Uniform
noncomputable section
variable {j n k : ℕ} {cl : Paint}
open DigitArith
variable {ι : Type} {b : Bench false ι}
  {s t a₁ b₁ lane : ι → ℕ} {X : ι → Grid}

theorem routeRows (u v : ι → ℕ → ℕ → ℕ)
    (hs : b.FreeWord s) (ht : b.FreeWord t)
    (read : b.Now (tableTy cl) (fun i => rows (a₁ i) (b₁ i) (X i)))
    (addr : ∀ {κ : Type} {c : Bench false κ} {f : κ → ι}, c.FreeReads b f →
      ∀ {i j : κ → ℕ}, c.FreeWord i → c.FreeWord j →
        c.FreeWord (fun z => u (f z) (i z) (j z)) ∧ c.FreeWord (fun z => v (f z) (i z) (j z)))
    (size : ∀ z i j, i < s z → j < t z → u z i j < a₁ z ∧ v z i j < b₁ z) :
    b.Moves (fun i => s i*(t i+1)) (tableTy cl)
      (fun z => rows (s z) (t z) fun i j => X z (u z i j) (v z i j)) := by
  let q i k j := X i (u i k j) (v i k j)
  let e := FreeReads.scan b s
  let l (x : During s) := t x.i
  have p : (b.scan s).FreeWord l := ht.transfer e
  have g : (b.scan s).Moves l (wireTy cl) (fun x => Tape.tab (l x) (q x.i x.j)) := by
    refine arrayNow (t:=c cl) p (fun x => q x.i x.j) ?_
    let r := FreeReads.scan (b.scan s) l
    obtain ⟨x,y⟩ := addr (r.next e) ((scanIndex hs).transfer r) (scanIndex p)
    have row := Can.pick (t:=wireTy cl) (n:=fun z : During l => a₁ z.i.i)
      (fun z i => Tape.tab (b₁ z.i.i) (X z.i.i i)) (read.transfer (r.next e)) x.toMoves
      (fun z => (size _ _ _ z.i.hj z.hj).1)
    exact Can.pick (t:=c cl) (n:=fun z : During l => b₁ z.i.i)
      (fun z => X z.i.i (u z.i.i z.i.j z.j)) row y.toMoves
      (fun z => (size _ _ _ z.i.hj z.hj).2)
  refine (arrayM (t:=wireTy cl) (u:=fun z _ => t z) hs
    (fun z i => Tape.tab (t z) (q z i)) g).mono ?_
  intro z
  rw [Bill.constant,Nat.mul_succ,Nat.add_comm]

theorem starter (ha : b.FreeWord a₁) (hb : b.FreeWord b₁) (hp : b.FreeWord lane)
    (pos : ∀ i, 0 < lane i) (sz : ∀ i, s i = a₁ i*b₁ i)
    (read : b.Now (tableTy cl) (fun i => rows (s i) (lane i) (X i))) :
    b.Moves (fun i => b₁ i*(a₁ i*lane i+1)) (tableTy cl)
      (fun i => rows (b₁ i) (a₁ i*lane i) (startGrid (b₁ i) (lane i) (X i))) := by
  refine routeRows (fun z i j => j/lane z*b₁ z+i) (fun z _ j => j%lane z) hb
    (ha.mul hp) read ?_ ?_
  · intro κ c f e i j x y
    exact ⟨((y.div (hp.transfer e)).mul (hb.transfer e)).add x,y.residue (hp.transfer e)⟩
  intro z i j u v
  rw [sz]
  exact ⟨lt_join ((Nat.div_lt_iff_lt_mul (pos z)).mpr v) u,Nat.mod_lt _ (pos z)⟩

theorem changer (ha : b.FreeWord a₁) (hb : b.FreeWord b₁) (hp : b.FreeWord lane)
    (pos : ∀ i, 0 < lane i)
    (read : b.Now (tableTy cl) (fun i => rows (b₁ i) (a₁ i*lane i) (X i))) :
    b.Moves (fun i => a₁ i*(b₁ i*lane i+1)) (tableTy cl)
      (fun i => rows (a₁ i) (b₁ i*lane i) (changeGrid (lane i) (X i))) := by
  refine routeRows (fun z _ j => j/lane z) (fun z i j => i*lane z+j%lane z)
    ha (hb.mul hp) read ?_ ?_
  · intro κ c f e i j x y
    exact ⟨y.div (hp.transfer e),(x.mul (hp.transfer e)).add (y.residue (hp.transfer e))⟩
  intro z i j u v
  exact ⟨(Nat.div_lt_iff_lt_mul (pos z)).mpr v,lt_join u (Nat.mod_lt _ (pos z))⟩

theorem finisher (hs : b.FreeWord s) (hb : b.FreeWord b₁) (hp : b.FreeWord lane)
    (pos : ∀ i, 0 < b₁ i) (sz : ∀ i, s i = a₁ i*b₁ i)
    (read : b.Now (tableTy cl) (fun i => rows (a₁ i) (b₁ i*lane i) (X i))) :
    b.Moves (fun i => s i*(lane i+1)) (tableTy cl)
      (fun i => rows (s i) (lane i) (endGrid (b₁ i) (lane i) (X i))) := by
  refine routeRows (fun z i _ => i/b₁ z) (fun z i j => i%b₁ z*lane z+j)
    hs hp read ?_ ?_
  · intro κ c f e i j x y
    exact ⟨x.div (hb.transfer e),((x.residue (hb.transfer e)).mul (hp.transfer e)).add y⟩
  intro z i j u v
  rw [sz] at u
  exact ⟨(Nat.div_lt_iff_lt_mul (pos z)).mpr u,lt_join (Nat.mod_lt _ (pos z)) v⟩
end
end Sharp.Cyclic.Pass

/-! # Exchanging one half power of spectators for one level of bisection -/
namespace Sharp.Cyclic.Pass
open OAI.PowerSaving RAM Ty Bench AxisTensor
open Pro9.B10.Q64
open Walsh.BatchGates (tableTy)
open Sharp.Ram (rows)
open Sharp.Uniform
noncomputable section
variable {j N₀ d : ℕ} {cl : Paint}
variable {K : ℕ} (h : Admits N₀ K) (a : Handles (d+1) j N₀) (cl : Paint)

include a in
theorem child {ι : Type} {b : Bench false ι} {W : ι → ℕ}
    (f : ι → Task (d+1) j N₀) (size : ∀ i, (f i).W ≤ W i)
    (room : Small b.size W)
    (g : b.Moves W (tray cl) (fun i => (f i).input cl)) :
    b.Moves W (tableTy cl) (fun i => (f i).output) :=
  g.then_do (((Can.reindex (a cl) f).ambient (room.mono size)).mono size)
include a in
/-- Run the suffix child using all choices of prefix as spectators. -/
theorem firstPass : (Task.splitEnv d (j+1) K cl).Moves Task.W (tableTy cl)
    (fun z => (onRight h z).output) := by
  let e := Task.access d (j+1) K cl
  have p := (Task.countWord cl).transfer e
  have l := Task.leftWord (d:=d) (j:=j+1) (N₀:=K) cl
  have r := Task.rightWord (d:=d) (j:=j+1) (N₀:=K) cl
  have m := starter l r p Task.pos (fun z => Cut.total z.u.s) ((Task.dataNow cl).transfer e)
  have g := m.mono (W':=Task.W) fun z =>
    (onRight h z).space_le.trans (right_price h z)
  apply child a cl (onRight h) (right_price h) (Small.self _)
  exact (Task.last_key h cl).pair ((l.mul p).toMoves.anyCost.pair g)
include h a in
/-- Run the prefix child on the transposed result and restore input layout. -/
theorem bothPasses : Handles d (j+1) K := by
  intro cl
  let I := Task d (j+1) K
  let b := Task.splitEnv d (j+1) K cl
  let y (z : I) := (onRight h z).output
  let c := b.extend (tableTy cl) y
  let e := FreeReads.extend b (t:=tableTy cl) y
  let f := e.next (Task.access d (j+1) K cl)
  have p := (Task.countWord cl).transfer f
  have l := (Task.leftWord cl).transfer e
  have r := (Task.rightWord cl).transfer e
  have input : c.Now (tableTy cl) (fun z => rows (Cut.right z.u.s).N
      ((Cut.left z.u.s).N*z.P) (transform (onRight h z).u.s (onRight h z).X)) :=
    newestMoves (t:=tableTy cl) b y
  have m := changer l r p Task.pos input
  have g := m.mono (W':=Task.W) fun z => (onLeft h z).space_le.trans (left_price h z)
  have last : c.Moves Task.W (tableTy cl) (fun z => (onLeft h z).output) :=
    child a cl (onLeft h) (left_price h) (Small.self _)
      (((Task.first_key h cl).transfer e).pair ((r.mul p).toMoves.anyCost.pair g))
  let w' (z : I) := (onLeft h z).output
  let t := c.extend (tableTy cl) w'
  let e' := FreeReads.extend c (t:=tableTy cl) w'
  have endData : t.Now (tableTy cl) (fun z => rows (Cut.left z.u.s).N
      ((Cut.right z.u.s).N*z.P) (transform (onLeft h z).u.s (onLeft h z).X)) :=
    newestMoves (t:=tableTy cl) c w'
  have out := finisher ((Task.sizeWord cl).transfer (e'.next f)) (r.transfer e') (p.transfer e')
    (fun z => (Cut.right z.u.s).good.extent_pos) (fun z => Cut.total z.u.s) endData
  have done := (Task.locate cl).bind ((firstPass h a cl).bind
    (last.bind (out.mono Task.space_le)))
  exact done.congr (tensor_split h)

theorem lower : Level (d+1) → Level d := by
  rintro ⟨j,N₀,a⟩
  obtain ⟨K,h⟩ := admits N₀
  exact ⟨j+1,K,bothPasses h a⟩

theorem remove (x : Level d) : Level 0 := by
  induction d with
  | zero => exact x
  | succ d ih => exact ih (lower x)
end
end Sharp.Cyclic.Pass
