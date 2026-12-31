import Submission.Sharp.UniformAlphabet
import Submission.Sharp.Thin

set_option autoImplicit false

set_option maxHeartbeats 1100000
set_option maxRecDepth 7800

/-! # Padding an indexed sum to a prescribed number of colors -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
    {X Y : ι → Type} {x : Space b X} {y : Space b Y}
    {f : κ → ι} {A : Mat X Y} {P : ι → Prop}

theorem Entry.cases (t : b.Decides P)
    (h : Entry (x.via (restricted b P)) (y.via (restricted b P)) (fun i => A i.val))
    (g : Entry (x.via (restricted b fun i => ¬P i)) (y.via (restricted b fun i => ¬P i))
      (fun i => A i.val)) :
    Entry x y A := by
  constructor
  intro κ c f e u v a l
  apply Weight.cases (decidesVia t e)
  · let r := restricted c (fun j => P (f j))
    let o : (c.onlyWhere fun j => P (f j)).PolyReads (b.onlyWhere P)
        (fun i => ⟨f i.val,i.property⟩) := ⟨(r.next e).whtInputs,(r.next e).size⟩
    exact h.get o _ _ (draw r a) (draw r l)
  · let r := restricted c (fun j => ¬P (f j))
    let o : (c.onlyWhere fun j => ¬P (f j)).PolyReads (b.onlyWhere fun i => ¬P i)
        (fun i => ⟨f i.val,i.property⟩) := ⟨(r.next e).whtInputs,(r.next e).size⟩
    exact g.get o _ _ (draw r a) (draw r l)
variable {M : Matrices Y X} {k : ι → ℕ} [∀ i, Fintype (X i)]

def padded (y : Space b Y) (M : Matrices Y X) (k : ι → ℕ) (i : ι) (a : Fin (k i)) :=
  if h : a.val < y.n i then M i ((y.id i).symm ⟨a.val,h⟩) else 0

theorem Lines.entry (h : Lines y x M) (e : c.PolyReads b f) {u : ∀ j, Y (f j)}
    (a : c.PolyWord fun j => y.rank (f j) (u j)) :
    Entry (x.via e) (x.via e) (fun j => M (f j) (u j)) :=
  h.coeff.via (y.select e u a)

theorem Lines.pad (h : Lines y x M) (n : b.PolyWord k) :
    Lines (Space.fin n) x (padded y M k) := by
  let w := Space.fin n
  constructor
  · let P (i : Σ j, Fin (k j)) := i.2.val < y.n i.1
    have p : w.scan.Decides P := Decides.lt w.token (draw w.base y.size)
    apply Entry.cases p
    · let e := restricted w.scan P
      let v (i : Subtype P) := (y.id i.val.1).symm ⟨i.val.2.val,i.property⟩
      refine (h.entry (e.next w.base) (u:=v) ((draw e w.token).congr ?_)).congr ?_
      · intro i
        simp [Space.rank,v,w,Space.fin]
        rfl
      · intro i
        rw [padded,dite_eq_left i.property]
    · refine Entry.zero.congr fun i => ?_
      rw [padded,dite_eq_right i.property]
  · intro i a
    unfold padded
    split
    · exact h.sparse _ _
    simp [Sparse]
omit [∀ i, Fintype (X i)] in
theorem padded_eq [∀ i, Fintype (Y i)] (y : Space b Y) (M : Matrices Y X)
    (fit : ∀ i, y.n i ≤ k i) (i : ι) : ∑ j, M i j = ∑ a, padded y M k i a := by
  let s := (y.id i).toEmbedding.trans (Fin.castLEEmb (fit i))
  apply Fintype.sum_of_injective _ s.injective
  · intro a miss
    have hi : ¬a.val < y.n i := by
      intro h
      apply miss
      refine ⟨(y.id i).symm ⟨a.val,h⟩,Fin.ext ?_⟩
      change (y.id i ((y.id i).symm _)).val = _
      rw [Equiv.apply_symm_apply]
    rw [padded,dite_eq_right hi]
  · intro a
    have z : (s a).val < y.n i := (y.id i a).isLt
    rw [padded,dite_eq_left z]
    change M i a = M i ((y.id i).symm (y.id i a))
    rw [Equiv.symm_apply_apply]
end
end Sharp.Uniform

/-! # Uniform outward and return stars via center counts -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Stars Sites Pro9.B10.Q64
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {k d : ι → ℕ} {X : ι → Type}

theorem Weight.half : Weight b (fun _ => 1/2) :=
  (pair (.wc 1) (.wc 0) (.wc 2) (fun _ => Nat.zero_lt_two)).congr fun _ => by simp

abbrev starCost (k : ℕ) := (Y (k*k))^46

namespace Palette
variable (p : Palette b k) (x : Space b X)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {large : Small b.size fun i => (p.symbol x).n i ^ k i}

abbrev grid (large : Small b.size fun i => (p.symbol x).n i ^ k i) :=
  p.index.arr (p.symbol x) large

theorem jump : Per (p.grid x large) d
    (fun i => total (Fin (k i)) ((p.L i).jump (X i))) (fun i => starCost (k i)) := by
  let z := p.labels.prod x
  have full : Small b.size fun i => (2^k i*z.n i)^k i :=
    large.mono fun i => by
      change (2^k i*(2^Y (4*k i)*x.n i))^k i ≤ (2^Y (4*k i)*(2^k i*x.n i))^k i
      rw [Nat.mul_left_comm (2^k i)]
  have u : Small b.size fun i => z.n i^k i :=
    full.mono fun i => Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) _
  have r := Per.rawTotal (x:=z) (d:=d) (h:=p.count) (small:=p.small) (full:=full) p.large u
  refine r.totalRelabel (p.decode x) ?_
  intro i u v
  simp [Alphabet.jump,Matrix.reindex_apply]

theorem centers : Per (p.grid x large) d
    (fun i => total (Fin (k i)) (Matrix.diagonal (Alphabet.center :
      Symbol (k i) (Y (4*k i)) (X i) → ℚ))) (fun _ => 1) := by
  let w := p.symbol x
  let q := p.via w.base
  have a : CubeWord w.scan (fun j => j.2.1) :=
    ⟨Space.fst (x:=q.labels) (y:=q.register.prod (x.via w.base)) (a:=Sigma.snd) w.token⟩
  exact Per.totalDiag (x:=w)
    (v:=fun _ => Alphabet.center) (Weight.branch (a.eq q.zero) Weight.one Weight.zero).scalar

theorem out :
    Per (p.grid x large) d (fun i => total (Fin (k i)) ((p.L i).out (X i)))
      (fun i => 6*starCost (k i)+14) ∧
    Per (p.grid x large) d (fun i => total (Fin (k i)) ((p.L i).out (X i)).transpose)
      (fun i => 6*starCost (k i)+14) := by
  have a := p.jump x (large:=large) (d:=d)
  have s := p.centers x (large:=large) (d:=d)
  have t := a.totalBracket s
  have r := t.totalBracket s
  constructor
  · refine (((r.add t).smul Weight.half).mono (fun i => by omega)).congr fun i => ?_
    rw [((p.L i).split_star (X i)).1,total_smul,total_add]
  · refine (((r.sub t).smul Weight.half).mono (fun i => by omega)).congr fun i => ?_
    rw [((p.L i).split_star (X i)).2,total_smul,total_sub]
end Palette
end
end Sharp.Uniform

/-! # A uniform packed label space for the isolated star ports -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Stars Sites Pro9.B10.Q64
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {k : ι → ℕ} {X I : ι → Type}

def Bundle.ofScan (s : Space b I) {Z : ∀ i, I i → Type}
    (z : Space s.scan (fun j => Z j.1 j.2)) : Bundle s Z :=
  ⟨fun i t => z.n ⟨i,t⟩,fun i t => z.id ⟨i,t⟩,fun e u v => draw (s.select e u v) z.size⟩

theorem Pred.le {x : Space b X} [∀ i, Fintype (X i)] {Q : ∀ i, X i → Prop}
    [∀ i, DecidablePred (Q i)] (h : Pred x Q) (i : ι) : h.sub.n i ≤ x.n i := by
  rw [← h.sub.card,← x.card]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

namespace Palette
variable (p : Palette b k) (x : Space b X)

theorem quiet : Pred p.labels (fun i s => ¬(s = 0 ∨ s = (p.L i).star)) := by
  constructor
  intro κ c f e u a
  have q : CubeWord c u := ⟨a⟩
  exact ((q.eq (p.via e).zero).neg.both (q.eq (p.via e).star).neg).of_iff fun _ => by tauto

theorem others : Pred (p.index.via p.index.base) (fun j t => t ≠ j.2) := by
  constructor
  intro κ c f e u a
  exact (Decides.eq a (draw e p.index.token)).neg.of_iff fun _ => not_congr Fin.ext_iff

def passive := p.quiet.sub.prod (p.register.prod x)
variable (large : Small b.size fun i => (p.symbol x).n i ^ k i)

include large in
theorem arraySize : Small p.index.scan.size fun j =>
    (p.passive x).n j.1 ^ p.others.sub.n j := by
  refine ((large.add (.const _ 1)).reindex Sigma.fst).mono fun j => ?_
  have lo : (p.passive x).n j.1 ≤ (p.symbol x).n j.1 :=
    Nat.mul_le_mul_right _ (p.quiet.le _)
  have hi : p.others.sub.n j ≤ k j.1 := p.others.le j
  refine (Nat.pow_le_pow_left lo _).trans ?_
  by_cases h : (p.symbol x).n j.1 = 0
  · by_cases v : p.others.sub.n j = 0
    · rw [v,pow_zero]; omega
    rw [h,zero_pow v]
    exact Nat.zero_le _
  exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) hi).trans (Nat.le_succ _)

def rest := p.others.sub.arr ((p.passive x).via p.index.base) (p.arraySize x large)

def portBundle : Bundle p.index
    (fun i t => Cube (k i) × ({j : Fin (k i) // j ≠ t} → (p.L i).Neutral × Cube (k i) × X i)) :=
  Bundle.ofScan p.index ((p.register.via p.index.base).prod (p.rest x large))

abbrev ports : Space b (fun i => (p.L i).Label (X i)) := (p.portBundle x large).sig
end Palette
end
end Sharp.Uniform

/-! # The star commutator for matchings with repeated entries -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Stars Sites Cluster
variable {X : Type} [Fintype X] [DecidableEq X] {d k : ℕ}
  {A : Matrix X X ℚ} (L : Alphabet k d) (M : Stars.Matching k (0 : Matrix X X ℚ))
  (w : Fin k → X → ℚ)

theorem toll_first :
    bracket (Matrix.diagonal (toll L w)) (L.out X) = Matrix.diagonal (toll L w) * L.out X := by
  have z : L.out X * Matrix.diagonal (toll L w) = 0 := by
    ext x y
    by_cases h : y.1 = 0
    · simp [Matrix.mul_diagonal,toll,h]
    · simp [Matrix.mul_diagonal,L.out_apply,h]
  rw [bracket,z,sub_zero]

theorem through (x y : Symbol k d X) (hy : y.1 = 0) :
    ((L.back M * Matrix.diagonal (toll L w)) * L.out X) x y =
      ∑ p, (if x = (L.star,y.2.1,M.perm p y.2.2) then (1:ℚ) else 0) * w p y.2.2 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Alphabet.out,Matrix.of_apply,hy,ite_true,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_eq_single_of_mem (L.leaf p,y.2) (mem_univ _)]
  · rcases y with ⟨s,e,v⟩
    simp [L.back_leaf,toll]
  intro z _ nz
  simp [nz]

theorem double (eqn : ∀ y x, A y x = ∑ j, if y = M.perm j x then w j x else 0) :
    bracket (L.back M) (bracket (Matrix.diagonal (toll L w)) (L.out X)) = L.arrow A := by
  rw [toll_first,bracket,Matrix.mul_assoc (Matrix.diagonal _),L.back_first,
    Matrix.mul_zero,sub_zero,← Matrix.mul_assoc]
  ext x y
  by_cases h : y.1 = 0
  · rw [through L M w x y h]
    rcases x with ⟨s,e,v⟩
    simp only [Alphabet.arrow,Matrix.of_apply,h,true_and,Prod.mk.injEq]
    by_cases hs : s = L.star
    · by_cases he : e = y.2.1
      · rw [eqn v y.2.2]
        simp [hs,he,ite_mul]
      · simp [hs,he]
    · simp [hs]
  · simp [Alphabet.arrow,h,Matrix.mul_apply,L.out_apply]
end
end Sharp.Uniform

/-! # Conditional relabeling of each leaf and the diagonal toll -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Stars Sites Pro9.B10.Q64
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {k : ι → ℕ} {X : ι → Type} {x : Space b X} {A : Mat X X}

namespace Palette
variable (p : Palette b k)
    {u : ∀ i, Cube (Y (4*k i))}

theorem swapped (a : CubeWord b u) :
    CubeWord b (fun i => Equiv.swap 0 (p.L i).star (u i)) := by
  simp only [Equiv.swap_apply_def]
  exact CubeWord.branch (a.eq p.zero) p.star (CubeWord.branch (a.eq p.star) p.zero a)

theorem isLeaf (a : CubeWord b u) :
    Pred p.index (fun i j => (p.L i).leaf j = u i) :=
  ⟨fun e j w => ((p.via e).leaf (u:=j) w).eq (a.via e)⟩

theorem which (a : CubeWord b u) (v : ∀ i, Fin (k i)) (e : ∀ i, (p.L i).leaf (v i) = u i) :
    b.PolyWord (fun i => (v i).val) :=
  (p.isLeaf a).find (u:=v) e (fun i _ h => (p.L i).leaf.injective (h.trans (e i).symm))
end Palette

namespace Pairs
variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (h : Pairs x A k) (p : Palette b k)

omit [∀ i, Fintype (X i)] in
theorem leafMove (e : c.PolyReads b f)
    {u : ∀ j, Cube (Y (4*k (f j)))} (a : CubeWord c u)
    {v : ∀ j, X (f j)} (w : c.PolyWord fun j => x.rank (f j) (v j)) :
    c.PolyWord fun j => x.rank (f j)
      (((p.L (f j)).atLeaf (Equiv.refl _) (fun l => (h.perm (f j) l).symm) (u j)) (v j)) := by
  let q := p.via e
  let R j := ∃ l, (q.L j).leaf l = u j
  apply casesN (q.isLeaf a).some
  · let r := restricted c R
    let l (i : Subtype R) := i.property.choose
    have eq (i : Subtype R) : (q.L i.val).leaf (l i) = u i.val := i.property.choose_spec
    have known := (q.via r).which (a.via r) l eq
    refine ((h.varying (r.next e) (p:=l) known).inv.get (PolyReads.along _ id)
      (fun i => v i.val) (draw r w)).congr ?_
    intro i
    rw [← eq i]
    change _ = x.rank _ (((q.L i.val).atLeaf (Equiv.refl (X (f i.val))) _ ((q.L i.val).leaf _)) _)
    rw [Alphabet.leaf_value]
    rfl
  · let r := restricted c (fun i => ¬R i)
    refine (draw r w).congr ?_
    intro i
    rw [Alphabet.atLeaf,Function.extend_apply' _ _ _ i.property]
    rfl
omit [∀ i, Fintype (X i)] in
theorem leafToll (e : c.PolyReads b f)
    {u : ∀ j, Cube (Y (4*k (f j)))} (a : CubeWord c u)
    {v : ∀ j, X (f j)} (w : c.PolyWord fun j => x.rank (f j) (v j)) :
    Weight c fun j => (p.L (f j)).atLeaf 0
      (fun l => h.weight (f j) l (v j)) (u j) := by
  let q := p.via e
  let R j := ∃ l, (q.L j).leaf l = u j
  apply Weight.cases (q.isLeaf a).some
  · let r := restricted c R
    let l (i : Subtype R) := i.property.choose
    have eq (i : Subtype R) : (q.L i.val).leaf (l i) = u i.val := i.property.choose_spec
    have known := (q.via r).which (a.via r) l eq
    refine (h.weighted (r.next e) (p:=l) known (u:=fun i => v i.val) (draw r w)).congr ?_
    intro i
    rw [← eq i]
    change _ = (q.L i.val).atLeaf _ _ ((q.L i.val).leaf _)
    rw [Alphabet.leaf_value]
  · refine Weight.zero.congr ?_
    intro i
    rw [Alphabet.atLeaf,Function.extend_apply' _ _ _ i.property]
omit [(i : ι) → Fintype (X i)] in
theorem twist :
    Func (p.symbol x) (p.symbol x)
      (fun i => (p.L i).twist (h.pairing i)) := by
  constructor
  intro μ r g e u z
  let a := p.via e
  let y := x.via e
  have c : CubeWord r (fun j => (u j).1) :=
    ⟨Space.fst (x:=a.labels) (y:=a.register.prod y) (a:=u) z⟩
  have w := Space.snd (x:=a.labels) (y:=a.register.prod y) (a:=u) z
  have l := Space.fst (x:=a.register) (y:=y) (a:=fun j => (u j).2) w
  have v := Space.snd (x:=a.register) (y:=y) (a:=fun j => (u j).2) w
  have j := h.leafMove p e c (v:=fun j => (u j).2.2) v
  let q i := (a.L i).twist (h.pairing (g i)) (u i)
  exact Space.pair (x:=a.labels) (y:=a.register.prod y)
    (u:=fun i => (q i).1) (v:=fun i => (q i).2) (a.swapped c).val
    (Space.pair (x:=a.register) (y:=y) (u:=fun i => (q i).2.1) (v:=fun i => (q i).2.2) l j)
omit [(i : ι) → Fintype (X i)] in
theorem toll :
    let s := p.symbol x
    Weight s.scan fun j => Uniform.toll (p.L j.1) (h.weight j.1) j.2 := by
  let s := p.symbol x
  let a := p.via s.base
  let y := x.via s.base
  have c : CubeWord s.scan (fun j => j.2.1) :=
    ⟨Space.fst (x:=a.labels) (y:=a.register.prod y) (a:=Sigma.snd) s.token⟩
  have w := Space.snd (x:=a.labels) (y:=a.register.prod y) (a:=Sigma.snd) s.token
  have v := Space.snd (x:=a.register) (y:=y) (a:=fun j => j.2.2) w
  exact h.leafToll p s.base c (v:=fun j => j.2.2.2) v
include h in
theorem arrow {d : ι → ℕ} {large : Small b.size fun i => (p.symbol x).n i ^ k i} :
    Per (p.grid x large) d
      (fun i => total (Fin (k i)) ((p.L i).arrow (A i)))
      (fun i => 127*starCost (k i)) := by
  obtain ⟨o,r⟩ := p.out x (large:=large) (d:=d)
  have v := r.totalRelabel (h.twist p) (large:=large)
    (C:=fun i => (p.L i).back (h.pairing i)) (fun i => (p.L i).back_apply (h.pairing i))
  have j := Per.totalDiag (x:=p.symbol x) (s:=p.index) (d:=d) (cap:=large)
    (v:=fun i => Uniform.toll (p.L i) (h.weight i)) (h.toll p).scalar
  refine ((v.totalBracket (j.totalBracket o)).mono ?_).congr fun i => ?_
  · intro i
    have : 0 < starCost (k i) := Nat.pow_pos (Nat.succ_pos _)
    omega
  · rw [Uniform.double (p.L i) (h.pairing i) (h.weight i) (h.eqn i)]
end Pairs
end
end Sharp.Uniform

/-! # Computing the two packing maps for the sparse boxes -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Stars Sites Pro9.B10.Q64
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {k : ι → ℕ} {X : ι → Type}

namespace Palette
variable (p : Palette b k) (x : Space b X)
    {large : Small b.size fun i => (p.symbol x).n i ^ k i}

theorem port {z : ∀ i, Cube (Y (4*k i))} (hz : CubeWord b z) :
    Func ((p.ports x large).prod x) (p.grid x large) (fun i => (p.L i).port (z i)) := by
  constructor
  intro κ c f e u a
  let t := p.portBundle x large
  let v j := (u j).1
  let l j := (v j).1
  have w := Space.fst (x:=(p.ports x large).via e) (y:=x.via e) (a:=u) a
  have y := Space.snd (x:=(p.ports x large).via e) (y:=x.via e) (a:=u) a
  have lval := Bundle.fst (d:=t.via e) (p:=v) w
  have data := Bundle.snd (d:=t.via e) (p:=v) w
  let r := p.index.select e l lval
  have bits := Space.fst (x:=p.register.via e) (y:=(p.rest x large).via r)
    (a:=fun j => (v j).2) data
  have rest := Space.snd (x:=p.register.via e) (y:=(p.rest x large).via r)
    (a:=fun j => (v j).2) data
  apply Space.build (x:=p.index.via e) (y:=(p.symbol x).via e)
    (cap:=(large.reindex _).trans e.size) (v:=fun j => (p.L (f j)).port (z (f j)) (u j))
  intro μ d g b' j h
  let P i := j i = l (g i)
  have q : d.Decides P := (Decides.eq h (draw b' lval)).of_iff fun _ => Fin.ext_iff
  apply casesN q
  · let s := (restricted d P).next b'
    let u' := s.next e
    have pair := Space.pair (x:=p.register.via u') (y:=x.via u')
      (u:=fun i => (v (g i.val)).2.1) (v:=fun i => (u (g i.val)).2)
      (draw s bits) (draw s y)
    refine (Space.pair (x:=p.labels.via u') (y:=(p.register.prod x).via u')
      (u:=fun i => z (f (g i.val))) (v:=fun i => ((v (g i.val)).2.1,(u (g i.val)).2))
      (draw u' hz.val) pair).congr ?_
    intro i
    rw [Alphabet.port,dite_eq_left i.property]
    rfl
  · let a' := restricted d (fun i => ¬P i)
    let s := a'.next b'
    let r' := s.next r
    let u' := s.next e
    let pos (i : {i // ¬P i}) : {m // m ≠ l (g i.val)} := ⟨j i.val,i.property⟩
    have val := (p.others.via r').lift (u:=pos) (draw a' h)
    let out i := (v (g i.val)).2.2 (pos i)
    have seen := Space.read (x:=p.others.sub.via r') (y:=(p.passive x).via u')
      (cap:=((p.arraySize x large).reindex _).trans r'.size)
      (u:=pos) (v:=fun i => (v (g i.val)).2.2) (draw s rest) val
    have quiet := Space.fst (x:=p.quiet.sub.via u') (y:=(p.register.prod x).via u') (a:=out) seen
    have tail := Space.snd (x:=p.quiet.sub.via u') (y:=(p.register.prod x).via u') (a:=out) seen
    have raw := p.quiet.forget.get u' _ quiet
    refine (Space.pair (x:=p.labels.via u') (y:=(p.register.prod x).via u')
      (u:=fun i => (out i).1.val) (v:=fun i => (out i).2) raw tail).congr ?_
    intro i
    rw [Alphabet.port,dite_eq_right i.property]
    rfl
end Palette
end
end Sharp.Uniform

/-! # A uniform sparse transform using ordinary binary adjacency -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
open Stars Sites Pro9.B10.Q64
open scoped Classical
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {k d W u : ι → ℕ} {X I : ι → Type}
    {x : Space b X} {l : Space b I} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {A : Mat X X}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

def side (a : Bool) {X : Type} (u : X) := (a,u)
omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem Func.side (x : Space b X) (a : Bool) : Func x x.doubled (fun _ => Uniform.side a) :=
  (show Func x (Space.fixed Bool) (fun _ _ => a) from
    ⟨fun _ _ _ => .wc ((Fintype.equivFin Bool) a).val⟩).pair (Func.id x)
omit [∀ i, DecidableEq (X i)] in
theorem Copies.undouble (h : Copies x.doubled l d (fun i => doubled (A i)) W) :
    Copies x l d A (fun i => 2*W i) := by
  refine (h.run.extract ((Func.id l).prod (Func.side x true))
    ((Func.id l).prod (Func.side x false)) ?_ (C:=2) ?_).congr ?_
  · intro i
    exact Function.Injective.prodMap Function.injective_id
      (fun _ _ e => congrArg Prod.snd e)
  · intro i
    change l.n i*(Fintype.card Bool*x.n i) ≤ 2*(l.n i*x.n i)
    rw [Fintype.card_bool,Nat.mul_left_comm]
  · intro i
    ext ⟨a,u⟩ ⟨b,v⟩
    simp [side,doubled]

namespace Palette
variable (p : Palette b k) (x : Space b X)
  {large : Small b.size fun i => (p.symbol x).n i ^ k i}

theorem packed (h : Per (p.grid x large) d
    (fun i => total (Fin (k i)) ((p.L i).arrow (A i))) W) :
    Copies x (p.ports x large) d A (fun i => 16*W i) := by
  refine (h.extract (p.port x p.star) (p.port x p.zero)
    (fun i => (p.L i).port_injective (.inl rfl)) (C:=16) ?_).congr ?_
  · intro i
    rw [← Space.card,← Space.card,Fintype.card_prod,← Nat.mul_assoc]
    exact (p.L i).ratio (X i) (p.pos i) (light (p.pos i)).1.le (light (p.pos i)).2
  · intro i
    exact (p.L i).port_extract (A i)
omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem allowance (sz : ∀ i, x.n i ≤ 2^u i) (i : ι) :
    (p.symbol x).n i ^ k i ≤ 2^extra (k i) (u i) := by
  change (2^Y (4*k i)*(2^k i*x.n i))^k i ≤ _
  rw [extra,pow_mul,pow_add,pow_add,pow_add]
  have lo : 2^Y (4*k i) ≤ 2^k i*2^3 :=
    (light (p.pos i)).2.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right 8 Nat.lt_two_pow_self.le)
  exact Nat.pow_le_pow_left (Nat.mul_le_mul lo (Nat.mul_le_mul_left _ (sz i))) _
end Palette

def matchBits (k u : ℕ) := extra k (u+1)

theorem Pairs.fast (h : Pairs x.doubled (fun i => doubled (A i)) k) (l : Space b I)
    (pos : ∀ i, 0 < x.n i) (sz : ∀ i, x.n i ≤ 2^u i)
    (need : ∀ i, 2^matchBits (k i) (u i) ≤ l.n i) :
    Copies x l d A (fun i => 8128*starCost (k i)) := by
  have small := l.size.small.mono need
  let p : Palette b k := ⟨h.size,h.pos,small.mono fun i =>
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))⟩
  have upper (i) : x.doubled.n i ≤ 2^(u i+1) := by
    change Fintype.card Bool*x.n i ≤ _
    rw [Fintype.card_bool,pow_succ,mul_comm]
    exact Nat.mul_le_mul_right _ (sz i)
  have large := small.mono (p.allowance x.doubled (u:=fun i => u i+1) upper)
  let s := p.ports x.doubled large
  have move := h.arrow p (large:=large) (d:=d)
  have ready := (p.packed x.doubled move).undouble
  have nonzero (i : ι) : 0 < s.n i := by
    rw [← s.card]
    have : Nonempty (X i) := Fintype.card_pos_iff.mp (by rw [x.card];exact pos i)
    by_contra! z
    let q := p.L i
    have r := q.ratio (Bool × X i) (p.pos i) (light (p.pos i)).1.le (light (p.pos i)).2
    rw [Nat.eq_zero_of_le_zero z,mul_zero,zero_mul] at r
    exact (not_le.mpr Fintype.card_pos) r
  have fit (i : ι) : s.n i ≤ l.n i := by
    rw [← s.card]
    have : Nonempty (X i) := Fintype.card_pos_iff.mp (by rw [x.card];exact pos i)
    exact (label_cap (X:=Bool × X i) (p.L i) (light (p.pos i)).2
      ((x.doubled.card i).le.trans (upper i))).trans (need i)
  exact (ready.cover l nonzero fit).mono fun i => by omega
end
end Sharp.Uniform

/-! # A sparse sum whose matching colors are provided by its terms -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
    {X Y : ι → Type} {x : Space b X} {y : Space b Y}
    {A : Mat X X} {f : κ → ι} [∀ i, Fintype (X i)]

namespace Mono
variable {X : Type} [Fintype X] {A : Matrix X X ℚ}

theorem matched (h : Sparse A 1) : Matching (cross (fun u v => A u v ≠ 0)) :=
  cross_match h.rows.single h.cols.single

def perm (h : Sparse A 1) := (matched h).swap

theorem eqn [DecidableEq X] (h : Sparse A 1) (u v : Bool × X) :
    doubled A u v = if u = perm h v then doubled A (perm h v) v else 0 := by
  by_cases eq : u = perm h v
  · rw [ite_eq_left eq,eq]
  rw [ite_eq_right eq]
  by_contra nz
  have q : u.1 = true ∧ v.1 = false := by
    by_contra p
    exact nz (by simp [doubled,p])
  have n : A u.2 v.2 ≠ 0 := by simpa [doubled,q] using nz
  exact eq ((matched h).choose (Or.inl ⟨q.2,q.1,n⟩)).symm
end Mono

omit [∀ i, Fintype (X i)] in
theorem Entry.doubled (h : Entry x x A) :
    Entry x.doubled x.doubled (fun i => Uniform.doubled (A i)) := by
  constructor
  intro κ c f e u v a z
  let m : Space c (fun _ => Bool) := Space.fixed Bool
  have ub := Space.fst (x:=m) (y:=x.via e) (a:=u) a
  have vb := Space.fst (x:=m) (y:=x.via e) (a:=v) z
  have ux := Space.snd (x:=m) (y:=x.via e) (a:=u) a
  have vx := Space.snd (x:=m) (y:=x.via e) (a:=v) z
  have q := (Coloring.boolKnown (u:=fun j => (u j).1) ub true).both
    (Coloring.boolKnown (u:=fun j => (v j).1) vb false)
  exact Weight.branch q (h.get e _ _ ux vx) Weight.zero

theorem Entry.perm (h : Entry x x A) (s : ∀ i, Sparse (A i) 1) :
    Func x.doubled x.doubled (fun i => Mono.perm (s i)) := by
  apply Matching.uniform (fun i => Mono.matched (s i))
  constructor
  intro κ c f e u z
  have l := Space.fst (x:=x.doubled.via e) (y:=x.doubled.via e) (a:=u) z
  have r := Space.snd (x:=x.doubled.via e) (y:=x.doubled.via e) (a:=u) z
  have a := (h.doubled.get e _ _ l r).isZero
  have v := (h.doubled.get e _ _ r l).isZero
  refine (a.both v).neg.of_iff fun i => ?_
  simp only [cross,Uniform.doubled,Matrix.of_apply,ite_eq_right_iff]
  tauto
variable {M : Matrices Y X} {k : ι → ℕ} [∀ i, DecidableEq (X i)] [∀ i, Fintype (Y i)]

def Lines.pairs (h : Lines y x M) (n : b.PolyWord k) (pos : ∀ i, 0 < k i)
    (fit : ∀ i, y.n i ≤ k i) :
    Pairs x.doubled (fun i => doubled (∑ j, M i j)) k where
  perm i p := Mono.perm ((h.pad n).sparse i p)
  weight i p z := doubled (padded y M k i p) (Mono.perm ((h.pad n).sparse i p) z) z
  eqn := by
    intro i u v
    simp_rw [← Mono.eqn]
    rw [padded_eq y M fit i]
    by_cases q : u.1=true ∧ v.1=false <;> simp [doubled,q,Matrix.sum_apply]
  size := n
  pos := pos
  varying := by
    intro κ c f e p a
    exact ((h.pad n).entry e (u:=p) a).perm (fun _ => (h.pad n).sparse _ _)
  weighted := by
    intro κ c f e p a u z
    have seen := (h.pad n).entry e (u:=p) a
    have w := (seen.perm (fun j => (h.pad n).sparse (f j) (p j))).get (PolyReads.along c id) u z
    exact seen.doubled.get (PolyReads.along c id) _ _ w z
end
end Sharp.Uniform

/-! # Directly adding all outputs of an indexed family -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X Y Z : ι → Type} {x : Space b X} {y : Space b Y} {z : Space b Z}
    {d : ι → ℕ} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem Does.reduce (y : Space b Y) (x : Space b X) :
    Does (y.prod x) x d (fun _ v i => ∑ t, v (t,i)) (fun i => y.n i*x.n i) := by
  let u := y.via x.base
  let p : Func u (x.via x.base) (fun j _ => j.2) := ⟨fun e _ _ => draw e x.token⟩
  let q := (Func.id u).pair p
  have h := Does.dot (d:=fun j => d j.1) (a:=fun _ _ => 1) q Can.one
  refine (Does.collect (x:=y.prod x) (g:=x) (d:=d) (W:=fun i _ => y.n i)
    (T:=fun _ v i => ∑ t, v (t,i)) (h.congr ?_)).mono ?_
  · intro j
    funext v w
    simp only [one_mul,_root_.id]
  · intro i
    simp [x.card i,Nat.mul_comm]

theorem Work.sum {M : ∀ i, Y i → Matrix (X i) (Z i) ℚ} [∀ i, Fintype (Z i)]
    {W : ∀ i, Y i → ℕ}
    (h : Work (x.via y.base) (z.via y.base) (fun j => d j.1)
      (fun j => M j.1 j.2) (fun j => W j.1 j.2)) :
    Work x z d (fun i => ∑ t, M i t) (fun i => (∑ t, W i t) + y.n i*x.n i) := by
  have e := Does.stack (x:=z) (y:=x) (g:=y) (d:=d) (L:=W) (A:=fun i t => act (M i t)) h
  refine (e.seq (Does.reduce y x)).congr fun i => ?_
  funext v u
  simp only [act,Function.comp_apply,Matrix.sum_apply,Rat.cast_sum,sum_mul]
  exact sum_comm

theorem Lines.run {M : Matrices Y X} (h : Lines y x M) :
    Per x d (fun i => ∑ t, M i t) (fun i => 2*y.n i) := by
  have q := Work.single (d:=fun j => d j.1) h.coeff (fun _ => h.sparse _ _)
  refine (Work.sum (x:=x) (z:=x) (y:=y) (M:=M) (W:=fun i _ => x.n i) (d:=d) q).mono ?_
  intro i
  simp [y.card i,two_mul,add_mul]
end
end Sharp.Uniform

/-! # Two uniform ways to pay for a list of partial monomials -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X Y I : ι → Type} {x : Space b X} {y : Space b Y} {l : Space b I}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Y i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {k u d W : ι → ℕ} {M : Matrices Y X}

theorem Lines.fast (h : Lines y x M) (l : Space b I) (n : b.PolyWord k) (pos : ∀ i, 0 < k i)
    (fit : ∀ i, y.n i ≤ k i) (live : ∀ i, 0 < x.n i) (sz : ∀ i, x.n i ≤ 2^u i)
    (need : ∀ i, 2^matchBits (k i) (u i) ≤ l.n i) :
    Copies x l d (fun i => ∑ t, M i t) (fun i => 8128*starCost (k i)) :=
  (h.pairs n pos fit).fast l live sz need

def Stock (l : Space b I) (d k u W : ι → ℕ) : Prop :=
  ∀ {X Y : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (Y i)]
    {x : Space b X} {y : Space b Y} {M : Matrices Y X},
    Lines y x M → (∀ i, y.n i ≤ k i) → (∀ i, 0 < x.n i) → (∀ i, x.n i ≤ 2^u i) →
    Copies x l d (fun i => ∑ t, M i t) W

theorem Stock.direct (large : ∀ i, 2*k i ≤ W i) : Stock l d k u W := by
  intro X Y _ _ _ x y M h fit _ _
  exact (h.run.copy l).mono fun i => (Nat.mul_le_mul_left _ (fit i)).trans (large i)

theorem Stock.ordinary (n : b.PolyWord k) (pos : ∀ i, 0 < k i)
    (need : ∀ i, 2^matchBits (k i) (u i) ≤ l.n i)
    (large : ∀ i, 8128*starCost (k i) ≤ W i) : Stock l d k u W := by
  intro X Y _ _ _ x y M h fit live sz
  exact (h.fast l n pos fit live sz need).mono large
end
end Sharp.Uniform
