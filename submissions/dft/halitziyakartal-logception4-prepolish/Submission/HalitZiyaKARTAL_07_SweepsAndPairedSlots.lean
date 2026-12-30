import Submission.HalitZiyaKARTAL_06_FamiliesAndShortCharts




section
namespace Graph.Signed.Sweep
open Lean.Grind Lean.Grind.Semiring
variable {K : Type} [CommRing K] {L : Layout} {w g k : Nat}

def mix (L : Layout) (a b : Nat) (p q : K) : Port.Row K where
  size := L.size
  width := 0
  positive := L.positive
  aligned := Nat.one_dvd _
  edges j := [⟨a,j,p,0⟩,⟨b,j,q,0⟩]


structure State (K : Type) where
  shape : Port.Shape
  store : Port.Store K

def extend (t : K) (rs : List (Port.Row K)) (n : Nat) (x : State K) : State K :=
  ⟨Port.finalSize rs n x.shape,Port.run (Window.arithmetic t) rs n x.store⟩
theorem extend_append (t : K) (rs ss : List (Port.Row K)) (n : Nat) (x : State K) :
    extend t (rs++ss) n x = extend t ss (n+rs.length) (extend t rs n x) := by
  rw [extend,Port.Box.append_size,Port.run_append];rfl

structure Cell (L : Layout) (g k : Nat) (K : Type) [CommRing K] where
  code : Port.Box K k L.size g
  live : code.rows.length ≠ 0
  action : A K Data

def Cell.Sound (t : K) (e : Cell L g k K) :=
  ∀ (x : Port.Store K) a f, L.Reads k x a f →
    L.Reads k (fun _ => e.code.eval t (x a)) 0 (fun h => e.action.app (f h))

variable {t : K} {x : State K} {f : Nat → Index Data → K}

def At (L : Layout) (k n : Nat) (x : State K)
    (f : Nat → Index Data → K) (a : Nat) (z : A K Data) :=
  a ≤ n ∧ x.shape a = L.size ∧ L.Reads k x.store a (fun h => z.app (f h))

def Held (L : Layout) (k n : Nat) (x : State K)
    (f : Nat → Index Data → K) (a : Nat → Nat) (z : Nat → A K Data) (N : Nat) :=
  ∀ j, j ≤ N → At L k n x f (a j) (z j)

variable {n a b N : Nat} {u v : A K Data} {us vs : Nat → A K Data}
  {as' bs : Nat → Nat}

theorem At.old (h : At L k n x f a u) (rs : List (Port.Row K)) (t : K) :
    At L k (n+rs.length) (extend t rs n x) f a u :=
  ⟨Nat.le_trans h.1 (Nat.le_add_right ..),(Port.Box.earlier _ _ _ h.1).trans h.2.1,
    fun h' d i hd hi => by
      change Port.run (Window.arithmetic t) rs n x.store a h' d i = _
      rw [Port.old _ _ _ _ _ h.1];exact h.2.2 h' d i hd hi⟩

theorem Held.old (h : Held L k n x f as' us N) (rs : List (Port.Row K)) (t : K) :
    Held L k (n+rs.length) (extend t rs n x) f as' us N :=
  fun j hj => (h j hj).old rs t

def Writes (L : Layout) (g k n : Nat) (x : State K) (t : K)
    (f : Nat → Index Data → K) (rs : List (Port.Row K)) (z : A K Data) :=
  Port.Good g (2^k) rs n x.shape ∧
    Port.finalSize rs n x.shape (n+rs.length) = L.size ∧
    L.Reads k (Port.run (Window.arithmetic t) rs n x.store) (n+rs.length) (fun h => z.app (f h))

variable {rs ss : List (Port.Row K)}
theorem Writes.here (h : Writes L g k n x t f rs u) :
    At L k (n+rs.length) (extend t rs n x) f (n+rs.length) u :=
  ⟨Nat.le_refl _,h.2⟩

theorem Writes.thenDo (h : Writes L g k n x t f rs u)
    (y : Writes L g k (n+rs.length) (extend t rs n x) t f ss v) :
    Writes L g k n x t f (rs++ss) v := by
  refine ⟨Port.Box.append_good h.1 y.1,?_⟩
  rw [Port.Box.append_size,Port.run_append,List.length_append,← Nat.add_assoc]; exact y.2

theorem combine (hu : At L k n x f a u) (hv : At L k n x f b v) (p q : K) :
    Writes L g k n x t f [mix L a b p q] (Op.scalar p*u + Op.scalar q*v) := by
  constructor
  · refine ⟨⟨.inl rfl,?_⟩,trivial⟩
    intro i hi e he
    simp [mix] at he
    rcases he with rfl|rfl
    · exact ⟨hu.1,by rw [hu.2.1];exact hi,Nat.pow_pos (by decide)⟩
    · exact ⟨hv.1,by rw [hv.2.1];exact hi,Nat.pow_pos (by decide)⟩
  · refine ⟨by simp [Port.finalSize,Port.put,mix],?_⟩
    intro h d j hd hj
    rw [List.length_singleton,Port.newest]
    simp only [mix,Port.Row.eval,ite_true,Port.sumEdges,Window.arithmetic,Nat.xor_zero,
      add_zero,hu.2.2 h d j hd hj,hv.2.2 h d j hd hj,Op.add_apply,Op.mul_apply,Op.scalar_apply]

theorem sub (hu : At L k n x f a u) (hv : At L k n x f b v) :
    Writes L g k n x t f [mix L a b 1 (-1)] (u-v) := by
  have he : Op.scalar (1:K)*u + Op.scalar (-1)*v = u-v := by
    apply Op.point; intro y j; simp only [Op.add_apply,Op.mul_apply,Op.scalar_apply,Op.sub_apply];grind
  rw [← he]; exact combine hu hv _ _

theorem add (hu : At L k n x f a u) (hv : At L k n x f b v) :
    Writes L g k n x t f [mix L a b 1 1] (u+v) := by
  have he : Op.scalar (1:K)*u + Op.scalar 1*v = u+v := by
    apply Op.point; intro y j; simp [one_mul]
  rw [← he]; exact combine hu hv _ _

theorem copy (hu : At L k n x f a u) :
    Writes L g k n x t f [mix L a a 1 0] u := by
  have he : Op.scalar (1:K)*u + Op.scalar 0*u = u := by
    apply Op.point; intro y j; simp [one_mul,zero_mul,add_zero]
  exact he ▸ combine hu hu 1 0

variable {e : Cell L g k K}
theorem applyCode (h : Cell.Sound t e) (hu : At L k n x f a u) :
    Writes L g k n x t f (e.code.place n a) (e.action*u) := by
  have ok := e.code.place_ok hu.1 hu.2.1
  have E : n+(e.code.place n a).length = e.code.dest n a := by
    rw [Port.Box.place_length,Port.Box.dest,Port.tau,ite_eq_right e.live]
  refine ⟨ok.1,?_⟩
  rw [E]
  refine ⟨ok.2,?_⟩
  intro z d j hd hj
  rw [e.code.place_eval t hu.1 x.store z d j hj]
  exact h _ a _ hu.2.2 z d j hd hj

abbrev Stage (K : Type) := Nat → Nat → List (Port.Row K)
def loop (C : Stage K) (n : Nat) : Nat → List (Port.Row K)
  | 0 => C 0 n
  | j+1 =>
    let prev := loop C n j
    prev ++ C (j+1) (n+prev.length)

def ptr (C : Stage K) (n j : Nat) := n+(loop C n j).length

structure Produces (L : Layout) (g k n : Nat) (x : State K) (t : K)
    (f : Nat → Index Data → K) (C : Stage K) (N : Nat) (z : Nat → A K Data) : Prop where
  legal : Port.Good g (2^k) (loop C n N) n x.shape
  held : Held L k (ptr C n N) (extend t (loop C n N) n x)
    f (ptr C n) z N

theorem start {C : Stage K} {z : Nat → A K Data}
    (h : Writes L g k n x t f (C 0 n) (z 0)) :
    Produces L g k n x t f C 0 z := by
  refine ⟨h.1,?_⟩
  intro j hj
  have eq : j = 0 := by omega
  subst j; exact h.here

theorem advance {C : Stage K} {z : Nat → A K Data}
    (h : Produces L g k n x t f C N z)
    (y : Writes L g k (ptr C n N) (extend t (loop C n N) n x)
      t f (C (N+1) (ptr C n N)) (z (N+1))) :
    Produces L g k n x t f C (N+1) z := by
  refine ⟨Port.Box.append_good h.legal y.1,?_⟩
  intro j hj
  unfold ptr
  rw [loop,extend_append,List.length_append,← Nat.add_assoc]
  by_cases eq : j = N+1
  · subst j
    rw [loop,List.length_append,← Nat.add_assoc]
    exact y.here
  · exact (h.held j (by omega)).old _ t

def point (e : Cell L g k K) (a : Nat → Nat) : Stage K :=
  fun j n => e.code.place n (a j)

theorem point_ok (h : Cell.Sound t e) (r : Held L k n x f as' us N) :
    Produces L g k n x t f (point e as') N
      (fun j => Cell.action e * us j) := by
  induction N with
  | zero => exact start (applyCode h (r 0 (Nat.le_refl _)))
  | succ N ih =>
    apply advance (ih (fun i hi => r i (by omega)))
    exact applyCode h ((r _ (Nat.le_refl _)).old _ t)

def pass (e : Cell L g k K) (back : Bool) (a : Nat → Nat) : Stage K
  | 0,_ => [mix L (a 0) (a 0) 1 0]
  | j+1,n =>
    let rs := e.code.place n (if back then n else a j)
    rs ++ [mix L (a (j+1)) (n+rs.length) 1 (if back then -1 else 1)]

theorem pull_ok (h : Cell.Sound t e) (r : Held L k n x f as' us N) :
    Produces L g k n x t f (pass e true as') N
      (Slices.pull (Cell.action e) us) := by
  induction N with
  | zero => exact start (copy (r 0 (Nat.le_refl _)))
  | succ N ih =>
    have p := ih (fun i hi => r i (by omega))
    apply advance p
    rw [Slices.pull]
    have z := applyCode (t:=t) h (p.held N (Nat.le_refl _))
    exact z.thenDo (sub (((r _ (Nat.le_refl _)).old _ t).old _ t) z.here)

theorem push_ok (h : Cell.Sound t e) (r : Held L k n x f as' us N) :
    Produces L g k n x t f (pass e false as') N
      (Slices.push (Cell.action e) 0 us) := by
  induction N with
  | zero =>
    apply start
    rw [Slices.push,mul_zero,add_zero]
    exact copy (r 0 (Nat.le_refl _))
  | succ N ih =>
    have p := ih (fun i hi => r i (by omega))
    apply advance p
    rw [Slices.push]
    have z := applyCode (t:=t) h ((r N (by omega)).old (loop (pass e false as') n N) t)
    exact z.thenDo (add (((r _ (Nat.le_refl _)).old _ t).old _ t) z.here)

#print axioms point_ok
#print axioms pull_ok
#print axioms push_ok
end Graph.Signed.Sweep

namespace Graph.Signed.Sweep
open Lean.Grind Lean.Grind.Semiring
variable {K : Type} [CommRing K] {L : Layout} {w g k : Nat}
  {n N : Nat} {t : K} {x : State K} {f : Nat → Index Data → K}
  {us vs : Nat → A K Data} {as' bs : Nat → Nat}

structure Batch (K : Type) where
  rows : List (Port.Row K)
  out : Nat → Nat

def one (n N : Nat) (C : Stage K) : Batch K := ⟨loop C n N,ptr C n⟩
def together (r s : Batch K) : Batch K := ⟨r.rows ++ s.rows,s.out⟩
def top (r : Batch K) (n : Nat) := n+r.rows.length

structure Result (L : Layout) (g k n : Nat) (x : State K) (t : K)
    (f : Nat → Index Data → K) (C : Batch K) (N : Nat) (z : Nat → A K Data) : Prop where
  legal : Port.Good g (2^k) C.rows n x.shape
  held : Held L k (top C n) (extend t C.rows n x) f C.out z N

theorem Produces.done {C : Stage K} (h : Produces L g k n x t f C N us) :
    Result L g k n x t f (one n N C) N us :=
  ⟨h.legal,h.held⟩

variable {r s : Batch K}
theorem Result.follow (h : Result L g k n x t f r N us)
    (j : Result L g k (top r n) (extend t r.rows n x) t f s N vs) :
    Result L g k n x t f (together r s) N vs := by
  refine ⟨Port.Box.append_good h.legal j.legal,?_⟩
  simp only [top,together,List.length_append,← Nat.add_assoc,extend_append]
  exact j.held

def difference (L : Layout) (a b : Nat → Nat) : Stage K :=
  fun i _ => [mix L (a i) (b i) 1 (-1)]

theorem diff_ok (r : Held L k n x f as' us N) (s : Held L k n x f bs vs N) :
    Produces L g k n x t f (difference L as' bs) N (fun i => us i - vs i) := by
  induction N with
  | zero => exact start (sub (r 0 (Nat.le_refl _)) (s 0 (Nat.le_refl _)))
  | succ N ih =>
    apply advance (ih (fun i hi => r i (by omega)) (fun i hi => s i (by omega)))
    exact sub ((r _ (Nat.le_refl _)).old _ t) ((s _ (Nat.le_refl _)).old _ t)


def layers (M : Cell L g k K) (X : Nat → Cell L g k K) (N : Nat) :
    Nat → Nat → (Nat → Nat) → Batch K
  | 0,n,a => one n N (point M a)
  | d+1,n,a =>
    let r := one n N (pass (X d) true a)
    let s := layers M X N d (top r n) r.out
    let u := one (top s (top r n)) N (pass (X d) false s.out)
    together r (together s u)

variable {M J : Cell L g k K} {X : Nat → Cell L g k K} {d : Nat}
theorem layers_ok (m : Cell.Sound t M) (l : ∀ i, i < d → Cell.Sound t (X i))
    (h : Held L k n x f as' us N) :
    Result L g k n x t f (layers M X N d n as') N
      (Slices.applyLayers (Cell.action M) (fun i => Cell.action (X i)) d us) := by
  induction d generalizing n x as' us with
  | zero => exact (point_ok m h).done
  | succ d ih =>
    have a := (pull_ok (t:=t) (l d (by omega)) h).done
    have b := ih (fun i hi => l i (by omega)) a.held
    have c := (push_ok (t:=t) (l d (by omega)) b.held).done
    exact a.follow (b.follow c)

def bracket (M J : Cell L g k K) (X : Nat → Cell L g k K) (N d n : Nat) (a : Nat → Nat) : Batch K :=
  let u := layers M X N d n a
  let v := one (top u n) N (point J u.out)
  let left := together u v
  let r := one (top left n) N (point J a)
  let s := layers M X N d (top r (top left n)) r.out
  let right := together r s
  let diff := one (top right (top left n)) N (difference L left.out right.out)
  together left (together right diff)

theorem bracket_ok (m : Cell.Sound t M) (j : Cell.Sound t J)
    (l : ∀ i, i < d → Cell.Sound t (X i)) (h : Held L k n x f as' us N) :
    Result L g k n x t f (bracket M J X N d n as') N
      (Slices.bracket (Cell.action M) (fun i => Cell.action (X i))
        d (Cell.action J) us) := by
  let u := layers M X N d n as'
  let v := one (top u n) N (point J u.out)
  let left := together u v
  let r := one (top left n) N (point J as')
  let s := layers M X N d (top r (top left n)) r.out
  let right := together r s
  have a := layers_ok (t:=t) m l h
  have b := a.follow (point_ok (t:=t) j a.held).done
  have c := (point_ok (t:=t) j (h.old left.rows t)).done
  have e := c.follow (layers_ok (t:=t) m l c.held)
  exact b.follow (e.follow (diff_ok (g:=g) (t:=t) (b.held.old right.rows t) e.held).done)

#print axioms layers_ok
#print axioms bracket_ok
end Graph.Signed.Sweep

namespace Graph.Signed.Sweep
open Lean.Grind Lean.Grind.Semiring Port.Box
variable {K : Type} [CommRing K] {L : Layout} {g k : Nat}

structure Meter (L : Layout) (g k : Nat) (K : Type) [CommRing K] where
  row : Port.Row K → Nat
  join : Nat
  same : ∀ (a b : Nat) (x y : K), row (mix L a b x y) = join
  stable : ∀ (e : Cell L g k K) n a, Port.bill row (e.code.place n a) = Port.bill row e.code.rows

variable (L g k K) in
def ledger (H : Nat) (rate : Nat → Nat) : Meter L g k K :=
  ⟨Port.price H rate,0,fun _ _ _ _ => rfl,fun e n a => e.code.place_cost H rate n a⟩

variable (L g k K) in
def scans : Meter L g k K :=
  ⟨Port.scans 1,3*L.size,by
    intro a b p q
    simp only [Port.scans,Port.Row.count,mix,List.length_cons,List.length_nil,
      Port.total_const,Nat.one_mul]
    omega,fun e n a => e.code.place_fee n a⟩

omit [CommRing K] in
theorem loop_bill (F : Port.Row K → Nat) (C : Stage K) (p q : Nat)
    (z : ∀ n, Port.bill F (C 0 n) = p)
    (s : ∀ i n, Port.bill F (C (i+1) n) = q) (n N : Nat) :
    Port.bill F (loop C n N) = p + N*q := by
  induction N with
  | zero => simp [loop,z]
  | succ N ih => rw [loop,append_fee,ih,s,Nat.succ_mul,Nat.add_assoc]

variable (B : Meter L g k K) (M J : Cell L g k K) (X : Nat → Cell L g k K)
def Meter.cost (B : Meter L g k K) (e : Cell L g k K) := Port.bill B.row e.code.rows

theorem point_bill (a : Nat → Nat) (n N : Nat) :
    Port.bill B.row (one n N (point M a)).rows = (N+1)*B.cost M := by
  rw [Nat.succ_mul,Nat.add_comm]
  exact loop_bill _ _ _ _ (fun i => B.stable M i (a 0))
    (fun j i => B.stable M i (a (j+1))) n N

theorem pass_bill (back : Bool) (a : Nat → Nat) (n N : Nat) :
    Port.bill B.row (one n N (pass M back a)).rows = B.join + N*(B.cost M+B.join) := by
  apply loop_bill
  · intro j; simp only [pass,Port.bill,B.same,Nat.add_zero]
  · intro j i
    rw [pass,append_fee,B.stable]
    simp only [Port.bill,B.same,Nat.add_zero,Meter.cost]

theorem diff_bill (a b : Nat → Nat) (n N : Nat) :
    Port.bill B.row (one n N (difference L a b)).rows = (N+1)*B.join := by
  rw [Nat.succ_mul,Nat.add_comm]
  apply loop_bill <;> intros <;> simp only [difference,Port.bill,B.same,Nat.add_zero]

def links : Nat → Nat
  | 0 => 0
  | d+1 => links d + B.cost (X d)

theorem layers_bill (a : Nat → Nat) (d n N : Nat) :
    Port.bill B.row (layers M X N d n a).rows =
    (N+1)*B.cost M + 2*(N*links B X d) + 2*(d*((N+1)*B.join)) := by
  induction d generalizing n a with
  | zero => simp [layers,point_bill,links]
  | succ d ih =>
    rw [layers,links]
    simp only [together,append_fee,pass_bill,ih,Nat.mul_add,Nat.succ_mul]
    omega

theorem bracket_bill (a : Nat → Nat) (d n N : Nat) :
    Port.bill B.row (bracket M J X N d n a).rows =
      2*((N+1)*(B.cost M + B.cost J)) + 4*(N*links B X d)
        + (4*d+1)*((N+1)*B.join) := by
  simp only [bracket,together,append_fee,layers_bill,point_bill,diff_bill,
    Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

#print axioms bracket_bill
end Graph.Signed.Sweep

namespace Graph.Signed.Sweep
open Lean.Grind Lean.Grind.Semiring Graph.Paths
variable {K : Type} [CommRing K] {L : Layout} {g k d N : Nat}
  {t : K} {x : Port.Store K} {f : Nat → Index Data → K}

def root (L : Layout) (x : Port.Store K) : State K := ⟨fun _ => L.size, x⟩

def pulse (j i : Nat) := if i = j then 0 else 1

theorem load (j : Nat) (h : L.Reads k x 0 f) :
    Result L g k 0 (root L x) t f ⟨[L.row 0 []],pulse j⟩ N (Slices.pulse j 1) := by
  have fits : L.Fits k ([] : Table K) := by intro i _ e he; contradiction
  refine ⟨⟨L.valid fits (Nat.le_refl _) rfl _,trivial⟩,?_⟩
  intro i _
  simp only [pulse,Slices.pulse,top,List.length_singleton]
  split
  · refine ⟨Nat.zero_le _,rfl,?_⟩
    intro z d b hd hb
    simp only [extend,root,Port.old _ _ _ _ _ (Nat.le_refl _),Op.one_apply]
    exact h z d b hd hb
  · refine ⟨Nat.le_refl _,rfl,?_⟩
    exact fun z d b hd hb => L.evaluate fits t h z d b hd hb

def column (M J : Cell L g k K) (X : Nat → Cell L g k K) (N d j : Nat) : Batch K :=
  together ⟨[L.row 0 []],pulse j⟩ (bracket M J X N d 1 (pulse j))

variable {M J : Cell L g k K} {X : Nat → Cell L g k K}
theorem column_ok (m : Cell.Sound t M) (u : Cell.Sound t J)
    (l : ∀ i, i < d → Cell.Sound t (X i)) (h : L.Reads k x 0 f) (j : Nat) :
    Result L g k 0 (root L x) t f (column M J X N d j) N
      (Slices.bracket M.action (fun i => (X i).action) d J.action (Slices.pulse j 1)) := by
  have a := load (N:=N) (g:=g) (t:=t) j h
  exact a.follow (bracket_ok m u l a.held)

theorem Result.read {r : Batch K} {us : Nat → A K Data}
    (y : Rows.Tape K) (h : Result L g (2*g) 0 (root L (Rows.initial L.size (2^(2*g)) y)) t f r N us)
    (a : Nat) (ha : a ≤ N) (call : Rows.Child K) (ready : Rows.Ready g t call)
    (H z d b : Nat) (hz : z < H) (hd : d < 2^(2*g)) (hb : b < L.size) :
    Rows.get (Rows.applyPlan call g H L.size (r.out a) (r.rows.map Rows.record) y)
      ((z*L.size+b)*2^(2*g)+d) 0 = (us a).app (f z) (bundle (L.read b) d) := by
  obtain ⟨i,v,q⟩ := h.held a ha
  have hr : Rows.Fits g L.size (r.out a) r.rows :=
    ⟨h.legal,by simpa [top] using i,v⟩
  exact (Rows.result_at call ready _ hr y hz hb hd).trans (q z d b hd hb)

#print axioms column_ok
#print axioms Result.read
end Graph.Signed.Sweep

namespace PaperCompact.OneTail
open Lean.Grind Lean.Grind.Semiring Graph.Slices
variable {R : Type} [Ring R] {L A M M' J J' X X' : R} {E E' u u' : Nat → R}

theorem Rel.zero : Rel L A 0 0 := by
  constructor <;> simp only [mul_zero,zero_mul]

theorem Rel.sub {Y Y' : R} (x : Rel L A X X') (y : Rel L A Y Y') :
    Rel L A (X-Y) (X'-Y') := by
  rw [Ring.sub_eq_add_neg,Ring.sub_eq_add_neg];exact x.add y.neg

theorem Rel.pullAll (h : Rel L A X X') (r : ∀ i, Rel L A (u i) (u' i)) (n : Nat) :
    Rel L A (pull X u n) (pull X' u' n) := by
  induction n with
  | zero => exact r 0
  | succ n ih => exact (r _).sub (h.mul ih)

theorem Rel.layers (d : Nat) (start : Rel L A M M')
    (step : ∀ i, i<d → Rel L A (E i) (E' i)) (r : ∀ i, Rel L A (u i) (u' i)) (n : Nat) :
    Rel L A (applyLayers M E d u n) (applyLayers M' E' d u' n) := by
  induction d generalizing u u' n with
  | zero => exact start.mul (r n)
  | succ d ih =>
    have a := step d (by omega)
    have t := ih (fun i hi => step i (by omega)) (a.pullAll r)
    cases n with
    | zero => exact (t 0).add (a.mul .zero)
    | succ i => exact (t (i+1)).add (a.mul (t i))

theorem Rel.arms (d : Nat) (start : Rel L A M M') (finish : Rel L A J J')
    (step : ∀ i, i<d → Rel L A (E i) (E' i)) (r : ∀ i, Rel L A (u i) (u' i)) (n : Nat) :
    Rel L A (bracket M E d J u n) (bracket M' E' d J' u' n) :=
  (finish.mul (start.layers d step r n)).sub (start.layers d step (fun i => finish.mul (r i)) n)

open Graph Native PaperSupport
variable {I K : Type} [Ring K] {us : List (Op K I)} {H : Op K I} {ell : Nat}
  {s : Supplier (action K I) us H ell} (w : Window s) (B k : Nat)

def clips (X : Op K I) := tailBank w B k * X * tailBank w B k

theorem sweepClipped {m j : Op K I} {e x : Nat → Op K I}
    (d : Nat) (start : Gap w.grade Op.app 0 m) (finish : Gap w.grade Op.app 0 j)
    (steps : ∀ i, i<d → Gap w.grade Op.app 0 (e i))
    (source : ∀ i, Gap w.grade Op.app 0 (x i)) (n : Nat) :
    Rel (w.L k) (w.A k) (bracket m e d j x n)
      (bracket (clips w B k m) (fun i => clips w B k (e i)) d (clips w B k j)
        (fun i => clips w B k (x i)) n) :=
  Rel.arms d (completed w B k _ start) (completed w B k _ finish)
    (fun i hi => completed w B k _ (steps i hi)) (fun i => completed w B k _ (source i)) n
#print axioms sweepClipped
end PaperCompact.OneTail

namespace Meter
open Graph.Signed.Stationary.Grid.Wire.Series
variable {r g w h p B T e : Nat}

theorem monotone (l : w ≤ g) : Rate.factor T e w ≤ Rate.factor T e g := by
  have m : w.log2 ≤ g.log2 := by
    by_cases z : w=0
    · subst w;exact Nat.zero_le _
    exact Nat.le_of_lt_succ ((Nat.log2_lt z).mpr (Nat.lt_of_le_of_lt l Nat.lt_log2_self))
  unfold Rate.factor Rate.level
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Rate.mono
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right m))))

def width (g r i : Nat) := g/(2*r*256^i)

theorem oneWidth (large : 32≤r) :
    8*16^h*Rate.rate T e (width g r h) ≤ Rate.rate T e g := by
  let d := 2*r*256^h
  let x := width g r h
  have u : (8*16^h)^2 ≤ d := by
    rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm h,Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have t : d*x ≤ g := Nat.mul_div_le g _
  have a : 8*16^h*x.sqrt ≤ g.sqrt := by
    apply Nat.le_of_not_lt
    intro bad
    have b := Nat.mul_le_mul u (Nat.sqrt_le x)
    rw [← Nat.pow_two,← Nat.mul_pow,Nat.pow_two] at b
    exact Nat.not_lt_of_le (Nat.le_trans b t) (Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt g)
      (Nat.mul_le_mul bad bad))
  rw [Rate.rate,← Nat.mul_assoc]
  exact Nat.mul_le_mul a (monotone (Nat.div_le_self ..))

def term (T e g r i : Nat) := 3^i*Rate.rate T e (width g r i)
def early (T e g r p : Nat) :=
  4 * span (term T e g r) 1 p + 6 * term T e g r p

theorem earlyBound (large : 32≤r) (pos : 0<p) :
    2 * early T e g r p ≤ Rate.rate T e g := by
  let P := Rate.rate T e g
  have u (i : Nat) : 8*16^i*term T e g r i ≤ P*3^i := by
    unfold term
    rw [Nat.mul_comm (3^i),← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (oneWidth large)
  have a := geometric (term T e g r) 3 16 8 P 1 p (by decide) (fun i _ _ => u i) (by decide)
  have b : 8*16*term T e g r p ≤ 3*P := by
    obtain ⟨t,h⟩ := Nat.exists_eq_add_of_le pos
    have k : 16*3^p ≤ 3*16^p := by
      rw [h,Nat.pow_add,Nat.pow_add,Nat.pow_one,Nat.pow_one,← Nat.mul_assoc,
        Nat.mul_comm 16, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    apply Nat.le_of_mul_le_mul_right _ (show 0<16^p from Nat.pow_pos (by decide))
    calc
      _ = 16*(8*16^p*term T e g r p) := by ac_rfl
      _ ≤ 16*(P*3^p) := Nat.mul_le_mul_left _ (u p)
      _ = P*(16*3^p) := by ac_rfl
      _ ≤ P*(3*16^p) := Nat.mul_le_mul_left _ k
      _ = _ := by ac_rfl
  rw [Nat.pow_one,Nat.pow_one,Nat.mul_right_comm 16 P] at a
  unfold early
  change _ ≤ P
  omega
#print axioms earlyBound
end Meter

namespace Meter
open Graph.Signed.Stationary.Grid.Wire.Series

variable {B K r g q i j T e p x : Nat}

def blocks (slots : Nat) := 192*2*8*256*slots
def allKey (fee : Nat → Nat → Nat) (n : Nat → Nat) (p : Nat) :=
  81*span (fun i => span (fun j => copies i*fee i j) 0 (n i+1)) 0 (p+1)

theorem norm (room : 10000 ≤ g) : 100^2*g ≤ (101*g.sqrt)^2 := by
  have a : 100 ≤ g.sqrt := by
    have y := Nat.lt_succ_sqrt g
    apply Nat.le_of_not_lt;intro h
    have b := Nat.mul_le_mul (show g.sqrt+1 ≤ 100 by omega) (show g.sqrt+1 ≤ 100 by omega)
    exact Nat.not_lt_of_le (Nat.le_trans b room) y
  have b := Nat.mul_le_mul_left (100^2) (Nat.le_of_lt (Nat.lt_succ_sqrt g))
  rw [← Nat.pow_two,← Nat.mul_pow] at b
  exact Nat.le_trans b (Nat.pow_le_pow_left (by omega) 2)

def allowance (B slots g r T e : Nat) :=
  101*B*blocks slots*8*g.sqrt*Rate.factor T e r

theorem keyCell {D slots : Nat} (room : 10000 ≤ g) (geom : q*K*r = g)
    (budget : (8^i * D)^2 ≤ (clock j*8)^2*K)
    (cell : x^2 * density j ≤ (B*blocks slots*D*Rate.rate T e r)^2*q) :
    cap (allowance B slots g r T e) i j (100*x) := by
  let a := B*blocks slots*Rate.factor T e r
  have b := Nat.sqrt_le r
  rw [← Nat.pow_two] at b
  unfold cap
  calc
    _ = (100*8^i)^2 * (x^2*density j) := by rw [←Nat.mul_assoc,Nat.mul_comm (8^i),Nat.mul_pow,Nat.mul_assoc]
    _ ≤ (100*8^i)^2 * ((B*blocks slots*D*Rate.rate T e r)^2*q) := Nat.mul_le_mul_left _ cell
    _ = (a^2*100^2*q) * ((8^i*D)^2*r.sqrt^2) := by
      simp only [a,Rate.rate,Nat.mul_pow];ac_rfl
    _ ≤ (a^2*100^2*q) * (((clock j*8)^2*K)*r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul budget b)
    _ = (a^2*(clock j*8)^2)*(100^2*g) := by rw [← geom];ac_rfl
    _ ≤ (a^2*(clock j*8)^2)*(101*g.sqrt)^2 := Nat.mul_le_mul_left _ (norm room)
    _ = _ := by simp only [a,allowance,Nat.mul_pow];ac_rfl

theorem outer_mul (fee : Nat → Nat) (d n : Nat) :
    span (fun i => 100 * fee i) d n = 100 * span fee d n := by
  induction n generalizing d with
  | zero => simp [span]
  | succ n ih => rw [span,span,ih,Nat.mul_add]

theorem scale (fee : Nat → Nat → Nat) (n : Nat → Nat) (p : Nat) :
    allKey (fun i j => 100 * fee i j) n p = 100*allKey fee n p := by
  unfold allKey
  simp only [Nat.mul_left_comm (copies _) 100,outer_mul]
  ac_rfl
#print axioms keyCell
end Meter

namespace Meter
open Graph.Signed.Stationary.Grid.Wire.Series EntryClock.Forest

theorem bounded (b top : Nat) (hp : 0<b) (ht : 4096*b≤top) (a : Nat) (ha : 4096*b≤a)
    (n j : Nat) (hj : j < (windows b top hp ht a ha n).length) :
    (windows b top hp ht a ha n)[j].D ≤ 2^j*a := by
  induction n generalizing j a with
  | zero =>
    simp only [windows,List.length_cons,List.length_nil] at hj
    have e : j=0 := by omega
    subst j
    simp [windows,Nat.min_le_right]
  | succ n ih =>
    by_cases u : top ≤ a
    · simp only [windows,ite_eq_left u,List.length_cons,List.length_nil] at hj
      have e : j=0 := by omega
      subst j
      simp [windows,u]
    cases j with
    | zero => simp [windows,u]
    | succ j =>
      have h : j < (windows b top hp ht (a*2) (by omega) n).length := by
        simpa only [windows,ite_eq_right u,List.length_cons,Nat.succ_lt_succ_iff] using hj
      simp only [windows,ite_eq_right u,List.getElem_cons_succ]
      exact Nat.le_trans (ih _ _ _ h) (Nat.le_of_eq (by rw [Nat.pow_succ];ac_rfl))

def size (m b : Nat) := (2^b*2^(32*m))^2

theorem capD (m b : Nat) (low : Nat → Bool) (l : 10≤m) (hp : 0<b)
    (j : Nat) (hj : j < (plans m b low l hp).length) :
    (8^lastLow low m*(plans m b low l hp)[j].D)^2 ≤ (clock j*8)^2*size m b := by
  have e : clock j = 2^j := by cases j <;> simp [clock,Nat.pow_succ']
  have h : 8^lastLow low m * firstD m b low = 8*(2^b*2^(32*m)) := by
    have a : 8^lastLow low m * 2^(32*m-3*lastLow low m)=2^(32*m) := by
      rw [show 8=2^3 by decide,←Nat.pow_mul,←Nat.pow_add,Nat.add_sub_of_le (by have := height m low;omega)]
    unfold firstD
    rw [←a];ac_rfl
  have u := bounded b _ hp (enough m b low l).1 _ (enough m b low l).2 (2*b+64*m+1) j hj
  rw [size,←Nat.mul_pow,e]
  apply Nat.pow_le_pow_left
  exact Nat.le_trans (Nat.mul_le_mul_left _ u) (Nat.le_of_eq (by
    rw [Nat.mul_left_comm,h,Nat.mul_assoc]))
#print axioms capD
end Meter

namespace Meter
open Graph.Signed.Stationary.Grid.Wire.Series EntryClock.Forest
variable {s b m T slots B q i j x : Nat}

abbrev g (s : Nat) := 2^s
abbrev r (b T : Nat) := 2^(b*T)
abbrev cost (T w : Nat) := Rate.rate T 56 w

def Cell (B b m T q slots i j x : Nat) :=
  x=0 ∨ ∃ (low : Nat → Bool) (l : 10≤m) (hp : 0<b)
    (hj : j < (plans m b low l hp).length),
    lastLow low m = i ∧
    x^2 * density j ≤ (B*blocks slots*(plans m b low l hp)[j].D*cost T (r b T))^2*q

theorem actualCell (room : 10000 ≤ g s) (geom : q*size m b*r b T=g s)
    (h : Cell B b m T q slots i j x) :
    cap (allowance B slots (g s) (r b T) T 56) i j (100*x) := by
  rcases h with h|⟨low,l,hp,hj,rfl,h⟩
  · simp [cap,h]
  exact keyCell room geom (capD m b low l hp j hj) h

theorem keyBound (room : 10000 ≤ g s) (geom : q*size m b*r b T=g s)
    (pt : 0<T) (eq : b=Rate.lg s) (wide : Rate.lg (4*T)+b/4<b)
    (limit : 4*117*101*blocks slots*8 ≤ 100*2^56)
    (fee : Nat → Nat → Nat) (n : Nat → Nat)
    (h : ∀ i, i≤m → ∀ j, j≤n i → Cell B b m T q slots i j (fee i j)) :
    4*allKey fee n m ≤ B*cost T (g s) := by
  have le : 100*allKey fee n m ≤ 117*allowance B slots (g s) (r b T) T 56 := by
    rw [← scale]
    exact tensor _ _ _ _ (fun i hi j hj => actualCell room geom (h i hi j hj))
  have u := Rate.discount pt eq wide 56
  apply Nat.le_of_mul_le_mul_left _ (show 0<100 by decide)
  calc
    _ = 4*(100*allKey fee n m) := by ac_rfl
    _ ≤ 4*(117*allowance B slots (g s) (r b T) T 56) := Nat.mul_le_mul_left _ le
    _ = (4*117*101*blocks slots*8)*(B*(g s).sqrt*Rate.factor T 56 (r b T)) := by unfold allowance;ac_rfl
    _ ≤ (100*2^56)*(B*(g s).sqrt*Rate.factor T 56 (r b T)) := Nat.mul_le_mul_right _ limit
    _ = 100*(B*(g s).sqrt*(2^56*Rate.factor T 56 (r b T))) := by ac_rfl
    _ ≤ 100*(B*(g s).sqrt*Rate.factor T 56 (g s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u)
    _ = _ := by unfold cost Rate.rate;ac_rfl

theorem original : 4*117*101*blocks 338*8 ≤ 100*2^56 := by decide
theorem shear : 4*117*101*blocks 304*8 ≤ 100*2^56 := by decide
#print axioms keyBound
end Meter

namespace Meter
open Graph.Signed.Stationary.Grid.Wire.Series
variable {C q n R B U x y z : Nat}

def window (q C : Nat) := (q/C).sqrt

theorem range (pos : 0<C) :
    C*(window q C)^2 ≤ q ∧ q < C*(window q C+1)^2 := by
  unfold window
  rw [Nat.mul_comm C,Nat.mul_comm C,← Nat.le_div_iff_mul_le pos,
    ← Nat.div_lt_iff_lt_mul pos,Nat.pow_two,Nat.pow_two]
  exact ⟨Nat.sqrt_le _,Nat.lt_succ_sqrt _⟩

theorem radius (pos : 0<C) (room : C^7≤n) (top : n≤q)
    (wide : 22≤window q C) : 0<cut C n ∧ cut C n≤23*window q C := by
  obtain ⟨_,u,l⟩ := exact_cut pos room
  have e := (range (q:=q) pos).2
  have r : (cut C n-1)^2 < (22*(window q C+1))^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=C)
    calc
      _ < 484*n := u
      _ ≤ 484*q := Nat.mul_le_mul_left _ top
      _ ≤ 484*(C*(window q C+1)^2) := Nat.mul_le_mul_left _ (Nat.le_of_lt e)
      _ = _ := by rw [Nat.mul_pow 22,Nat.mul_left_comm]
  have k : cut C n-1 < 22*(window q C+1) := by
    apply Nat.lt_of_not_ge
    intro bad
    exact Nat.not_le_of_lt r (Nat.pow_le_pow_left bad 2)
  omega

def tailOK (B U x : Nat) := 5*x ≤ U*(5+B)
theorem tails (f : Nat → Nat) (m : Nat) (pos : 0<B)
    (charge : ∀ i, B≤i → f i*i^6 ≤ U*B^6) : tailOK B U (span f B m) :=
  stream _ _ _ _ pos charge

inductive Paid (R : Nat) : Nat → Nat → Prop where
  | base {U x : Nat} : x≤2*R*U → Paid R U x
  | join {U V x y : Nat} : Paid R U x → Paid R V y → Paid R (U+V) (x+y)
  | step {B U V x y z p : Nat} :
    B≤23*R → 22≤R → tailOK B U x → tailOK B U y →
    Paid R V z → 48*V≤U →
    p ≤ (4*B+2*R)*U+x+y+z → Paid R U p

theorem Paid.bound (h : Paid R U x) : x≤192*R*U := by
  induction h with
  | base h => exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  | join _ _ a b => rw [Nat.mul_add];exact Nat.add_le_add a b
  | @step B U V x y z p rad wide tx ty _ frac bill ih =>
    have a := Nat.mul_le_mul_right U rad
    have b := Nat.mul_le_mul_right U wide
    have d := Nat.mul_le_mul_left R frac
    unfold tailOK at tx ty
    rw [Nat.mul_add U,Nat.mul_comm U 5,Nat.mul_comm U B] at tx ty
    rw [Nat.add_mul] at bill
    rw [Nat.mul_left_comm] at d
    simp only [Nat.mul_assoc] at a ih bill ⊢
    omega
#print axioms Paid.bound
end Meter

namespace Meter
open Graph.Signed.Stationary.Grid.Wire.Series
variable {C q n R B U V x y z L : Nat}

theorem room (pos : 0<C) (size : C*(4*L^2)^2 ≤ q) :
    4*L^2 ≤ window q C := by
  apply Nat.le_of_not_lt
  intro h
  have e := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 2)
  exact Nat.not_le_of_lt (range pos).2 (Nat.le_trans e size)

def corrections (L : Nat) := 2*(L-1)+8+2*(2*(L-1))*(L+1)

theorem enough (pos : 0<L) (fit : 4*L^2 ≤ R) : corrections L ≤ 2*R := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le pos
  simp only [corrections,Nat.add_sub_cancel_left,Nat.pow_two,Nat.add_mul,Nat.mul_add,
    Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at fit ⊢
  omega

theorem short (pos : 0<C) (size : C^2*L^4≤q) (small : n^4≤q) :
    n*L ≤ window q C := by
  have t : C*(n*L)^2≤q := by
    apply root
    rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_pow]
    exact Nat.le_trans (Nat.le_of_eq (by rw [Nat.mul_left_comm,←Nat.mul_assoc]))
      (Nat.le_trans (Nat.mul_le_mul small size) (Nat.le_of_eq (by rw [Nat.pow_two])))
  apply Nat.le_of_not_lt
  intro a
  have e := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_of_lt a) 2)
  exact Nat.not_le_of_lt (range pos).2 (Nat.le_trans e t)

theorem long (size : C^28≤q) (high : q≤n^4) : C^7≤n := by
  have a := Nat.le_trans size high
  rw [show 28=7*4 by decide,Nat.pow_mul] at a
  exact Nat.le_of_not_lt (fun h => Nat.not_lt_of_ge a (Nat.pow_lt_pow_left h (by decide)))

theorem charge (pos : 0<C) (ok : Paid (window q C) U x) :
    x^2*C ≤ (192*U)^2*q := by
  calc
    _ ≤ (192*window q C*U)^2*C := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ok.bound _)
    _ = (192*U)^2*(C*(window q C)^2) := by simp only [Nat.mul_pow];ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (range pos).1

theorem fromPaid {b m T slots i j : Nat} (low : Nat → Bool) (l : 10≤m) (hp : 0<b)
    (hj : j < (EntryClock.Forest.plans m b low l hp).length)
    (hi : EntryClock.Forest.lastLow low m = i)
    (paid : Paid (window q (density j))
      (B*(2*8*256*slots)*(EntryClock.Forest.plans m b low l hp)[j].D*cost T (r b T)) x) :
    Cell B b m T q slots i j x :=
  .inr ⟨low,l,hp,hj,hi,Nat.le_trans (charge (positive j) paid)
    (Nat.le_of_eq (by unfold blocks;simp only [Nat.mul_assoc];ac_rfl))⟩
#print axioms fromPaid
end Meter

namespace Meter
open Graph.Signed.Stationary.Grid.Wire.Series
variable {d C L h m b j : Nat}

def field (m b : Nat) := 14+6*(2*b+64*m)

theorem densityBound (limit : j≤2*b+64*m+1) : density j ≤ 2^field m b := by
  cases j with
  | zero => exact Nat.pow_pos (by decide)
  | succ j =>
    rw [density]
    have a := Nat.mul_le_mul_right ((2^j)^6) (show 96^2 ≤ 2^14 by decide)
    rw [← Nat.pow_mul,← Nat.pow_add] at a
    rw [← Nat.pow_mul 2 j 6]
    exact Nat.le_trans a (Nat.pow_le_pow_right (by decide) (by unfold field;omega))

theorem threshold (dc : C≤2^d) (dl : L≤2^d) (pos : 0<C)
    (big : 14≤d) (far : 28*d≤h) :
    C^28 ≤ 2^h ∧ C^2*L^4≤2^h ∧ 4*L^2 ≤ window (2^h) C ∧ 22≤window (2^h) C := by
  have a := Nat.pow_le_pow_left dc 28
  rw [←Nat.pow_mul] at a
  have b := Nat.mul_le_mul (Nat.pow_le_pow_left dc 2) (Nat.pow_le_pow_left dl 4)
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add] at b
  have k (t : Nat) (le : t≤2^d) : 4*t^2 ≤ window (2^h) C := by
    apply room pos
    have y := Nat.mul_le_mul dc (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left le 2)) 2)
    rw [←Nat.pow_mul,show 4=2^2 by decide,←Nat.pow_add,←Nat.pow_mul,←Nat.pow_add] at y
    exact Nat.le_trans y (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨Nat.le_trans a (Nat.pow_le_pow_right (by decide) (by omega)),
    Nat.le_trans b (Nat.pow_le_pow_right (by decide) (by omega)),k L dl,
    Nat.le_trans (show 22 ≤ 4*4^2 by decide) (k 4 (Nat.pow_le_pow_right (n:=2) (i:=2) (by decide) (by omega)))⟩

theorem install {D : Nat} (limit : j≤2*b+64*m+1) (clock : D≤2*size m b)
    (fit : L≤4*(256*D)) (far : 28*field m b≤h) :
    (density j)^28 ≤ 2^h ∧ (density j)^2*L^4≤2^h ∧
    4*L^2 ≤ window (2^h) (density j) ∧ 22≤window (2^h) (density j) := by
  have u := Nat.le_trans fit (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 256 clock))
  rw [size,←Nat.pow_add,←Nat.pow_mul,show 4=2^2 by decide,show 256=2^8 by decide,
    show 2*2^((b+32*m)*2)=2^(1+(b+32*m)*2) by rw [Nat.pow_add,Nat.pow_one],
    ←Nat.pow_add,←Nat.pow_add] at u
  exact threshold (densityBound limit) (Nat.le_trans u
    (Nat.pow_le_pow_right (by decide) (by unfold field;omega))) (positive j) (by unfold field;omega) far
#print axioms install
end Meter

namespace Meter
open Graph.Signed.Stationary.Grid.Wire.Series

def one (B D slots u : Nat) := B*(2*8*256*slots)*D*u

theorem spanCap {x : Nat → Nat} {n w t : Nat} (h : ∀ i, i<n → x i*w≤t) :
    span x 0 n * w ≤ n*t := by
  suffices ∀ k d, d+k≤n → span x d k*w≤k*t from this n 0 (by omega)
  intro k
  induction k with
  | zero => simp [span]
  | succ k ih =>
    intro d hd
    rw [span,Nat.add_mul,Nat.succ_mul,Nat.add_comm (x d*w)]
    exact Nat.add_le_add (ih _ (by omega)) (h _ (by omega))

theorem stage {B D slots u L N Q w t : Nat} {x : Nat → Nat}
    (passes : N≤8*L) (ticks : Q≤256*D)
    (localBill : ∀ i, i<Q → L*(x i*w) ≤ 2*B*slots*u*t) :
    N*span x 0 Q*w ≤ one B D slots u*t := by
  have a := spanCap (x:=x) (w:=L*w) (n:=Q)
    (t:=2*B*slots*u*t) (fun i hi => by rw [Nat.mul_left_comm];exact localBill i hi)
  calc
    _ ≤ 8*L*span x 0 Q*w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ passes)
    _ = 8*(span x 0 Q*(L*w)) := by ac_rfl
    _ ≤ 8*(Q*(2*B*slots*u*t)) := Nat.mul_le_mul_left _ a
    _ ≤ 8*(256*D*(2*B*slots*u*t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ticks)
    _ = _ := by unfold one;ac_rfl

theorem flanks {x B L w t V W u F A slots : Nat}
    (f : L*V*w≤2*B*t) (b : L*W*w≤2*B*t)
    (count : F+A≤slots) (fee : x≤(F*V+A*W)*u) :
    L*(x*w) ≤ 2*B*slots*u*t := by
  calc
    _ ≤ L*((F*V+A*W)*u*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ fee)
    _ = (F*(L*V*w)+A*(L*W*w))*u := by simp only [Nat.add_mul,Nat.mul_add];congr 1 <;> ac_rfl
    _ ≤ (F*(2*B*t)+A*(2*B*t))*u := Nat.mul_le_mul_right _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ f) (Nat.mul_le_mul_left _ b))
    _ = 2*B*(F+A)*u*t := by rw [← Nat.add_mul];ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ count))

theorem complete {R U V x y z n q C L B bill : Nat}
    (pos : 0<C) (lp : 0<L) (big : C^28≤q) (fit : C*(4*L^2)^2≤q)
    (wide : 22≤window q C) (start : q≤n^4) (top : n≤q) (rad : B=cut C n)
    (r : R=window q C) (left : tailOK B U x) (right : tailOK B U y)
    (kids : Paid R V z) (small : 48*V≤U)
    (cost : bill ≤ (4*B+corrections L)*U+x+y+z) : Paid R U bill := by
  subst B R
  exact .step (radius pos (long big start) top wide).2 wide left right kids small
    (Nat.le_trans cost (by
      have a := Nat.mul_le_mul_right U (Nat.add_le_add_left (enough lp (room pos fit)) (4*cut C n))
      omega))
#print axioms complete
end Meter

namespace Meter
open Graph.Signed.Stationary.Grid.Wire.Series EntryClock.Forest
variable {s b m T slots B q A a x : Nat}

theorem scans (room : 10000 ≤ g s) (geom : q*size m b*r b T=g s)
    (choose : 2*A≤T) (h : x^2 ≤ (a*B*(2^b)^A)^2*q) :
    x ≤ 2*a*(B*cost T (g s)) := by
  have rk : 0 < size m b := Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have t : ((2^b)^A)^2 ≤ r b T := by
    rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm A]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ choose)
  have a₁ : (100*x)^2 ≤ (a*B*(101*(g s).sqrt))^2 :=
    calc
      _ ≤ 100^2*((a*B*(2^b)^A)^2*q) := by rw [Nat.mul_pow];exact Nat.mul_le_mul_left _ h
      _ = (a*B)^2*(100^2*(q*((2^b)^A)^2)) := by simp only [Nat.mul_pow];ac_rfl
      _ ≤ (a*B)^2*(100^2*(q*size m b*r b T)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ rk) t))
      _ ≤ _ := by rw [geom,Nat.mul_pow (a*B)];exact Nat.mul_le_mul_left _ (norm room)
  have u := root a₁
  have v : a*B*(101*(g s).sqrt) = 101*(a*B*(g s).sqrt) := by ac_rfl
  rw [v] at u
  have w : x ≤ 2*(a*B*(g s).sqrt) := by omega
  have pos : 0 < Rate.factor T 56 (g s) := Nat.pow_pos (by decide)
  exact Nat.le_trans w (Nat.le_trans (Nat.le_mul_of_pos_right _ pos)
    (Nat.le_of_eq (by unfold cost Rate.rate;ac_rfl)))

structure Invoice {K : Type} (P : Rows.Recipe K) (s b m T slots q A a prep : Nat) where
  pt : 0<T
  eq : b=Rate.lg s
  wide : Rate.lg (4*T)+b/4<b
  room : 10000 ≤ g s
  geom : q*size m b*r b T=g s
  choose : 2*A≤T
  keys : 32 ≤ r b T
  tall : 0<m
  limit : 4*117*101*blocks slots*8 ≤ 100*2^56
  n : Nat → Nat
  fee : Nat → Nat → Nat
  cells : ∀ i, i≤m → ∀ j, j≤n i → Cell P.B b m T q slots i j (fee i j)
  charge : Port.bill (Port.price 1 (cost T)) P.rows ≤
    P.B*early T 56 (g s) (r b T) m + allKey fee n m
  work : (Port.bill (Port.scans 1) P.rows)^2 ≤ (a*P.B*(2^b)^A)^2*q
  length : P.rows.length ≤ prep
  setup : prep ≤ 2*a*2^(2*g s)

theorem joint {K : Type} {P : Rows.Recipe K} {prep : Nat}
    (u : Invoice P s b m T slots q A a prep) :
    Rows.Budget (g s) (2*a) prep (cost T) P := by
  have k := keyBound u.room u.geom u.pt u.eq u.wide u.limit u.fee u.n u.cells
  have e := Nat.mul_le_mul_left P.B (earlyBound (T:=T) (e:=56) (g:=g s) u.keys u.tall)
  rw [Nat.mul_left_comm] at e
  have cp := u.charge
  refine ⟨Nat.mul_pos (Rate.root_pos (by have := u.room;omega)) (Nat.pow_pos (by decide)),
    u.length,u.setup,scans u.room u.geom u.choose u.work,?_⟩
  change 2*(P.B*early T 56 (g s) (r b T) m) ≤ P.B*cost T (g s) at e
  omega
#print axioms joint
end Meter

namespace Meter
open Graph.Signed.Stationary.Grid.Wire.Series
variable {m b n a B q A C x : Nat}

theorem countPlan (scale : 64*m≤b) (count : n ≤ 1+81*3^m*(2*b+64*m+2)) :
    n ≤ 406*(2^b)^2 := by
  have v : 3^m ≤ 2^b := by
    have y := Nat.pow_le_pow_left (show 3≤2^2 by decide) m
    rw [←Nat.pow_mul] at y
    exact Nat.le_trans y (Nat.pow_le_pow_right (by decide) (by omega))
  have w : 2*b+64*m+2≤5*2^b := by have := Nat.lt_two_pow_self (n:=b);omega
  have e := Nat.mul_le_mul (Nat.mul_le_mul_left 81 v) w
  rw [show 81*2^b*(5*2^b)=405*(2^b)^2 by rw [Nat.pow_two,show 405=5*81 by decide];ac_rfl] at e
  have pos : 0 < (2^b)^2 := Nat.pow_pos (Nat.pow_pos (by decide))
  omega

theorem control (t : Paid (window q C) (a*B*(2^b)^A) x) :
    x ≤ 192*q.sqrt*(a*B*(2^b)^A) := by
  have e : window q C ≤ q.sqrt := by
    apply Nat.le_of_not_lt
    intro k
    have u := Nat.le_trans (Nat.sqrt_le (q/C)) (Nat.div_le_self _ _)
    exact Nat.not_le_of_lt (Nat.lt_succ_sqrt q) (Nat.le_trans (Nat.mul_le_mul k k) u)
  exact Nat.le_trans t.bound (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e))

theorem ordinary (scale : 64*m≤b) (count : n ≤ 1+81*3^m*(2*b+64*m+2))
    (rows : Nat → Nat)
    (block : ∀ i, i<n → ∃ C, 0<C ∧ Paid (window q C) (a*B*(2^b)^A) (rows i))
    (total : x≤span rows 0 n) :
    x^2 ≤ ((77952*a)*B*(2^b)^(A+2))^2*q := by
  have u := spanCap (x:=rows) (w:=1) (t:=192*q.sqrt*(a*B*(2^b)^A)) (n:=n) (by
    intro i hi
    obtain ⟨_,_,e⟩ := block i hi
    rw [Nat.mul_one]
    exact control e)
  rw [Nat.mul_one] at u
  have r := Nat.le_trans total (Nat.le_trans u (Nat.mul_le_mul_right _ (countPlan scale count)))
  rw [show 406*(2^b)^2*(192*q.sqrt*(a*B*(2^b)^A)) = (77952*a*B*(2^b)^(A+2))*q.sqrt by
    rw [Nat.pow_add,show 77952 = 406*192 by decide];ac_rfl] at r
  have l := Nat.pow_le_pow_left r 2
  rw [Nat.mul_pow _ q.sqrt,Nat.pow_two q.sqrt] at l
  exact Nat.le_trans l (Nat.mul_le_mul_left _ (Nat.sqrt_le q))
#print axioms ordinary
end Meter

namespace Meter
variable {s m b : Nat}

theorem stretch (l : 20≤b) : 10800*b ≤ 2^(b-1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 20+t.succ-1=20+t-1+1 by omega,Nat.pow_succ]
    omega

theorem capacity (l : 1≤m) : 64*m≤2^(8*m) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.add_succ,Nat.mul_succ 8,Nat.pow_add]
    omega

def height (s m b : Nat) := s-(2*b+64*m+b*10000)

theorem geometry (low : 10≤m) (scale : 2^(8*m)≤b) (eq : b=Rate.lg s) :
    64*m≤b ∧ 10000 ≤ g s ∧ 32 ≤ r b 10000 ∧
    Rate.lg (4*10000)+b/4<b ∧ 28*field m b ≤ height s m b ∧
    2^height s m b*size m b*r b 10000=g s := by
  have fit := Nat.le_trans (capacity (by omega : 1≤m)) scale
  have span := Nat.lt_of_le_of_lt (stretch (by omega : 20≤b)) (Rate.lower s b eq (by omega))
  refine ⟨fit,?_,?_,?_,?_,?_⟩
  · exact Nat.le_trans (show 10000 ≤ 2^14 by decide)
      (Nat.pow_le_pow_right (by decide) (show 14≤s by omega))
  · exact Nat.pow_le_pow_right (n:=2) (i:=5) (by decide) (by omega)
  · rw [show Rate.lg (4*10000)=16 by decide]
    omega
  · unfold field height;omega
  · unfold g r size
    rw [←Nat.pow_add,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
    apply congrArg (fun i => 2^i)
    unfold height;omega
#print axioms geometry
end Meter

namespace Meter
open Graph.Signed.Stationary.Grid.Wire.Series EntryClock.Forest
variable {K : Type} (P : Rows.Recipe K) (s m b a prep slots : Nat)

def homes := 2^height s m b
def lastIndex := 2*b+64*m+1

structure Large where
  low : 10≤m
  scale : 2^(8*m)≤b
  eq : b=Rate.lg s
  fits : slots≤338
  fee : Nat → Nat → Nat
  actual : ∀ i, i≤m → ∀ j, j≤lastIndex m b →
    fee i j = 0 ∨ ∃ (lower : Nat → Bool) (hp : 0<b)
      (hj : j < (plans m b lower low hp).length),
      lastLow lower m = i ∧
      Paid (window (homes s m b) (density j))
        (one P.B (plans m b lower low hp)[j].D slots (cost 10000 (r b 10000))) (fee i j)
  calls : Port.bill (Port.price 1 (cost 10000)) P.rows ≤
    P.B*early 10000 56 (g s) (r b 10000) m + allKey fee (fun _ => lastIndex m b) m
  scans : Nat → Nat
  n : Nat
  count : n ≤ 1+81*3^m*(2*b+64*m+2)
  block : ∀ i, i<n → ∃ C, 0<C ∧ Paid (window (homes s m b) C)
    (a*P.B*(2^b)^4660) (scans i)
  work : Port.bill (Port.scans 1) P.rows ≤ span scans 0 n
  length : P.rows.length ≤ prep
  setup : prep ≤ 2*(77952*a)*2^(2*g s)

theorem closed (h : Large P s m b a prep slots) :
    Rows.Budget (g s) (2*(77952*a)) prep (cost 10000) P := by
  obtain ⟨fit,room,keys,wide,_,geom⟩ := geometry h.low h.scale h.eq
  have limit : 4*117*101*blocks slots*8 ≤ 100*2^56 := by
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.fits))) original
  refine joint (q:=homes s m b) (A:=4660+2) ⟨by decide,h.eq,wide,room,geom,by decide,
    keys,by have := h.low;omega,limit,(fun _ => lastIndex m b),h.fee,?_,h.calls,
    ordinary fit h.count h.scans h.block h.work,h.length,h.setup⟩
  intro i hi j hj
  rcases h.actual i hi j hj with a|⟨u,hp,rj,y,w⟩
  · exact .inl a
  exact fromPaid u h.low hp rj y w
#print axioms closed
end Meter

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

theorem unchosen (t : Nat) (es : List v.Call) (r : Threshold.Mask) (no : Threshold.marks r=0)
    (legal : permit (v.spool q take dst t es) r) :
    select (v.spool q take dst t es) r = EntryClock.Shared.untouched q dst t es.length := by
  induction es generalizing t r with
  | nil => cases r <;>rfl
  | cons e es ih =>
    cases r with
    | nil => contradiction
    | cons b r =>
      cases b with
      | true => contradiction
      | false =>
        rw [spool,select,List.length_cons,EntryClock.Shared.untouched,List.range'_succ,List.map_cons]
        exact congrArg (List.cons _) (ih (t+1) r no legal)

theorem unflagged (z : Threshold.flags ms=0) :
    (v.packet q a dst src fit u cut hi size space p h ms m src).bits =
    (v.packet q a dst src fit u cut hi size space p h ms m dst).plain := by
  have hist := v.history q a (fun _ => true) dst hi size space p h
  have sel := v.unchosen q (fun _ => true) dst 0 _ _ (Line.noPick z) (hist.route m).1
  have all : (issued hist m).data =
      (List.range' 0 q.B).map (fun k => (ordinary q dst k).val) := by
    change physical _ _ _ (select (v.spool _ _ _ _ _) _) [] = _
    rw [physical,padded,List.map_nil,List.append_nil,sel,v.longLength q a _ h]
    simpa only [Nat.mul_zero,pitch] using quietWire q dst i 0 q.B 0
  funext j
  apply Fin.ext
  change ((issued hist m).chosen j).val = (ordinary q dst j.val).val
  simp only [Deck.chosen,all,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add]
#print axioms unflagged
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))
local notation "B" => v.packet q a dst src fit u cut hi size space p h ms m
local notation "F" => (B) src
local notation "D" => (B) dst
local notation "Y" => v.parts q dst src fit u i p ms
local notation "L" => v.traceLine dst src fit u (v.word p)
local notation "Z" => v.record q (fun _ => true) dst p

theorem controls (y : Nat → Fin 16) (t : Fin (Shared.ticks q)) :
    (Y)[t.val]? = some (((B) y).piece t) :=
  List.getElem?_eq_getElem (by rw [v.partLength q a dst src fit u p h ms];exact t.isLt)

def forwardHit (j k : Nat) :=
  if Threshold.flags ms = 0 then (F).lead d .forward v.half j
  else
    (D).lead d .decoder v.half k *
      (Graph.Signed.b .decoder ((F).finish d) *
        Contact.spectator (widen (q:=q) (Piece.run Piece.m 0 (Y)))) *
      (F).lead d .forward v.half j

theorem forwardEq (j k : Nat) :
    v.forwardHit q a dst src fit u cut hi size space p h ms m d j k =
      Graph.Signed.b .forward ((F).finish d) * Contact.spectator
        (product (rows (F).plain (D).plain) q.B * widen (Piece.run Piece.fused 0 (Y))) := by
  have len := v.partLength q a dst src fit u (i:=i) p h ms
  have f := v.controls q a dst src fit u cut hi size space p h ms m src
  have r := v.controls q a dst src fit u cut hi size space p h ms m dst
  rw [forwardHit]
  split
  · next z =>
    have c := Ghost.noReturn ((L) i) 0 (v.spool q (fun _ => true) dst 0 (v.word p))
      ms.flatten (Line.noPick z)
    have eq : Piece.run Piece.fused 0 (Y) = Piece.run Piece.f 0 (Y) := by
      rw [←Piece.combine,parts,c.1,c.2,one_mul,one_mul]
    rw [eq,(F).normalized d _ _ v.hh,(F).completed,(F).serial _ _ len f,
      ←v.unflagged q a dst src fit u cut hi size space p h ms m z]
    rfl
  · exact (F).paired d (D) rfl rfl _ len f r v.half v.hh j k
#print axioms forwardEq
end EntryClock.Instance

namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
variable (d : Capped q.D (4*q.b+1))

def shortRank (q : Plan) (f : Nat → Fin 16) : Ranks q :=
  fun j => ⟨(ordinary q f j.val).val,Nat.lt_of_lt_of_le (ordinary q f j.val).isLt (Nat.le_add_right ..)⟩

def result (q : Plan) (i : Nat) (x y : Ranks q) (l : All K w) :=
  let p : V (pool q) := (i,⟨0,Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))⟩)
  b .forward p * Contact.spectator (product (rows x y) q.B * widen l)

theorem sumResults {X : Type} (f : X → All K w) (xs : List X)
    (i : Nat) (x y : Ranks q) :
    Threshold.sum xs (fun u => result q i x y (f u)) = result q i x y (Threshold.sum xs f) := by
  have eq : Threshold.sum xs (fun u => widen (q:=q) (f u)) = widen (Threshold.sum xs f) := by
    induction xs with
    | nil => apply Op.point;intros;rfl
    | cons u us ih => rw [Threshold.sum,Threshold.sum,ih];rfl
  simp only [result,Threshold.left,Contact.spectatorSum,eq]

theorem billOn (i : Nat) (x y : Ranks q) (f r : All K w) :
    Contact.spectator (widen r) * result q i x y f = result q i x y (r*f) := by
  have e (k : Nat) : widen r * product (rows x y) k = product (rows x y) k * widen r := by
    induction k with
    | zero => rw [product,mul_one,one_mul]
    | succ k ih =>
      rw [product];split
      · exact Graph.Signed.prod (ignore ..).symm ih
      · exact ih
  have mult (u v : Endo K q w) : Contact.spectator u * Contact.spectator v = Contact.spectator (u*v) := rfl
  simp only [result]
  rw [←mul_assoc,Contact.rear,mul_assoc,mult,←mul_assoc,e,mul_assoc]
  rfl

theorem attached {X A : Type} [Ring A] (xs : List X) (f : X → A) :
    Threshold.sum xs.attach (fun x => f x.val) = Threshold.sum xs f := by
  rw [←Threshold.mapped xs.attach Subtype.val f,List.attach_map_subtype_val]
#print axioms sumResults
end EntryClock.Shared

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))
local notation "B" => v.packet q a dst src fit u cut hi size space p h ms m
local notation "F" => (B) src
local notation "D" => (B) dst
local notation "Y" => v.parts q dst src fit u i p ms
local notation "L" => v.traceLine dst src fit u (v.word p)
local notation "Z" => v.record q (fun _ => true) dst p

def normalizedAll (j k : Nat) :=
  Threshold.sum (admitted q (Z)).attach fun r =>
    Contact.spectator (widen (Threshold.lambda (All K w) (29*q.b) q.threshold r.val)) *
      v.forwardHit q a dst src fit u cut hi size space p h _ r.property d j k

theorem normalizedWord (j k : Nat) :
    v.normalizedAll q a dst src fit u cut hi size space p h d j k =
      Shared.result q i (shortRank q src) (shortRank q dst) (v.scores q dst src fit u H i p) := by
  unfold normalizedAll scores
  rw [← Shared.sumResults,← attached (admitted q (Z)) (fun ms =>
    Shared.result q i (shortRank q src) (shortRank q dst) (Ghost.readRank (L) q (2^H) i (Z) ms))]
  apply Ghost.sameSum
  rintro ⟨r,hr⟩ _
  have hist := v.history q a (fun _ => true) dst hi size space p h
  dsimp only
  rw [v.forwardEq q a dst src fit u cut hi size space p h r hr d j k,
    Ghost.readRank_eq _ hist hr,←v.stripReal q dst src fit u i p r]
  exact billOn i (shortRank q src) (shortRank q dst) _ _

theorem acceptedWord (j k : Nat) (x : All K w) :
    v.normalizedAll q a dst src fit u cut hi size space p h d j k * Contact.spectator (widen x) =
      Shared.result q i (shortRank q src) (shortRank q dst) (v.actionAt q dst src fit u i p x) := by
  rw [v.normalizedWord q a dst src fit u cut hi size space p h d j k,
    v.rankEq q a dst src fit u hi size space p h x]
  rfl
#print axioms acceptedWord
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

theorem current {t : Nat} {p : v.Journey} (h : p ∈ v.route q a t) (ht : t ≤ Shared.ticks q) :
    (t,tip p) ∈ (v.clock q a).names (v.z q) := by
  cases t with
  | zero =>
    obtain rfl := List.mem_singleton.mp h
    exact included (Nat.zero_le _) (by simp [Graph.Paths.layer,tip])
  | succ t =>
    obtain ⟨_,_,he⟩ := List.mem_flatMap.mp h
    obtain ⟨e,em,m⟩ := List.mem_flatMap.mp he
    split at m
    · obtain rfl := List.mem_singleton.mp m
      exact ((v.tags q a).numbered q v.L (v.ρ q) (v.z q) t ht e (v.rawMem q a em)).2
    · contradiction

def cellAt (k : Nat) (c : Fin (C q)) : Tag q := (c,(z.vertex k).2)
def locus (k : Nat) (c : Fin (C q)) : V (pool q) :=
  (z.home,Shared.index q d k (cellAt q z k c))

theorem matchAt (k : Nat) (c c' : Fin (C q)) :
    locus q d z k c = locus q d z k c' ↔ c=c' :=
  ⟨fun h => congrArg Prod.fst (Shared.recover (Prod.mk.inj h).2).2,fun h => h ▸ rfl⟩

def clockLink (t : Fin (Shared.ticks q)) (e : v.Incidence) :=
  Shared.phase s z.home (cellAt q z (Shared.tick q t) (v.shortId q a cut t e.src))
    (cellAt q z ((Shared.tick q t).val+1) (v.shortId q a cut (t.val+1) e.dst)) t (fx t e)

def patchLink (j : Fin q.B) (c : Fin (C q)) : Arc K q w (patch q j).val :=
  ⟨z.home,cellAt q z (patch q j) c,cellAt q z ((patch q j).val+1) c,z.transfer s j,
    by cases s <;>exact .rank _ _ _⟩
#print axioms current
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

abbrev Channel (q : Plan) := Option (Fin q.B ⊕ Fin (Shared.ticks q))
def feed (k : Nat) : Channel q → List (Arc K q w k)
  | none => []
  | some (.inl j) => if e : (patch q j).val=k then
      e ▸ ((List.finRange (C q)).map (patchLink q z s j)) else []
  | some (.inr t) => if e : (Shared.tick q t).val=k then
      e ▸ ((v.linksAt q a t).map (v.clockLink q a cut z s fx t)) else []

def feeds (k : Nat) := v.feed q a cut z s fx k (runAt q (some ∘ Sum.inl) (some ∘ Sum.inr) none k)

theorem patchList (j : Fin q.B) : v.feeds q a cut z s fx (patch q j) =
    (List.finRange (C q)).map (patchLink q z s j) := by rw [feeds,onPatch];simp [feed]

theorem tickList (t : Fin (Shared.ticks q)) : v.feeds q a cut z s fx (Shared.tick q t) =
    (v.linksAt q a t).map (v.clockLink q a cut z s fx t) := by rw [feeds,onTick];simp [feed]

theorem byMember {X Y : Type} {xs : List X} {f g : X → List Y}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.flatMap_cons,h _ (by simp),ih (by
      intro z hz;exact h _ (List.mem_cons_of_mem _ hz))]

theorem once {n : Nat} {Y : Type} (l : List (Fin n)) (x : Fin n) (f : Fin n → Y) (nd : l.Nodup) :
    (l.flatMap fun y => if y = x then [f y] else []) = if x ∈ l then [f x] else [] := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨e,nd⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,ih nd]
    by_cases hy : y=x
    · subst y;simp [e]
    · simp [hy,Ne.symm hy]
#print axioms tickList
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "N" => V (pool q)
local notation "W" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut
local notation "R" => v.route q a
local notation "G" => v.feeds q a cut z s fx

local notation "L" => locus q d z

def render : Nat → v.Journey → Path (N) (W)
  | 0,p => .start ((L) 0 ((S) 0 (tip p)),1)
  | k+1,p => runAt q
      (fun j => .step (render k p) (arc d _ (patchLink q z s j ((S) (visits q k) (tip p)))))
      (fun t => match p with
      | .start _ => render k p
      | .step y e => .step (render k y) (arc d _ (v.clockLink q a cut z s fx t e)))
      (render k p) k

local notation "T" => v.render q a cut d z s fx
theorem renderTip (k : Nat) (hk : k ≤ count q) (p : v.Journey) (hp : p ∈ (R) (visits q k)) :
    tip ((T) k p) = (L) k ((S) (visits q k) (tip p)) := by
  cases k with
  | zero => rfl
  | succ k =>
    rcases totalOrder q ⟨k,hk⟩ with ⟨j,e⟩|⟨t,e⟩
    · have x : (patch q j).val=k := congrArg Fin.val e
      subst k
      rw [render,onPatch,(patchTime q j).2.2]
      rfl
    · have x : (Shared.tick q t).val=k := congrArg Fin.val e
      subst k
      rw [(tickTime q t).2.1] at hp ⊢
      obtain ⟨y,_,m⟩ := List.mem_flatMap.mp hp
      obtain ⟨e,_,m⟩ := List.mem_flatMap.mp m
      split at m
      · obtain rfl := List.mem_singleton.mp m
        rw [render,onTick]
        cases s <;>rfl
      · contradiction
#print axioms renderTip
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "N" => V (pool q)
local notation "W" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut
local notation "R" => v.route q a
local notation "G" => v.feeds q a cut z s fx
local notation "T" => v.render q a cut d z s fx
local notation "L" => locus q d z

local notation "F" => fun k => List.map (arc d k) ((G) k)
local notation "U" => [((L) 0 ((S) 0 (v.z q)),(1 : W))]

theorem insert (j : Fin q.B) :
    let k := (patch q j).val
    joins Edge.src Path.step (((R) (visits q k)).map ((T) k)) ((F) k) =
      ((R) (visits q (k+1))).map ((T) (k+1)) := by
  dsimp only
  rw [← (patchTime q j).2.2,joins,List.flatMap_map,v.patchList]
  generalize h : (R) (visits q (patch q j)) = ps
  have each (p : v.Journey) (hp : p ∈ ps) :
      ((((List.finRange (C q)).map (patchLink q z s j)).map (arc d (patch q j))).flatMap fun e =>
      if e.src = tip ((T) (patch q j) p) then [Path.step ((T) (patch q j) p) e] else []) =
      [(T) ((patch q j).val+1) p] := by
    rw [←h] at hp
    simp only [List.flatMap_map,v.renderTip q a cut d z s fx _ (Nat.le_of_lt (patch q j).isLt) p hp]
    change ((List.finRange (C q)).flatMap fun c =>
      if (L) (patch q j) c = (L) (patch q j) ((S) (visits q (patch q j)) (tip p))
      then [Path.step _ (arc d _ (patchLink q z s j c))] else []) = _
    simp only [matchAt]
    rw [once _ _ _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _),render,onPatch]
  rw [byMember each]
  clear each h
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.flatMap_cons,List.map_cons,List.singleton_append]; rw [ih]
#print axioms insert
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "N" => V (pool q)
local notation "W" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut
local notation "R" => v.route q a
local notation "G" => v.feeds q a cut z s fx
local notation "T" => v.render q a cut d z s fx
local notation "L" => locus q d z

local notation "F" => fun k => List.map (arc d k) ((G) k)
local notation "U" => [((L) 0 ((S) 0 (v.z q)),(1 : W))]

theorem continued (t : Fin (Shared.ticks q)) :
    let k := (Shared.tick q t).val
    joins Edge.src Path.step (((R) (visits q k)).map ((T) k)) ((F) k) =
      ((R) (visits q (k+1))).map ((T) (k+1)) := by
  dsimp only
  rw [(tickTime q t).1,(tickTime q t).2.1,joins,List.flatMap_map,v.tickList]
  unfold route
  rw [paths,joins,List.map_flatMap]
  apply byMember
  intro p hp
  rw [List.flatMap_map,List.flatMap_map,List.map_flatMap]
  apply byMember
  intro e he
  have src : (arc d _ (v.clockLink q a cut z s fx t e)).src =
      (L) (Shared.tick q t) ((S) t e.src) := by cases s <;>rfl
  have cmp : (arc d _ (v.clockLink q a cut z s fx t e)).src =
      tip ((T) (Shared.tick q t) p) ↔ e.src=tip p := by
    have h := v.renderTip q a cut d z s fx _ (Nat.le_of_lt (Shared.tick q t).isLt) p
    rw [(tickTime q t).1] at h
    rw [src,h hp,matchAt]
    have e0 := ((v.tags q a).numbered q v.L (v.ρ q) (v.z q) t t.isLt e (v.rawMem q a he)).1
    have p0 := v.current q a hp (Nat.le_of_lt t.isLt)
    exact ⟨fun g => (Prod.mk.inj (v.shortUnique q a cut e0 p0 g)).2,fun g => g ▸ rfl⟩
  by_cases eq : e.src=tip p
  · rw [ite_eq_left (cmp.mpr eq),ite_eq_left eq,List.map_singleton]
    conv => rhs;rw [render,onTick]
  · rw [ite_eq_right (mt cmp.mp eq),ite_eq_right eq,List.map_nil]
#print axioms continued
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "N" => V (pool q)
local notation "W" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut
local notation "R" => v.route q a
local notation "G" => v.feeds q a cut z s fx
local notation "T" => v.render q a cut d z s fx
local notation "L" => locus q d z

local notation "F" => fun k => List.map (arc d k) ((G) k)
local notation "U" => [((L) 0 ((S) 0 (v.z q)),(1 : W))]

def startHere : PinAt q := (z.home,cellAt q z 0 ((S) 0 (v.z q)))
def finishHere (c : Fin (C q)) : PinAt q := (z.home,cellAt q z (count q) c)
def roster := (List.finRange (C q)).map (finishHere q z)
def endPair (p : v.Journey) :=
  ((T) (count q) p,((L) (count q) ((S) (Shared.ticks q) (tip p)),(1 : W)))

theorem mergePaths (k : Nat) (hk : k ≤ count q) :
    paths ([v.startHere q a cut z].map (pin d 0)) (F) k =
      ((R) (visits q k)).map ((T) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [paths,ih (by omega)]
    rcases totalOrder q ⟨k,hk⟩ with ⟨j,e⟩|⟨t,e⟩
    · have x : (patch q j).val=k := congrArg Fin.val e
      rw [←x];exact v.insert q a cut d z s fx j
    · have x : (Shared.tick q t).val=k := congrArg Fin.val e
      rw [←x];exact v.continued q a cut d z s fx t

theorem mergeAccepted :
    accepted d [v.startHere q a cut z] (roster q z) (G) =
      ((R) (Shared.ticks q)).map (v.endPair q a cut d z s fx) := by
  rw [accepted,complete,v.mergePaths q a cut d z s fx _ (Nat.le_refl _),(terminalTime q).2,
    joins,List.flatMap_map]
  have sing {X Y : Type} (f : X → Y) (l : List X) : l.map f = l.flatMap (fun x => [f x]) := by
    induction l <;>simp_all only [List.flatMap_nil,List.map_nil,List.flatMap_cons,List.map_cons,
      List.singleton_append]
  conv => rhs;rw [sing]
  apply byMember
  intro p hp
  have h := v.renderTip q a cut d z s fx (count q) (Nat.le_refl _) p
  rw [(terminalTime q).2] at h
  simp only [roster,List.flatMap_map,h hp]
  change ((List.finRange (C q)).flatMap fun c =>
      if (L) (count q) c = (L) (count q) ((S) (Shared.ticks q) (tip p))
      then [((T) (count q) p,((L) (count q) c,(1 : W)))] else []) = _
  simp only [matchAt]
  rw [once _ _ _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)]
  rfl
#print axioms mergeAccepted
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "N" => V (pool q)
local notation "W" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut
local notation "R" => v.route q a
local notation "G" => v.feeds q a cut z s fx
local notation "T" => v.render q a cut d z s fx
local notation "L" => locus q d z

local notation "F" => fun k => List.map (arc d k) ((G) k)
local notation "U" => [((L) 0 ((S) 0 (v.z q)),(1 : W))]

open Lean.Grind.Semiring
def scorePath : Nat → v.Journey → All K w
  | _,.start _ => 1
  | 0,.step _ _ => 1
  | t+1,.step p e => if h : t<Shared.ticks q then
      bankAt (⟨t,h⟩ : Fin (Shared.ticks q)) (Book.choose s (fx ⟨t,h⟩ e)) * scorePath t p
    else 1

theorem renderValue (k : Nat) (hk : k ≤ count q) (p : v.Journey) (hp : p ∈ (R) (visits q k)) :
    value ((T) k p) = Contact.spectator
      (product (z.transfer s) (seen q k) * widen (v.scorePath q s fx (visits q k) p)) := by
  induction k generalizing p with
  | zero =>
    obtain rfl := List.mem_singleton.mp hp
    rw [show seen q 0=0 from rfl,product,one_mul]
    rfl
  | succ k ih =>
    rcases totalOrder q ⟨k,hk⟩ with ⟨j,e⟩|⟨t,e⟩
    · have x : (patch q j).val=k := congrArg Fin.val e
      subst k
      have g := patchTime q j
      rw [←g.2.2] at hp
      rw [render,onPatch,value,ih (Nat.le_of_lt (patch q j).isLt) p hp,g.1,g.2.1,g.2.2,
        Shared.step,mul_assoc]
      rfl
    · have x : (Shared.tick q t).val=k := congrArg Fin.val e
      subst k
      have g := tickTime q t
      rw [g.1] at ih
      rw [g.2.1] at hp ⊢
      obtain ⟨y,hy,m⟩ := List.mem_flatMap.mp hp
      obtain ⟨e,_,m⟩ := List.mem_flatMap.mp m
      split at m
      · obtain rfl := List.mem_singleton.mp m
        rw [render,onTick]
        change value (Path.step _ _) = _
        rw [value,ih (Nat.le_of_lt (Shared.tick q t).isLt) y hy,g.2.2,scorePath,dite_eq_left t.isLt]
        let b := bankAt t (Book.choose s (fx t e))
        have c : (arc d _ (v.clockLink q a cut z s fx t e)).weight = Contact.spectator (widen b) := by cases s <;> rfl
        rw [c]
        change Contact.spectator (widen b * (product (z.transfer s) (seen q ((Shared.tick q t).val+1)) * widen (v.scorePath q s fx t y))) = _
        rw [←mul_assoc,z.untouched,mul_assoc]
        rfl
      · contradiction
#print axioms renderValue
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "N" => V (pool q)
local notation "W" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut
local notation "R" => v.route q a
local notation "G" => v.feeds q a cut z s fx
local notation "T" => v.render q a cut d z s fx
local notation "L" => locus q d z

local notation "F" => fun k => List.map (arc d k) ((G) k)
local notation "U" => [((L) 0 ((S) 0 (v.z q)),(1 : W))]

open Lean.Grind.Semiring
def merged (j : Nat) := normalize (Op.scalar v.half) (count q+1)
  (Shared.run d s [v.startHere q a cut z] (roster q z) (G) j (count q+j))

theorem toSum {X Y A : Type} [Ring A] (l : List X) (f : X → Y) (g : Y → A) :
    total g (l.map f) = Threshold.sum l (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,total,ih];rfl

theorem mergedLead (j : Nat) :
    v.merged q a cut d z s fx j =
    Threshold.sum ((R) (Shared.ticks q)) (fun p =>
      Graph.Signed.b s (z.finish d) * Contact.spectator (product (z.transfer s) q.B *
        widen (v.scorePath q s fx (Shared.ticks q) p))) := by
  rw [merged,(leading d s _ _ _ j v.half v.hh).2,v.mergeAccepted,toSum]
  apply Ghost.sameSum
  intro p hp
  have h := v.renderValue q a cut d z s fx (count q) (Nat.le_refl _) p
  rw [(terminalTime q).1,(terminalTime q).2] at h
  simp only [Paths.result,endPair,one_mul,h hp]
  cases s <;> rfl
#print axioms mergedLead
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "N" => V (pool q)
local notation "W" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut
local notation "R" => v.route q a
local notation "G" => v.feeds q a cut z s fx
local notation "T" => v.render q a cut d z s fx
local notation "L" => locus q d z

local notation "F" => fun k => List.map (arc d k) ((G) k)
local notation "U" => [((L) 0 ((S) 0 (v.z q)),(1 : W))]

open Lean.Grind.Semiring
variable (r : Book K q w) (m : All K w)

def readBack (k : Nat) :=
  r.lead d .decoder v.half k *
    (Graph.Signed.b .decoder (z.finish d) * Contact.spectator (widen (q:=q) m))

theorem mergedPair (home : z.home=r.home) (same : r.deck=z.deck)
    (ys : List (Piece K w)) (len : ys.length=Shared.ticks q)
    (ok : ∀ t : Fin (Shared.ticks q), ys[t.val]? = some (r.piece t)) (j k : Nat) :
    v.readBack q d z r m k * v.merged q a cut d z .forward fx j =
      Shared.result q z.home z.plain r.plain
        (Threshold.sum ((R) (Shared.ticks q)) fun p =>
          Piece.run Piece.r 0 ys * m * v.scorePath q .forward fx (Shared.ticks q) p) := by
  rw [v.mergedLead,←Threshold.left,←Shared.sumResults]
  apply Ghost.sameSum
  intro p _
  rw [readBack,r.normalized d _ _ v.hh,Book.aside _ _ home,r.completed,r.serial _ _ len ok]
  have eq : r.transfer .decoder = rows z.bits r.plain (K:=K) (w:=w) := by
    funext t;rw [Book.transfer,same];rfl
  rw [eq]
  change Graph.Signed.b .forward (z.finish d) * Contact.spectator
    (product (rows z.bits r.plain) q.B * widen (Piece.run Piece.r 0 ys) * widen m *
      (product (rows z.plain z.bits) q.B * widen (v.scorePath q .forward fx (Shared.ticks q) p))) = _
  rw [Shared.both]
  rfl
#print axioms mergedPair
end EntryClock.Instance

namespace EntryClock.Crop
open Graph.Paths Lean.Grind Lean.Grind.Semiring
variable {V A : Type} [DecidableEq V] [Ring A]

def follow {X : Type} (src : X → V) (f : X → A) (xs : List X) (v : V) :=
  total (fun x => if src x=v then f x else 0) xs

def route (f : V → A) (p : Path V A) := f (tip p) * value p

theorem endAt {X Y : Type} (src : X → V) (build : Path V A → X → Y)
    (f : X → A) (g : Y → A) (ok : ∀ p x, g (build p x) = f x * value p)
    (ps : List (Path V A)) (xs : List X) :
    total g (joins src build ps xs) = total (route (follow src f xs)) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [joins,List.flatMap_cons,total_append,total]
    unfold joins at ih
    rw [ih];apply congrArg (· + _)
    clear ih
    induction xs with
    | nil => simp [follow,route,total,zero_mul]
    | cons x xs ih =>
      rw [List.flatMap_cons,total_append,ih]
      simp only [follow,route,total,right_distrib]
      split <;>simp [total,ok,add_zero,zero_mul]

def sumAt (us : List (V × A)) (es : Nat → List (Edge V A)) (n : Nat) (f : V → A) :=
  total (route f) (paths us es n)
def one (es : List (Edge V A)) (f : V → A) := follow Edge.src (fun e => f e.dst * e.weight) es
theorem next (us : List (V × A)) (es : Nat → List (Edge V A)) (n : Nat) (f : V → A) :
    sumAt us es (n+1) f = sumAt us es n (one (es n) f) := by
  rw [sumAt,paths];apply endAt
  intros
  exact (mul_assoc ..).symm
def Through (p r : A) (xs ys : List (Edge V A)) : Prop :=
  ∀ f v, one ys f v * p = one xs (fun i => f i * r) v

theorem pass (us : List (V × A)) (es fs : Nat → List (Edge V A)) (S : Nat → A)
    (n : Nat) (start : ∀ x ∈ us, x.2 * S 0 = S 0 * x.2)
    (steps : ∀ k, k<n → Through (S k) (S (k+1)) (es k) (fs k)) (f : V → A) :
    sumAt us fs n f * S 0 = sumAt us es n (fun i => f i * S n) := by
  induction n generalizing f with
  | zero =>
    simp only [sumAt,paths]
    induction us with
    | nil => exact zero_mul _
    | cons u us ih =>
      rw [List.map_cons,total,total,right_distrib,ih (by
        intro z hz;exact start z (List.mem_cons_of_mem _ hz))]
      simp only [route,value,tip,mul_assoc,start u (List.mem_cons_self ..)]
  | succ n ih =>
    rw [next,next,ih (fun k hk => steps k (by omega))]
    exact congrArg (sumAt us es n) (funext (steps n (by omega) f))

theorem sweep (us vs : List (V × A)) (es fs : Nat → List (Edge V A)) (S : Nat → A)
    (n : Nat) (b : V → A) (start : ∀ x ∈ us, x.2 * S 0 = S 0 * x.2)
    (steps : ∀ k, k<n → Through (S k) (S (k+1)) (es k) (fs k))
    (fin : ∀ x ∈ vs, b x.1 * x.2 * S n = S n * (b x.1 * x.2)) :
    total (result b) (complete us fs n vs) * S 0 =
      S n * total (result b) (complete us es n vs) := by
  let f := fun x : V × A => b x.1 * x.2
  have endEq (ts : Nat → List (Edge V A)) :
      total (result b) (complete us ts n vs) = sumAt us ts n (follow Prod.fst f vs) := by
    rw [complete];apply endAt
    intros;exact (mul_assoc ..).symm
  rw [endEq,endEq,pass _ _ _ _ _ start steps,sumAt,sumAt]
  have comm (v : V) : follow Prod.fst f vs v * S n = S n * follow Prod.fst f vs v := by
    clear endEq
    induction vs with
    | nil => rw [follow,total,zero_mul,mul_zero]
    | cons x xs ih =>
      have h := fin x (List.mem_cons_self ..)
      have e := ih (by intro z hz;exact fin z (List.mem_cons_of_mem _ hz))
      unfold follow at e ⊢
      rw [total,left_distrib,right_distrib,e]
      split
      · rw [show f x * S n=S n*f x from h]
      · rw [zero_mul,mul_zero]
  induction paths us es n with
  | nil => rw [total,total,mul_zero]
  | cons p ps ih => rw [total,total,left_distrib,ih,route,comm,mul_assoc];rfl

theorem select {X : Type} (l : List X) (e : X → Edge V A) (keep : X → Bool)
    (p r : A) (h : ∀ x ∈ l, (if keep x then (e x).weight * p else 0) = r * (e x).weight) :
    Through p r (l.map e) ((l.filter keep).map e) := by
  intro f v
  induction l with
  | nil => exact zero_mul _
  | cons x xs ih =>
    have i := ih (by intro y hy;exact h y (List.mem_cons_of_mem _ hy))
    have g := h x (List.mem_cons_self ..)
    simp only [one,follow,List.filter_cons,List.map_cons,total] at i ⊢
    split
    · next k =>
      rw [ite_eq_left k] at g
      rw [List.map_cons,total,right_distrib,i]
      split <;>simp only [mul_assoc,g,zero_mul]
    · next k =>
      rw [ite_eq_right k] at g
      rw [i]
      split <;>simp only [mul_assoc,←g,mul_zero,add_comm (0:A),add_zero]

theorem restrict {X : Type} (l : List X) (e : X → Edge V A) (keep : X → Bool)
    (p r : A) (h : ∀ x ∈ l, (e x).weight * p = if keep x then r * (e x).weight else 0) :
    Through p r ((l.filter keep).map e) (l.map e) := by
  intro f v
  induction l with
  | nil => exact zero_mul _
  | cons x xs ih =>
    have i := ih (by intro y hy;exact h y (List.mem_cons_of_mem _ hy))
    have g := h x (List.mem_cons_self ..)
    simp only [one,follow,List.filter_cons,List.map_cons,total] at i ⊢
    rw [right_distrib,i]
    by_cases k : keep x=true
    · rw [ite_eq_left k]
      rw [ite_eq_left k] at g
      rw [List.map_cons,total]
      split <;>simp only [mul_assoc,g,zero_mul]
    · rw [ite_eq_right k]
      rw [ite_eq_right k] at g
      split <;>simp only [mul_assoc,g,mul_zero,add_comm (0:A),add_zero,zero_mul]
#print axioms sweep
end EntryClock.Crop

namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
variable (d : Capped q.D (4*q.b+1))

open Graph.Paths
variable (x : Ranks q)

def shutter (p : Ranks q → Prop) [DecidablePred p] : Endo K q w where
  app f z := if p z.1 then f z else 0
  linear f g z := by split <;> simp [add_zero]

def frontPart (n : Nat) : Endo K q w := shutter (fun r => ∀ j : Fin q.B, j.val<n → r j=x j)
def tailPart (n : Nat) : Endo K q w := shutter (fun r => ∀ j : Fin q.B, n≤j.val → r j=x j)

theorem release : frontPart x 0 = (1 : Endo K q w) ∧ tailPart x q.B = (1 : Endo K q w) := by
  constructor <;>apply Op.point <;>intro f z
  · simp [frontPart,shutter,Op.one_apply]
  · simp only [tailPart,shutter,Op.one_apply]
    exact ite_eq_left (by intro j hj;have := j.isLt;omega)

theorem still (p : Ranks q → Prop) [DecidablePred p] (m : All K w) :
    shutter p * widen m = widen m * shutter (q:=q) p := by
  apply Op.point;intro f z
  simp only [Op.mul_apply,shutter,widen]
  split
  · rfl
  · exact (m.app_zero _).symm

theorem sourceRow (j : Fin q.B) (u v : Fin (R q)) :
    (unit j u v : Endo K q w) * tailPart x j.val =
      if u=x j then tailPart x (j.val+1) * unit j u v else 0 := by
  apply Op.point
  rintro f ⟨r,a⟩
  have h : (∀ i : Fin q.B, j.val≤i.val → update r j u i=x i) ↔
      u=x j ∧ ∀ i : Fin q.B, j.val+1≤i.val → r i=x i := by
    constructor
    · intro h
      refine ⟨by simpa [update] using h j (Nat.le_refl _),?_⟩
      intro i hi
      have ne : i≠j := by intro e;subst i;omega
      simpa [update,ne] using h i (by omega)
    · rintro ⟨e,g⟩ i hi
      by_cases s : i=j
      · subst i;simp [update,e]
      · have z : i.val≠j.val := fun eq => s (Fin.ext eq)
        simpa [update,s] using g i (by omega)
  split <;>simp only [Op.mul_apply,tailPart,shutter,unit,Op.zero_apply,h] <;>grind
theorem dstRow (j : Fin q.B) (u v : Fin (R q)) :
    (if v=x j then (unit j u v : Endo K q w) * frontPart x j.val else 0) =
      frontPart x (j.val+1) * unit j u v := by
  apply Op.point
  rintro f ⟨r,a⟩
  have h : (∀ i : Fin q.B, i.val<j.val+1 → r i=x i) ↔
      r j=x j ∧ ∀ i : Fin q.B, i.val<j.val → update r j u i=x i := by
    constructor
    · intro h
      refine ⟨h j (Nat.lt_succ_self _),?_⟩
      intro i hi
      have ne : i≠j := by intro e;subst i;omega
      simpa [update,ne] using h i (by omega)
    · rintro ⟨e,g⟩ i hi
      by_cases s : i=j
      · subst i;exact e
      · have z : i.val≠j.val := fun eq => s (Fin.ext eq)
        simpa [update,s] using g i (by omega)
  split <;>simp only [Op.mul_apply,frontPart,shutter,unit,Op.zero_apply,h] <;>grind

theorem firstCut {k : Nat} {o : Endo K q w} (ok : Legal q k o) :
    ∃ u : Bool, o * tailPart x (seen q k) =
      if u then tailPart x (seen q (k+1)) * o else 0 := by
  cases ok with
  | rank j u v =>
    refine ⟨decide (u=x j),?_⟩
    simp only [(patchTime q j).1,(patchTime q j).2.1,decide_eq_true_eq,sourceRow]
  | key t y _ =>
    refine ⟨true,?_⟩
    rw [(tickTime q t).2.2,ite_eq_left rfl]
    exact (still ..).symm

theorem lastCut {k : Nat} {o : Endo K q w} (ok : Legal q k o) :
    ∃ v : Bool, (if v then o * frontPart x (seen q k) else 0) =
      frontPart x (seen q (k+1)) * o := by
  cases ok with
  | rank j u v =>
    refine ⟨decide (v=x j),?_⟩
    simp only [(patchTime q j).1,(patchTime q j).2.1,decide_eq_true_eq,dstRow]
  | key t y _ =>
    refine ⟨true,?_⟩
    rw [(tickTime q t).2.2,ite_eq_left rfl]
    exact (still ..).symm
#print axioms lastCut
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
variable (d : Capped q.D (4*q.b+1))

open Graph.Paths
variable (x : Ranks q)

variable (s : Mode) (xs ys : List (PinAt q)) (es : (k : Nat) → List (Arc K q w k))
variable (keep : (k : Nat) → Arc K q w k → Bool)
variable (S : Nat → Endo K q w)
local notation "A" => Graph.Signed.A K (Bank q w)

def retained := total (Paths.result (b s)) (accepted d xs ys es)
theorem transport (fs : (k : Nat) → List (Arc K q w k))
    (ok : ∀ k, k<count q → Crop.Through (Contact.spectator (S k)) (Contact.spectator (S (k+1)))
      ((es k).map (arc d k)) ((fs k).map (arc d k))) :
    retained d s xs ys fs * Contact.spectator (S 0) =
      Contact.spectator (S (count q)) * retained d s xs ys es := by
  apply Crop.sweep _ _ _ _ (fun k => Contact.spectator (S k))
  · intro x hx
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    simp [pin,one_mul,mul_one]
  · exact ok
  · intro x hx
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    simp only [pin,mul_one]
    exact (Contact.rear ..).symm

def guarded (k : Nat) := (es k).filter (keep k)

theorem input (ok : ∀ k, ∀ e ∈ es k, e.op * tailPart x (seen q k) =
      if keep k e then tailPart x (seen q (k+1)) * e.op else 0) :
    retained d s xs ys es * Contact.spectator (tailPart x 0) =
      retained d s xs ys (guarded es keep) := by
  have h := transport d s xs ys (guarded es keep) (fun k => tailPart x (seen q k)) es
  rw [(terminalTime q).1,(release x).2] at h
  refine Eq.trans (h ?_) (one_mul _)
  intro k _
  apply Crop.restrict
  intro e he
  have g := ok k e he
  split <;>rename_i c
  · rw [ite_eq_left c] at g;exact congrArg Contact.spectator g
  · rw [ite_eq_right c] at g;exact congrArg Contact.spectator g

theorem output (ok : ∀ k, ∀ e ∈ es k, (if keep k e then e.op * frontPart x (seen q k) else 0) =
      frontPart x (seen q (k+1)) * e.op) :
    Contact.spectator (frontPart x q.B) * retained d s xs ys es =
      retained d s xs ys (guarded es keep) := by
  have h := transport d s xs ys es (fun k => frontPart x (seen q k)) (guarded es keep)
  rw [(terminalTime q).1,show seen q 0=0 from rfl,(release x).1] at h
  refine Eq.trans (h ?_).symm (mul_one _)
  intro k _
  apply Crop.select
  intro e he
  have g := ok k e he
  split <;>rename_i c
  · rw [ite_eq_left c] at g;exact congrArg Contact.spectator g
  · rw [ite_eq_right c] at g;exact congrArg Contact.spectator g

theorem fiber (y : Ranks q) (pick : (k : Nat) → Arc K q w k → Bool)
    (sourceOk : ∀ k, ∀ e ∈ es k, e.op * tailPart x (seen q k) =
      if keep k e then tailPart x (seen q (k+1)) * e.op else 0)
    (dstOk : ∀ k, ∀ e ∈ es k, (if pick k e then e.op * frontPart y (seen q k) else 0) =
      frontPart y (seen q (k+1)) * e.op) (j : Nat) (c : K) (half : c+c=1) :
    Contact.spectator (frontPart y q.B) *
      (normalize (Op.scalar c) (count q+1) (run d s xs ys es j (count q+j)) *
        Contact.spectator (tailPart x 0)) =
    normalize (Op.scalar c) (count q+1)
      (run d s xs ys (guarded (guarded es keep) pick) j (count q+j)) := by
  rw [(leading d s _ _ _ j c half).2,(leading d s _ _ _ j c half).2]
  change Contact.spectator _ * (retained d s xs ys es * _) = retained d s xs ys _
  rw [input d x s xs ys es keep sourceOk]
  apply output
  intro k e h
  exact dstOk k e (List.mem_filter.mp h).1
#print axioms fiber
end EntryClock.Shared
end


section
namespace EntryClock.Contact
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed KeySpace

structure Phase where
  slot : Twin.Slot
  marked : Bool
  key : marked = true → slot.i = 0

namespace Phase
variable {K X : Type} [CommRing K] {w : Nat}

def tag (p : Phase) := if p.marked then Slot.marked p.slot.j else Slot.ordinary p.slot.i p.slot.j

def sign (p : Phase) (u : Keys w) : K :=
  if p.marked then Chirp.C w (u 0).val else 1

def flat (F : Twin.Signal X K w) (h : Nat) (t : X × Place w) := F h t.1 t.2
def lift (u : Op K (X × Place w)) (F : Twin.Signal X K w) : Twin.Signal X K w :=
  fun h x z => u.app (flat F h) (x,z)

theorem lift_mul (u v : Op K (X × Place w)) (F : Twin.Signal X K w) :
    lift (u*v) F = lift u (lift v F) := rfl

variable (p : Phase) (c : K) (F : Twin.Signal X K w)

theorem arrival :
    Twin.Slot.act p.slot.i c (p.slot.into p.sign F) =
    lift (spreadAt (Slot.enter c w p.tag)) F := by
  funext h x z
  unfold Twin.Slot.act Twin.Slot.into
  cases e : p.marked with
  | false =>
    simp only [tag,e,Bool.false_eq_true,ite_false,Slot.enter,Slot.prep,lift,spreadAt,
      along,Op.mul_apply,flat,sign,Sk,row,one_mul,Nat.xor_zero,id_eq]
  | true =>
    simp only [tag,e,ite_true,Slot.enter,lift,spreadAt,along,Op.mul_apply,flat,
      sign,Sk,Ck,row,one_mul,Nat.xor_zero,id_eq,p.key e]

theorem departure :
    p.slot.out p.sign (Twin.Slot.act p.slot.i c F) =
    lift (spreadAt (Slot.leave c w p.tag)) F := by
  funext h x z
  cases e : p.marked <;>
    simp only [tag,e,Bool.false_eq_true,ite_false,ite_true,Slot.leave,Slot.finish,
      lift,spreadAt,along,Op.mul_apply,flat,Twin.Slot.out,Twin.Slot.act,sign,Sk,Ck,row,
      one_mul,Nat.xor_zero,id_eq]
  all_goals try rw [p.key e]
#print axioms arrival
#print axioms departure
end Phase
end EntryClock.Contact

namespace EntryClock.Contact.Phase
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed KeySpace
variable {X K : Type} [CommRing K] {w g k : Nat} {a : Codec X}

def read : Slot → Phase
  | .ordinary i j => if h : i<j ∧ j<17 then ⟨⟨i,j,h.1,h.2⟩,false,by simp⟩
      else ⟨⟨0,1,by decide,by decide⟩,false,by simp⟩
  | .marked j => if h : 0<j ∧ j<17 then ⟨⟨0,j,h.1,h.2⟩,true,fun _ => rfl⟩
      else ⟨⟨0,1,by decide,by decide⟩,true,fun _ => rfl⟩
  | _ => ⟨⟨0,1,by decide,by decide⟩,false,by simp⟩

theorem tag_read (s : Slot) (h : s ∈ Slot.prepared) : (read s).tag=s := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have b := List.mem_range.mp hi
    simp [read,tag,show i+1<17 by omega]
  · obtain ⟨i,hi,v⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp v
    have b := List.mem_range.mp hj
    simp [read,tag,show i<i+j+1 by omega,show i+j+1<17 by omega]

variable (p : Twin.Use g w (Twin.outer a w).size) (z : Twin.Source a w)
  (c : K) (F : Twin.Signal X K w) (es : List (Arc K X))
  (body : Slot → Port.Box K k (Twin.volume a w))
def job (s : Slot) : Twin.Job a K w k := ⟨(read s).slot,(read s).sign,body s⟩

def middle (g w : Nat) (es : List (Arc K X)) (s : Slot) :=
  total (Arc.raw g w) (es.filter fun e => decide (e.slot=s))

def good (g : Nat) (s : Slot) :=
  (job body s).Ready c F (fun _ => lift (middle g w es s))

theorem response (s : Slot) (h : s ∈ Slot.prepared) :
    (job body s).answer c F (fun _ => lift (middle g w es s)) =
      lift (assembled c g w es s) F := by
  unfold Twin.Job.answer Twin.Job.entered job
  dsimp only
  rw [arrival,departure,tag_read s h]
  rfl
#print axioms tag_read
#print axioms response
end EntryClock.Contact.Phase

namespace EntryClock.Contact.Phase
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed KeySpace
variable {X K : Type} [CommRing K]

def on (back : Bool) : Slot → Bool
  | .ordinary i _ => if back then decide (i=0) else decide (i≠0)
  | .marked _ => !back
  | _ => true

def use (back : Bool) := Slot.prepared.filter (on back)

theorem sizes : (use false).length=136 ∧ (use true).length=16 := by
  unfold use on Slot.prepared
  decide +kernel

theorem tick (x : KeySpace.Contact.Tick K) :
    on false (Job.first x).slot = true ∧ on true (Job.last x).slot = true := by
  by_cases f : x.marked = true
  · simp [Job.first,Job.last,f,on]
  by_cases e : x.i=x.j
  · simp [Job.first,Job.last,f,e,on]
  by_cases t : x.i<x.j <;> simp [Job.first,Job.last,f,e,t,on] <;> simp [KeySpace.Contact.Tick.i,KeySpace.Contact.Tick.j]

theorem trimmed (c : K) (g w : Nat) (es : List (Arc K X)) (back : Bool)
    (live : ∀ e ∈ es, on back e.slot = true) (ls : List Slot) :
    total (assembled c g w es) (ls.filter (on back)) = total (assembled c g w es) ls := by
  induction ls with
  | nil => rfl
  | cons s ls ih =>
    rw [List.filter_cons]
    split
    · rw [total,ih,total]
    next no =>
      have eq : es.filter (fun e => decide (e.slot=s)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        simp only [decide_eq_true_eq]
        intro h
        exact no (h ▸ live e he)
      have zz : assembled c g w es s = 0 := by
        simp only [assembled,Slot.batch,eq,total,mul_zero,zero_mul]
      rw [ih,total,zz];grind
#print axioms sizes
#print axioms tick
#print axioms trimmed
end EntryClock.Contact.Phase

namespace EntryClock.Contact.Phase
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed KeySpace
variable {X K : Type} [CommRing K] {w g k : Nat} {a : Codec X}
variable (p : Twin.Use g w (Twin.outer a w).size) (z : Twin.Source a w)
  (c : K) (F : Twin.Signal X K w) (es : List (Arc K X))
  (body : Slot → Port.Box K k (Twin.volume a w))
  (bare : Port.Box K k (Twin.volume a w))
  {x : Port.Bank K}

def terms (ls : List Slot) := (ls.map (job body)).map (Twin.Job.term p z)
def plain : Port.Box.Term K k (Twin.volume a w) g :=
  (⟨fun _ => 1,id,fun _ h => h⟩,bare.liftTo g)
variable (back : Bool)
def program := Port.Box.mix (plain (g:=g) bare :: terms p z body (use back))

theorem weights (input : Twin.Slot.Matches z k x F) (ls : List Slot)
    (ok : ∀ s ∈ ls, good c F es body g s)
    (sub : ∀ s ∈ ls, s ∈ Slot.prepared)
    (h d i : Nat) (hd : d<2^k) (hi : i<Twin.volume a w) :
    Port.Box.weighted c x h d i (terms p z body ls) =
    lift (total (assembled c g w es) ls) F h (z.chart.read i).1 ((z.chart.read i).2,d) := by
  induction ls with
  | nil => simp only [terms,List.map_nil,Port.Box.weighted,total,lift,Op.zero_apply]
  | cons s ls ih =>
    have m := sub _ List.mem_cons_self
    let t := job body s
    let R := fun _ : Twin.Job a K w k => lift (middle g w es s)
    have e := Twin.run_pair p t.slot.i t.slot.j c t.body (t.slot.start z t.weight)
      (t.slot.gather z t.weight input) (ok s List.mem_cons_self)
    have v := t.slot.scatter z t.weight
      (F:=Twin.Slot.act t.slot.i c (R t (t.entered c F))) e h d i hd hi
    have eq := response (g:=g) c F es body s m
    simp only [terms,List.map_cons,Port.Box.weighted,total,lift,Op.add_apply]
    apply congr (congrArg (fun x y => x+y) _)
    · exact ih (fun t ht => ok t (List.mem_cons_of_mem _ ht)) fun t ht => sub t (List.mem_cons_of_mem _ ht)
    · exact v.trans (congrFun (congrFun (congrFun eq h) _) _)


def singles (c : K) (g w : Nat) (es : List (Arc K X)) :=
  assembled c g w es .idle + assembled c g w es .middle

theorem realized (live : ∀ e ∈ es, on back e.slot = true) (input : Twin.Slot.Matches z k x F)
    (ok : ∀ s ∈ use back, good c F es body g s)
    (all : ∀ e ∈ es, e.slot ∈ Slot.catalogue)
    (extra : Twin.Slot.Matches z k (bare.eval c x) (lift (singles c g w es) F)) :
    Twin.Slot.Matches z k ((program p z body bare back).eval c x)
      (lift (total (Arc.done c g w) es) F) := by
  intro h d i hd hi
  rw [program,Port.Box.mix_eval _ _ _ _ _ _ hi,Port.Box.weighted,
    weights p z c F es body input (use back) ok (fun _ hs => (List.mem_filter.mp hs).1) h d i hd hi,
    use,trimmed _ _ _ _ _ live,
    ← incidence c g w es all,Slot.catalogue,total,total,← add_assoc]
  change (1:K) * bare.eval c x h d i + _ = _
  rw [one_mul,extra h d i hd hi]
  rfl

#print axioms weights
#print axioms realized
end EntryClock.Contact.Phase

namespace EntryClock.Contact.Phase
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed KeySpace
variable {X K : Type} [CommRing K] {w g k : Nat} {a : Codec X}
variable (p : Twin.Use g w (Twin.outer a w).size) (z : Twin.Source a w)
  (body : Slot → Port.Box K k (Twin.volume a w))
  (bare : Port.Box K k (Twin.volume a w))

variable (back : Bool)
def ordinary := bare.fee + ((use back).map fun s => (body s).fee).sum

theorem tariff (H : Nat) (rate : Nat → Nat) :
    (program p z body bare back).fee = ordinary body bare back + (5*(use back).length+2) * Twin.volume a w ∧
    (program p z body bare back).cost H rate = (2*(use back).length)*(H*Twin.volume a w*rate w) := by
  let ts := (use back).map (job body)
  have b := Twin.batch_bill p z ts H rate
  have hv : 0 < Twin.volume a w := Nat.mul_pos p.pos (Nat.pow_pos (by decide))

  have f : (plain (g:=g) bare).2.fee = bare.fee := rfl
  have r : (plain (g:=g) bare).2.cost H rate = 0 := bare.free _ _
  have h1 := b.1
  have h2 := b.2
  simp only [Twin.batch,Port.Box.mix_fee _ hv,Port.Box.mix_cost _ _ _ hv,ts,
    List.length_map] at h1 h2
  simp only [program,ordinary,Port.Box.mix_fee _ hv,Port.Box.mix_cost _ _ _ hv,
    Port.Box.expense,terms,List.map_cons,List.sum_cons,List.length_cons,
    List.length_map,f,r,Nat.zero_add]
  constructor
  · simp only [List.map_map] at h1 ⊢
    change _ = ((use back).map fun s => (body s).fee).sum + _ at h1
    rw [Nat.mul_comm (Twin.volume a w)] at h1 ⊢
    cases back <;> simp only [sizes.1,sizes.2] at h1 ⊢ <;> omega
  · exact h2
#print axioms tariff
end EntryClock.Contact.Phase

namespace KeySpace.Twin.Slot
open Graph.Signed Chirp
variable {X : Type} (s : Slot) (a : Codec X) (w : Nat)

theorem undo (b r : Nat) (hb : b < (outer a w).size) (hr : r<2^(4*w)) :
    s.encode a w (s.point a w b r) = b*2^(4*w)+r := by
  have cut : s.cut w (s.point a w b r) = (outer a w).read b := by
    unfold Slot.cut point base decode
    rw [s.pull,s.inOut]
    rfl
  rw [encode,cut,(outer a w).rank_read b hb]
  exact congrArg (_+·) (complete (s.base a w b) (Nat.ne_of_lt s.lt) hr)

theorem high_bound {r : Nat} (hi : r<volume a w) :
    r / 2^(4*w) < (outer a w).size := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2 hi

def work : Codec (X × Keys w) where
  size := volume a w
  pos := Nat.mul_pos (outer a w).pos (Nat.pow_pos (by decide))
  ok := (space a w).ok
  read r := s.point a w (r / 2^(4*w)) (r % 2^(4*w))
  rank t := ⟨s.encode a w t,s.inside ..⟩
  valid _ hi := s.ok _ _ _ _ (high_bound a w hi)
  read_rank t ht := s.decode_encode a w t ht
  rank_read r hi := (s.undo a w _ _ (high_bound a w hi)
    (Nat.mod_lt _ (Nat.pow_pos (by decide)))).trans (Nat.div_add_mod' ..)

def internal : Source a w := ⟨s.work a w,rfl,fun _ => .rfl⟩
#print axioms work
end KeySpace.Twin.Slot

namespace KeySpace.Twin.Slot
open Graph.Signed Lean.Grind
variable {X K : Type} (s : Slot) (a : Codec X) (w : Nat)
    {F : Signal X K w} {x : Port.Bank K} {k : Nat}

theorem correspondence :
    Matches (s.internal a w) k x F ↔
    Holds s.i s.j k (outer a w).size (s.base a w) x (data a F) := by
  constructor
  · intro h b d i j hd hi hj
    have u := h b d _ hd (Port.below hi hj)
    simp only [internal,work,Port.div_at _ hj,Port.mod_at _ hj] at u
    exact u
  · intro h b d i hd hi
    have u := h b d _ _ hd (high_bound a w hi) (Nat.mod_lt i (Nat.pow_pos (by decide)))
    rw [Nat.div_add_mod'] at u
    exact u
#print axioms correspondence
end KeySpace.Twin.Slot

namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
variable (d : Capped q.D (4*q.b+1))

open Graph.Paths Patch.Clock Patch.Clock.Record
variable (z : Book K q w)

abbrev Trailer (q : Plan) := Fin (q.B+1) × Fin (Y q) × Fin (R q)

def newTail (s : Trailer q) (u : Fin (Y q)) (r : Fin (R q)) : Trailer q :=
  (⟨min (s.1.val+(fragment q.b r.val).isSome.toNat) q.B,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩,u,r)

theorem Book.tallyAt (k : Nat) (hk : k≤count q) :
    (z.vertex k).2.1 = z.deck.tally (seen q k) := by
  cases k with
  | zero => rfl
  | succ k =>
    rcases totalOrder q ⟨k,hk⟩ with ⟨j,e⟩|⟨t,e⟩
    · have x : (patch q j).val=k := congrArg Fin.val e
      rw [←x,z.openBlock,(patchTime q j).2.1];rfl
    · have x : (Shared.tick q t).val=k := congrArg Fin.val e
      rw [←x,z.closeTick]
      have eq : seen q ((Shared.tick q t).val+1)=t.val/pitch q+1 := by
        have lt := Nat.mod_lt t.val (show 0<pitch q by unfold pitch;have := q.pos;omega)
        have b : (Shared.tick q t).val=t.val/pitch q*(pitch q+1)+(t.val % pitch q+1) := by
          have u := Nat.div_add_mod' t.val (pitch q)
          simp only [Shared.tick,Nat.mul_succ];omega
        rw [seen,b,Port.div_at _ (Nat.succ_lt_succ lt)]
      rw [eq];rfl

theorem Book.maintain (t : Fin (Shared.ticks q)) :
    (z.vertex ((Shared.tick q t).val+1)).2 = (z.vertex (Shared.tick q t)).2 := by
  rw [z.beforeTick,z.closeTick];rfl

theorem Book.fresh (j : Fin q.B) :
    newTail (z.vertex (patch q j)).2 (ordinary q z.source j.val) (z.deck.chosen j) =
      (z.vertex ((patch q j).val+1)).2 := by
  rw [z.openBlock]
  refine Prod.ext (Fin.ext ?_) rfl
  change min (_+_) _ = (z.deck.tally (j.val+1)).val
  rw [z.tallyAt _ (Nat.le_of_lt (patch q j).isLt),(patchTime q j).1,← z.deck.recount]
  exact Nat.min_eq_left (Nat.le_of_lt_succ (z.deck.tally _).isLt)
#print axioms Book.fresh
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed KeySpace.Contact
variable {K : Type} [CommRing K] {w : Nat} {q : Plan}
variable (d : Capped q.D (4*q.b+1))

open Graph.Paths Patch.Clock Patch.Clock.Record
variable (z : Book K q w)

def spread {X : Type} (n : Nat) (f : Fin n → List X) := (List.finRange n).flatMap f

theorem every {X : Type} {n : Nat} (f : Fin n → List X) (x : X) (h : x ∈ spread n f) :
    ∃ i, x ∈ f i :=
  let ⟨i,_,p⟩ := List.mem_flatMap.mp h
  ⟨i,p⟩

theorem exactOne {X : Type} {n : Nat} (x : Fin n) (f : Fin n → List X) :
    spread n (fun i => if i=x then f i else []) = f x := by
  have aux (l : List (Fin n)) (nd : l.Nodup) :
      (l.flatMap fun i => if i=x then f i else []) = if x ∈ l then f x else [] := by
    induction l with
    | nil => rfl
    | cons y l ih =>
      obtain ⟨e,nd⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons,ih nd]
      by_cases hy : y=x
      · subst y;simp [e]
      · simp [hy,Ne.symm hy]
  unfold spread;rw [aux _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)]

def branch {X : Type} (f : Trailer q → List X) :=
  spread (q.B+1) fun j => spread (Y q) fun u => spread (R q) fun r => f (j,u,r)

theorem exactTail {X : Type} (x : Trailer q) (f : Trailer q → List X) :
    branch (fun i => if i=x then f i else []) = f x := by
  rcases x with ⟨j,u,r⟩
  have move {n : Nat} (h : Prop) [Decidable h] (g : Fin n → List X) :
      spread n (fun i => if h then g i else []) = if h then spread n g else [] := by
    by_cases a : h
    · simp [a]
    · simp [spread,a]
  have ite_and (p r : Prop) [Decidable p] [Decidable r] (a : List X) :
      (if p ∧ r then a else []) = if p then (if r then a else []) else [] := by
    by_cases e : p <;>simp [e]
  simp only [branch,Prod.mk.injEq,ite_and]
  simp only [move,exactOne]
#print axioms exactTail
end EntryClock.Shared

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "N" => V (pool q)
local notation "W" => Graph.Signed.A K (Bank q w)
local notation "S" => v.shortId q a cut
local notation "G" => v.feeds q a cut z s fx
local notation "T" => v.render q a cut d z s fx
local notation "L" => locus q d z

local notation "F" => fun k => List.map (arc d k) ((G) k)
local notation "U" => [((L) 0 ((S) 0 (v.z q)),(1 : W))]

variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Piece K w)
open Crop

def embedRank (u : Fin (Y q)) : Fin (R q) :=
  ⟨u.val,Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right ..)⟩

def burst (j : Fin q.B) (r : Trailer q) (y : Fin (Y q)) (m : Fin (R q)) (c : Fin (C q)) :=
  external (K:=K) (w:=w) i (c,r) (c,newTail r y m) j (embedRank q y) m

def layerBurst (j : Fin q.B) (r : Trailer q) :=
  spread (Y q) fun y => spread (R q) fun m =>
    (List.finRange (C q)).map (burst q (K:=K) (w:=w) i j r y m)

def fire (t : Fin (Shared.ticks q)) (r : Trailer q) (e : v.Incidence) :=
  Shared.phase .forward i ((S) t e.src,r) ((S) (t.val+1) e.dst,r) t (live t r e)

def allAt (k : Nat) (r : Trailer q) : Channel q → List (Arc K q w k)
  | none => []
  | some (.inl j) => if e : (patch q j).val=k then
      e ▸ (layerBurst q i j r) else []
  | some (.inr t) => if e : (Shared.tick q t).val=k then
      e ▸ ((v.linksAt q a t).map (v.fire q a cut i live t r)) else []

def allChoices (k : Nat) := branch (fun r => v.allAt q a cut i live k r
  (runAt q (some ∘ Sum.inl) (some ∘ Sum.inr) none k))
def condition (x : Ranks q) (src : Bool) (k : Nat) (e : Arc K q w k) :=
  runAt q (fun j => if src then decide (embedRank q e.dst.2.2.1=x j)
      else decide (e.dst.2.2.2=x j)) (fun _ => true) false k

def localKey (t : Fin (Shared.ticks q)) := live t (z.vertex (Shared.tick q t)).2

#print axioms allChoices
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "S" => v.shortId q a cut


variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Piece K w)
open Crop
local notation "M" => v.allChoices q a cut i live
local notation "I" => condition q z.plain true
local notation "D" => condition q z.bits false
local notation "H" => guarded (guarded (M) (I)) (D)

theorem firstRule (k : Nat) (e : Arc K q w k) (he : e ∈ (M) k) :
    (e.op * tailPart z.plain (seen q k) =
      if (I) k e then tailPart z.plain (seen q (k+1)) * e.op else 0) ∧
    ((if (D) k e then e.op * frontPart z.bits (seen q k) else 0) =
      frontPart z.bits (seen q (k+1)) * e.op) := by
  obtain ⟨a0,_,h⟩ := List.mem_flatMap.mp he
  obtain ⟨b0,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨c0,_,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  cases ch : runAt q (some ∘ Sum.inl) (some ∘ Sum.inr) (none : Channel q) k with
  | none => rw [ch,allAt.eq_def] at h;contradiction
  | some val =>
    rw [ch] at h
    cases val with
    | inl j =>
      simp only [allAt.eq_def] at h
      split at h
      · next eq =>
        subst k
        obtain ⟨u,_,h⟩ := List.mem_flatMap.mp h
        obtain ⟨r,_,h⟩ := List.mem_flatMap.mp h
        obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
        simp only [condition,onPatch,(patchTime q j).1,(patchTime q j).2.1,
          burst,external,newTail,ite_true,Bool.false_eq_true,ite_false,
          sourceRow]
        have g := dstRow (K:=K) (w:=w) z.bits j (embedRank q u) r
        grind
      · contradiction
    | inr t =>
      simp only [allAt.eq_def] at h
      split at h
      · next eq =>
        subst k
        obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
        simp only [condition,onTick,(tickTime q t).2.2,ite_true]
        exact ⟨(still ..).symm,(still ..).symm⟩
      · contradiction
#print axioms firstRule
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "S" => v.shortId q a cut


variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Piece K w)
open Crop
local notation "M" => v.allChoices q a cut i live
local notation "I" => condition q z.plain true
local notation "D" => condition q z.bits false
local notation "H" => guarded (guarded (M) (I)) (D)

theorem screen (j : Fin q.B) (r : Trailer q) :
    (((layerBurst q (K:=K) (w:=w) i j r).filter ((I) (patch q j))).filter ((D) (patch q j))) =
    (List.finRange (C q)).map (burst q (K:=K) (w:=w) i j r (ordinary q z.source j.val) (z.bits j)) := by
  have filt {X Y : Type} (l : List X) (f : X → Y) (p : Y → Bool) (b : Prop)
      [Decidable b] (h : ∀ a, p (f a)=true ↔ b) :
      (l.map f).filter p = if b then l.map f else [] := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.filter_cons,ih]
      by_cases e : b
      · rw [ite_eq_left ((h a).mpr e),ite_eq_left e,ite_eq_left e]
      · rw [ite_eq_right (mt (h a).mp e),ite_eq_right e,ite_eq_right e]
  let f := burst q (K:=K) (w:=w) i j r
  let l := List.finRange (C q)
  have e (u : Fin (Y q)) (m : Fin (R q)) :
      ((l.map (f u m)).filter ((I) (patch q j))) =
        if u=ordinary q z.source j.val then l.map (f u m) else [] := by
    apply filt
    intro a
    rw [condition,onPatch]
    change decide (embedRank q u=z.plain j)=true ↔ _
    exact ⟨fun h => Fin.ext (congrArg (Fin.val (n:=R q)) (_root_.of_decide_eq_true (p:=embedRank q u=z.plain j) h)),fun h => by subst u;exact decide_eq_true rfl⟩
  have h (u : Fin (Y q)) (m : Fin (R q)) :
      ((l.map (f u m)).filter ((D) (patch q j))) =
        if m=z.bits j then l.map (f u m) else [] := by
    apply filt
    intro a
    rw [condition,onPatch]
    change decide (m=z.bits j)=true ↔ _
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  have dist {X : Type} {n : Nat} (p : X → Bool) (g : Fin n → List X) :
      (spread n g).filter p = spread n (fun x => (g x).filter p) := List.filter_flatMap
  have go (u : Fin (Y q)) :
      spread (R q) (fun m => if u=ordinary q z.source j.val then l.map (f u m) else []) =
        if u=ordinary q z.source j.val then spread (R q) (fun m => l.map (f u m)) else [] := by
    split <;>simp_all [spread]
  change (((spread (Y q) (fun u => spread (R q) (fun m => l.map (f u m)))).filter ((I) (patch q j))).filter ((D) (patch q j))) = _
  rw [dist]
  simp only [dist,e,go,exactOne,h]
  rfl
#print axioms screen
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "S" => v.shortId q a cut


variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Piece K w)
open Crop
local notation "M" => v.allChoices q a cut i live
local notation "I" => condition q z.plain true
local notation "D" => condition q z.bits false
local notation "H" => guarded (guarded (M) (I)) (D)

def byTail (k : Nat) (u : Trailer q) (e : Arc K q w k) := decide (e.src.2=u)

theorem prune {k : Nat} (u : Trailer q) (g : Trailer q → List (Arc K q w k))
    (h : ∀ r, ∀ e ∈ g r, e.src.2=r) :
    (branch g).filter (byTail q k u) = g u := by
  have each (r : Trailer q) : (g r).filter (byTail q k u) = if r=u then g r else [] := by
    generalize hx : g r=l
    have j := h r
    rw [hx] at j
    clear hx
    induction l with
    | nil => simp
    | cons e l ih =>
      rw [List.filter_cons,ih (by intro a ha;exact j a (List.mem_cons_of_mem _ ha))]
      have x := j e (List.mem_cons_self ..)
      by_cases d : r=u
      · simp [byTail,x,d]
      · simp [byTail,x,d]
  have split : (branch g).filter (byTail q k u) =
      branch (fun r => (g r).filter (byTail q k u)) := by
    simp only [branch,spread,List.filter_flatMap]
  rw [split]
  simp only [each,exactTail]

theorem selectedBurst (j : Fin q.B) (u : Trailer q) :
    (((M) (patch q j)).filter (byTail q _ u)) =
      layerBurst q i j u := by
  simp only [allChoices,onPatch,Function.comp_apply,allAt,dite_true]
  apply prune
  intro r e he
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp he
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem selectedTick (t : Fin (Shared.ticks q)) (u : Trailer q) :
    (((M) (Shared.tick q t)).filter (byTail q _ u)) =
      (v.linksAt q a t).map (v.fire q a cut i live t u) := by
  simp only [allChoices,onTick,Function.comp_apply,allAt,dite_true]
  apply prune
  intro r e he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  rfl
#print axioms selectedTick
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "S" => v.shortId q a cut


variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Piece K w)
open Crop
local notation "M" => v.allChoices q a cut z.home live
local notation "I" => condition q z.plain true
local notation "D" => condition q z.bits false
local notation "H" => guarded (guarded (M) (I)) (D)
local notation "G" => v.feeds q a cut z Mode.forward (v.localKey q z live)
local notation "A" => Graph.Signed.A K (Bank q w)

theorem shiftFilter {X : Type} (l : List X) (p r : X → Bool) :
    (l.filter p).filter r = (l.filter r).filter p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases a : p x <;>cases b : r x <;>simp [a,b,ih]

theorem conditioned (k : Nat) (hk : k<count q) :
    ((H) k).filter (byTail q k (z.vertex k).2) = (G) k := by
  rw [guarded,guarded,shiftFilter _ ((D) k),shiftFilter _ ((I) k)]
  rcases totalOrder q ⟨k,hk⟩ with ⟨j,e⟩|⟨t,e⟩
  · have x : (patch q j).val=k := congrArg Fin.val e
    subst k
    rw [v.selectedBurst,screen,v.patchList]
    apply congrArg (fun f => List.map f (List.finRange (C q)))
    funext c
    unfold burst external patchLink cellAt Book.bits
    rw [z.fresh]
    rfl
  · have x : (Shared.tick q t).val=k := congrArg Fin.val e
    subst k
    rw [v.selectedTick,v.tickList]
    have yes (l : List (Arc K q w (Shared.tick q t))) (x : Ranks q) (src : Bool) :
        l.filter (condition q x src (Shared.tick q t)) = l := by
      induction l with
      | nil => rfl
      | cons y ys ih => rw [List.filter_cons,ih];simp [condition,onTick]
    rw [yes,yes]
    apply congrArg (fun f => List.map f (v.linksAt q a t))
    funext e
    unfold clockLink cellAt
    rw [z.maintain]
    rfl
#print axioms conditioned
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "S" => v.shortId q a cut


variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Piece K w)
open Crop
local notation "M" => v.allChoices q a cut z.home live
local notation "I" => condition q z.plain true
local notation "D" => condition q z.bits false
local notation "H" => guarded (guarded (M) (I)) (D)
local notation "G" => v.feeds q a cut z Mode.forward (v.localKey q z live)
local notation "A" => Graph.Signed.A K (Bank q w)
local notation "U" => [v.startHere q a cut z]
local notation "T" => v.render q a cut d z Mode.forward (v.localKey q z live)
local notation "F" => fun k => List.map (arc d k) ((G) k)
local notation "E" => fun k => List.map (arc d k) ((H) k)

theorem withoutDead {X Y Z : Type} (p : X → Bool) (g : X → Y) (f : Y → List Z)
    (h : ∀ x, p x≠true → f (g x)=[]) (l : List X) :
    (l.map g).flatMap f = ((l.filter p).map g).flatMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.flatMap_cons,ih,List.filter_cons]
    split
    · rw [List.map_cons,List.flatMap_cons]
    · next a => rw [h x a,List.nil_append]

theorem fanPaths (k : Nat) (hk : k≤count q) :
    paths ((U).map (pin d 0)) (E) k =
      paths ((U).map (pin d 0)) (F) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have lt : k<count q := hk
    rw [paths,paths,ih (by omega),v.mergePaths _ _ _ _ _ _ _ _ (Nat.le_of_lt lt),
      joins,joins,List.flatMap_map,List.flatMap_map]
    apply byMember
    intro p hp
    rw [←v.conditioned q a cut z live k lt]
    apply withoutDead
    intro e ne
    rw [v.renderTip q a cut d z _ _ k (Nat.le_of_lt lt) p hp]
    apply ite_eq_right
    intro same
    have he := (Shared.recover (Prod.mk.inj same).2).2
    have eq := congrArg Prod.snd he
    exact ne (_root_.decide_eq_true eq)
#print axioms fanPaths
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "S" => v.shortId q a cut


variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Piece K w)
open Crop
local notation "M" => v.allChoices q a cut z.home live
local notation "I" => condition q z.plain true
local notation "D" => condition q z.bits false
local notation "H" => guarded (guarded (M) (I)) (D)
local notation "G" => v.feeds q a cut z Mode.forward (v.localKey q z live)
local notation "A" => Graph.Signed.A K (Bank q w)
local notation "U" => [v.startHere q a cut z]
local notation "T" => v.render q a cut d z Mode.forward (v.localKey q z live)
local notation "F" => fun k => List.map (arc d k) ((G) k)
local notation "E" => fun k => List.map (arc d k) ((H) k)

def allOut := branch (q:=q) fun u => (List.finRange (C q)).map (fun c => (i,c,u))
def rightTail (u : Trailer q) (x : PinAt q) := decide (x.2.2=u)

theorem selectedOut :
    (allOut q z.home).filter (rightTail q (z.vertex (count q)).2) = roster q z := by
  have g (u : Trailer q) :
      ((List.finRange (C q)).map (fun c => (z.home,c,u))).filter (rightTail q (z.vertex (count q)).2) =
        if u=(z.vertex (count q)).2 then (List.finRange (C q)).map (fun c => (z.home,c,u)) else [] := by
    generalize List.finRange (C q)=l
    induction l with
    | nil => simp
    | cons c cs ih =>
      rw [List.map_cons,List.filter_cons,ih]
      by_cases e : u=(z.vertex (count q)).2 <;>simp [rightTail,e]
  have e : (allOut q z.home).filter (rightTail q (z.vertex (count q)).2) = branch (q:=q)
      (fun u => ((List.finRange (C q)).map (fun c => (z.home,c,u))).filter
      (rightTail q (z.vertex (count q)).2)) := by
    simp only [allOut,branch,spread,List.filter_flatMap]
  rw [e]
  simp only [g,exactTail]
  rfl

theorem fanAccepted :
    accepted d (U) (allOut q z.home) (H) =
      accepted d (U) (roster q z) (G) := by
  rw [accepted,accepted,complete,complete,v.fanPaths q a cut d z live _ (Nat.le_refl _),
    v.mergePaths _ _ _ _ _ _ _ _ (Nat.le_refl _),joins,joins,List.flatMap_map,List.flatMap_map,
    ← selectedOut q z]
  apply byMember
  intro p hp
  apply withoutDead
  intro e ne
  rw [v.renderTip q a cut d z _ _ _ (Nat.le_refl _) p hp]
  apply ite_eq_right
  intro same
  have he := (Shared.recover (Prod.mk.inj same).2).2
  have eq := congrArg Prod.snd he
  exact ne (_root_.decide_eq_true eq)
#print axioms fanAccepted
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "S" => v.shortId q a cut


variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Piece K w)
open Crop
local notation "M" => v.allChoices q a cut z.home live
local notation "I" => condition q z.plain true
local notation "D" => condition q z.bits false
local notation "H" => guarded (guarded (M) (I)) (D)
local notation "G" => v.feeds q a cut z Mode.forward (v.localKey q z live)
local notation "A" => Graph.Signed.A K (Bank q w)
local notation "U" => [v.startHere q a cut z]
local notation "T" => v.render q a cut d z Mode.forward (v.localKey q z live)
local notation "F" => fun k => List.map (arc d k) ((G) k)
local notation "E" => fun k => List.map (arc d k) ((H) k)

def entrance : PinAt q := (i,Deck.init q ((S) 0 (v.z q)))
def forwardAll (j : Nat) := normalize (Op.scalar v.half) (count q+1) (Shared.run d .forward
  [v.entrance q a cut i] (allOut q i) (v.allChoices q a cut i live) j (count q+j))

theorem fanColumn (j : Nat) :
    Contact.spectator (frontPart z.bits q.B) *
      (v.forwardAll q a cut d z.home live j * Contact.spectator (tailPart z.plain 0)) =
    v.merged q a cut d z .forward (v.localKey q z live) j := by
  have g := Shared.fiber d z.plain Mode.forward (U) (allOut q z.home) (M) (I) z.bits (D)
    (fun k e h => (v.firstRule q a cut z z.home live k e h).1)
    (fun k e h => (v.firstRule q a cut z z.home live k e h).2) j v.half v.hh
  refine Eq.trans g ?_
  rw [merged,(leading d _ _ _ _ j _ v.hh).2,(leading d _ _ _ _ j _ v.hh).2,
    v.fanAccepted q a cut d z live]

theorem fanWithDecoder (r : Book K q w) (m : All K w) (home : z.home=r.home) (same : r.deck=z.deck)
    (ys : List (Piece K w)) (len : ys.length=Shared.ticks q)
    (ok : ∀ t : Fin (Shared.ticks q), ys[t.val]? = some (r.piece t)) (j k : Nat) :
    v.readBack q d z r m k *
      (Contact.spectator (frontPart z.bits q.B) *
        (v.forwardAll q a cut d z.home live j * Contact.spectator (tailPart z.plain 0))) =
    Shared.result q z.home z.plain r.plain
      (Threshold.sum (v.route q a (Shared.ticks q)) fun p =>
        Piece.run Piece.r 0 ys * m *
          v.scorePath q .forward (v.localKey q z live) (Shared.ticks q) p) := by
  rw [v.fanColumn]
  exact v.mergedPair q a cut d z _ r m home same ys len ok j k
#print axioms fanWithDecoder
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "S" => v.shortId q a cut


variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Piece K w)
open Crop
local notation "M" => v.allChoices q a cut i live
local notation "I" => condition q z.plain true
local notation "D" => condition q z.bits false
local notation "H" => guarded (guarded (M) (I)) (D)

def tails (q : Plan) := (q.B+1) * (Y q * R q)

theorem spreadLen {X : Type} {n : Nat} (f : Fin n → List X) (a : Nat) (h : ∀ i, (f i).length=a) :
    (spread n f).length = n*a := by
  have eq (l : List (Fin n)) : (l.flatMap f).length = l.length*a := by
    induction l with
    | nil => simp
    | cons x xs ih => simp [h,ih,Nat.succ_mul,Nat.add_comm]
  rw [spread,eq,List.length_finRange]

theorem branchLen {X : Type} (f : Trailer q → List X) (a : Nat) (h : ∀ u, (f u).length=a) :
    (branch f).length=tails q*a := by
  rw [branch,tails,Nat.mul_assoc,Nat.mul_assoc]
  apply spreadLen;intro j;apply spreadLen;intro y;apply spreadLen;intro r;exact h _

theorem countPatch (j : Fin q.B) :
    ((M) (patch q j)).length = tails q * (Y q * (R q * C q)) := by
  simp only [allChoices,onPatch,Function.comp_apply,allAt,dite_true]
  apply branchLen;intro r;apply spreadLen;intro y;apply spreadLen;intro m
  rw [List.length_map,List.length_finRange]

theorem countClock (t : Fin (Shared.ticks q)) :
    ((M) (Shared.tick q t)).length = tails q * (v.linksAt q a t).length := by
  simp only [allChoices,onTick,Function.comp_apply,allAt,dite_true]
  apply branchLen;intro r;rw [List.length_map]

theorem countEnd : (allOut q i).length = tails q * C q := by
  apply branchLen;intro r;rw [List.length_map,List.length_finRange]
#print axioms countClock
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "S" => v.shortId q a cut


variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Piece K w)
open Crop
local notation "M" => v.allChoices q a cut i live
local notation "I" => condition q z.plain true
local notation "D" => condition q z.bits false
local notation "H" => guarded (guarded (M) (I)) (D)

variable (low : 2^(8*v.m) ≤ v.b) (space : 2*v.b+64*v.m ≤ 4*q.b)

theorem recordCap : Capped (R q) (257*q.b) :=
  ((Capped.self (256*q.b)).add (Capped.self (244*q.b))).widen (by have := q.pos;omega)

include d in
theorem trailerCap : Capped (tails q) (517*q.b+11) := by
  have h : Capped (q.B+1) (4*q.b+11) := by
    have e : q.B ≤ 256*q.D+1 := by unfold Plan.B;have := Nat.div_le_self (256*q.D-1) (64*q.b);omega
    exact Nat.le_trans (Nat.succ_le_succ e) (((Capped.clock d).add Capped.one).add Capped.one
      |>.widen (by omega))
  exact (h.mul ((Capped.self (256*q.b)).mul (recordCap q))).widen (by omega)

include d in
theorem costPatch (j : Fin q.B) :
    Capped ((M) (patch q j)).length (1158*q.b+11) := by
  rw [v.countPatch]
  exact ((trailerCap q d).mul ((Capped.self (256*q.b)).mul
    ((recordCap q).mul (Capped.self (128*q.b))))).widen (by omega)

include d low space in
theorem costClock (t : Fin (Shared.ticks q)) :
    Capped ((M) (Shared.tick q t)).length (617*q.b+11) := by
  have e : (v.linksAt q a t).length≤((v.clock q a).edges (v.z q) t).length := by
    unfold linksAt rawLinks clock
    apply Nat.le_trans (List.length_filter_le ..)
    rw [← (v.tags q a).literal q v.L (v.ρ q) (v.z q) t t.isLt,List.length_map]
    exact Nat.le_refl _
  rw [v.countClock]
  apply Nat.le_trans (Nat.mul_le_mul_left _ e)
  exact ((trailerCap q d).mul (v.maxLinks q a low space d t (Nat.le_of_lt t.isLt))).widen (by omega)
#print axioms costClock
end EntryClock.Instance

namespace EntryClock.Crop
open Lean.Grind Lean.Grind.Semiring Threshold
variable {A : Type} [Ring A] {h m n : Nat}
def sigma (n : Nat) (f : Fin n → A) := sum (List.finRange n) f

theorem flip (f : Fin m → Fin n → A) :
    sigma m (fun i => sigma n (f i)) = sigma n (fun j => sigma m (fun i => f i j)) := by
  unfold sigma
  induction List.finRange m with
  | nil => exact (zeroes _).symm
  | cons x xs ih => simp only [sum,ih,add]

theorem move (f : Fin h → Fin m → Fin n → A) :
    sigma h (fun i => sigma m fun j => sigma n (f i j)) =
      sigma n (fun k => sigma h fun i => sigma m fun j => f i j k) := by
  have t (i : Fin h) := flip (f i)
  simp only [t]
  exact flip (fun i k => sigma m fun j => f i j k)

theorem factor (f g : Fin m → Fin n → Fin h → A) :
    (sigma m fun a => sigma n fun b => sigma m fun x => sigma n fun y =>
      sigma h fun c => f x y c * g a b c) =
    sigma h (fun c =>
      (sigma m fun x => sigma n fun y => f x y c) *
      (sigma m fun a => sigma n fun b => g a b c)) := by
  have inner (a : Fin m) (b : Fin n) :=
    move (fun (x : Fin m) (y : Fin n) (c : Fin h) => f x y c * g a b c)
  simp only [inner]
  rw [move]
  simp only [sigma,right,left]
#print axioms factor
end EntryClock.Crop

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "S" => v.shortId q a cut


variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Piece K w)
open Crop
local notation "M" => v.allChoices q a cut i live
local notation "I" => condition q z.plain true
local notation "D" => condition q z.bits false
local notation "H" => guarded (guarded (M) (I)) (D)

open Lean.Grind.Semiring
variable (j : Fin q.B) (h : Fin (q.B+1))
local notation "A" => Graph.Signed.A K (Bank q w)

def release (u : Fin (Y q)) (r : Fin (R q)) (c : Fin (C q)) : A :=
  g (i,Shared.index q d (patch q j) (c,h,u,r))
def install (y : Fin (Y q)) (m : Fin (R q)) (c : Fin (C q)) : A :=
  g (i,Shared.index q d ((patch q j).val+1) (c,newTail (h,y,m) y m)) *
   Contact.spectator (Shared.unit j (embedRank q y) m)

theorem separable (u : Fin (Y q)) (r : Fin (R q)) (y : Fin (Y q)) (m : Fin (R q)) (c : Fin (C q)) :
    linkOp g (arc d _ (burst q (w:=w) (K:=K) i j (h,u,r) y m c)) =
      install q d i j h y m c * release q d i j h u r c := by
  rw [install,release,mul_assoc,Contact.commutes,←mul_assoc]
  rfl

def twoScans :=
  sigma (q.B+1) fun l => sigma (C q) fun c =>
    (sigma (Y q) fun y => sigma (R q) fun m => install q (w:=w) (K:=K) d i j l y m c) *
    (sigma (Y q) fun u => sigma (R q) fun r => release q d i j l u r c)

theorem splitPatch :
    Xk g (fun k => ((M) k).map (arc d k)) (patch q j) = twoScans q (K:=K) (w:=w) d i j := by
  rw [Xk,toSum]
  simp only [allChoices,onPatch,Function.comp_apply,allAt,dite_true,branch,spread,layerBurst,
    Threshold.bind_sum,Threshold.mapped,separable]
  apply Ghost.sameSum
  intro l _
  exact factor (install q d i j l) (release q d i j l)
#print axioms splitPatch
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "S" => v.shortId q a cut


variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Piece K w)
open Crop
local notation "M" => v.allChoices q a cut i live
local notation "I" => condition q z.plain true
local notation "D" => condition q z.bits false
local notation "H" => guarded (guarded (M) (I)) (D)

open Lean.Grind.Semiring
local notation "A" => Graph.Signed.A K (Bank q w)
variable (j : Fin q.B)

def scan (f : Fin (Y q) → Fin (R q) → Fin (C q) → A) (c : Fin (C q)) :=
  spread (Y q) fun y => (List.finRange (R q)).map (fun m => f y m c)
def pairs :=
  spread (q.B+1) fun l => (List.finRange (C q)).map (fun c =>
    (scan q (K:=K) (w:=w) (install q d i j l) c,scan q (K:=K) (w:=w) (release q d i j l) c))

theorem emitPatch :
    Xk g (fun k => ((M) k).map (arc d k)) (patch q j) =
    Threshold.sum (pairs q (K:=K) (w:=w) d i j) (fun p =>
      Threshold.sum p.1 id * Threshold.sum p.2 id) := by
  rw [v.splitPatch]
  simp only [twoScans,sigma,pairs,scan,spread,Threshold.bind_sum,Threshold.mapped,id]

def visitsPair (p : List (A) × List (A)) := p.1.length+p.2.length
theorem scanBound :
    Capped (((pairs q (w:=w) (K:=K) d i j).map (visitsPair q)).sum) (645*q.b+12) := by
  have fixed (n : Nat) {X : Type} (l : List X) (f : X → Nat) (h : ∀ x ∈ l,f x=n) :
      (l.map f).sum=l.length*n := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,h x (List.mem_cons_self ..),
        ih (by intro y hy;exact h y (List.mem_cons_of_mem _ hy)),List.length_cons,Nat.succ_mul,Nat.add_comm]
  have k : (pairs q (w:=w) (K:=K) d i j).length=(q.B+1)*C q := by
    apply spreadLen;intro l;rw [List.length_map,List.length_finRange]
  have h : ∀ x ∈ pairs q (w:=w) (K:=K) d i j, visitsPair q x=Y q*R q+Y q*R q := by
    intro x hx
    obtain ⟨l,_,g⟩ := List.mem_flatMap.mp hx
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp g
    unfold visitsPair
    refine congr (congrArg Nat.add ?_) ?_ <;>apply spreadLen <;>intro y <;>rw [List.length_map,List.length_finRange]
  have hh : (q.B+1)*C q*(Y q*R q)=tails q*C q := by
    rw [tails,Nat.mul_assoc,Nat.mul_comm (C q),Nat.mul_assoc (q.B+1) (Y q*R q)]
  rw [fixed _ _ _ h,k,Nat.mul_add,hh]
  have t := (trailerCap q d).mul (Capped.self (128*q.b))
  exact (t.add t).widen (by omega)
#print axioms scanBound
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
variable {K : Type} [CommRing K] (q : Plan) {w : Nat}
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w)
variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → Piece K w)

def nul : Fin (C q) := ⟨0,Nat.pow_pos (by decide)⟩
def reversePatch (j : Fin q.B) (r : Trailer q) (y : Fin (Y q)) (m : Fin (R q)) :=
  external (K:=K) (w:=w) i (nul q,r) (nul q,newTail r y m) j m (embedRank q y)

def reverseBatch (j : Fin q.B) (r : Trailer q) :=
  spread (Y q) fun y => spread (R q) fun m => [reversePatch q (K:=K) (w:=w) i j r y m]

def rearKey (t : Fin (Shared.ticks q)) (r : Trailer q) :=
  Shared.phase .decoder i (nul q,r) (nul q,r) t (live t r)

def retAt (k : Nat) (r : Trailer q) : Channel q → List (Arc K q w k)
  | none => []
  | some (.inl j) => if e : (patch q j).val=k then
      e ▸ (reverseBatch q i j r) else []
  | some (.inr t) => if e : (Shared.tick q t).val=k then
      e ▸ [rearKey q i live t r] else []

def allBack (k : Nat) := branch (fun r => retAt q i live k r
  (runAt q (some ∘ Sum.inl) (some ∘ Sum.inr) none k))

local notation "M" => allBack q i live
local notation "I" => condition q z.bits false
local notation "D" => condition q z.plain true
local notation "H" => guarded (guarded (M) (I)) (D)

theorem rearRule (k : Nat) (e : Arc K q w k) (he : e ∈ (M) k) :
    (e.op * tailPart z.bits (seen q k) =
      if (I) k e then tailPart z.bits (seen q (k+1)) * e.op else 0) ∧
    ((if (D) k e then e.op * frontPart z.plain (seen q k) else 0) =
      frontPart z.plain (seen q (k+1)) * e.op) := by
  obtain ⟨a0,_,h⟩ := List.mem_flatMap.mp he
  obtain ⟨b0,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨c0,_,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  cases ch : runAt q (some ∘ Sum.inl) (some ∘ Sum.inr) (none : Channel q) k with
  | none => rw [ch,retAt.eq_def] at h;contradiction
  | some val =>
    rw [ch] at h
    cases val with
    | inl j =>
      simp only [retAt.eq_def] at h
      split at h
      · next eq =>
        subst k
        obtain ⟨u,_,h⟩ := List.mem_flatMap.mp h
        obtain ⟨r,_,h⟩ := List.mem_flatMap.mp h
        obtain rfl := List.mem_singleton.mp h
        simp only [condition,onPatch,(patchTime q j).1,(patchTime q j).2.1,
          reversePatch,external,newTail,ite_true,Bool.false_eq_true,ite_false,
          sourceRow]
        have g := dstRow (K:=K) (w:=w) z.plain j r (embedRank q u)
        grind
      · contradiction
    | inr t =>
      simp only [retAt.eq_def] at h
      split at h
      · next eq =>
        subst k
        obtain rfl := List.mem_singleton.mp h
        simp only [condition,onTick,(tickTime q t).2.2,ite_true]
        exact ⟨(still ..).symm,(still ..).symm⟩
      · contradiction
#print axioms rearRule
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
variable {K : Type} [CommRing K] (q : Plan) {w : Nat}
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w)
variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → Piece K w)
local notation "M" => allBack q i live
local notation "I" => condition q z.bits false
local notation "D" => condition q z.plain true
local notation "H" => guarded (guarded (M) (I)) (D)

theorem backScreen (j : Fin q.B) (r : Trailer q) :
    (((reverseBatch q (K:=K) (w:=w) i j r).filter ((I) (patch q j))).filter ((D) (patch q j))) =
    [reversePatch q (K:=K) (w:=w) i j r (ordinary q z.source j.val) (z.bits j)] := by
  let f := reversePatch q (K:=K) (w:=w) i j r
  have e (u : Fin (Y q)) (m : Fin (R q)) :
      ([f u m].filter ((I) (patch q j))) =
        if m=z.bits j then [f u m] else [] := by
    rw [List.filter_cons,condition,onPatch,List.filter_nil]
    change (if decide (m=z.bits j)=true then _ else _) = _
    grind
  have h (u : Fin (Y q)) (m : Fin (R q)) :
      ([f u m].filter ((D) (patch q j))) =
        if u=ordinary q z.source j.val then [f u m] else [] := by
    rw [List.filter_cons,condition,onPatch,List.filter_nil]
    change (if decide (embedRank q u=z.plain j)=true then _ else _) = _
    have eq : embedRank q u=z.plain j ↔ u=ordinary q z.source j.val :=
      ⟨fun a => Fin.ext (congrArg (Fin.val (n:=R q)) a),fun a => by subst u;rfl⟩
    grind
  have dist {X : Type} {n : Nat} (p : X → Bool) (g : Fin n → List X) :
      (spread n g).filter p = spread n (fun x => (g x).filter p) := List.filter_flatMap
  change (((spread (Y q) (fun u => spread (R q) (fun m => [f u m]))).filter ((I) (patch q j))).filter ((D) (patch q j))) = _
  simp only [dist,e,exactOne,h]
  rfl
#print axioms backScreen
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
variable {K : Type} [CommRing K] (q : Plan) {w : Nat}
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w)
variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → Piece K w)
local notation "M" => allBack q i live
local notation "I" => condition q z.bits false
local notation "D" => condition q z.plain true
local notation "H" => guarded (guarded (M) (I)) (D)

def rebook : Book K q w :=
  { z with cursor := fun _ => nul q, piece := fun t => live t (z.vertex (Shared.tick q t)).2 }

theorem fixNode (k : Nat) :
    (rebook q z live).vertex k = (nul q,(z.vertex k).2) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Book.vertex,Book.vertex]
    unfold runAt
    dsimp only
    split <;>split <;>rfl

theorem backStep (k : Nat) (hk : k<count q) :
    ((guarded (guarded (allBack q z.home live) (I)) (D)) k).filter (byTail q k (z.vertex k).2) =
      ((rebook q z live).strand .decoder).links k := by
  rw [guarded,guarded,shiftFilter _ ((D) k),shiftFilter _ ((I) k),Strand.links,dite_eq_left hk]
  rcases totalOrder q ⟨k,hk⟩ with ⟨j,e⟩|⟨t,e⟩
  · have x : (patch q j).val=k := congrArg Fin.val e
    subst k
    have g (s : Trailer q) :
        ((allBack q z.home live (patch q j)).filter (byTail q _ s)) =
        reverseBatch q z.home j s := by
      simp only [allBack,onPatch,Function.comp_apply,retAt,dite_true]
      apply prune
      intro r e he
      obtain ⟨_,_,h⟩ := List.mem_flatMap.mp he
      obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
      obtain rfl := List.mem_singleton.mp h
      rfl
    rw [g,backScreen]
    simp only [Book.strand,onPatch,fixNode,reversePatch,external,Book.bits,z.fresh]
    rfl
  · have x : (Shared.tick q t).val=k := congrArg Fin.val e
    subst k
    have g (s : Trailer q) :
        ((allBack q z.home live (Shared.tick q t)).filter (byTail q _ s)) =
        [rearKey q z.home live t s] := by
      simp only [allBack,onTick,Function.comp_apply,retAt,dite_true]
      apply prune
      intro r e he
      obtain rfl := List.mem_singleton.mp he
      rfl
    rw [g]
    simp only [List.filter_cons,List.filter_nil,condition,onTick,ite_true,Book.strand,fixNode,z.maintain]
    rfl
#print axioms backStep
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
variable {K : Type} [CommRing K] (q : Plan) {w : Nat}
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w)
variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → Piece K w)
local notation "M" => allBack q z.home live
local notation "I" => condition q z.bits false
local notation "D" => condition q z.plain true
local notation "H" => guarded (guarded (M) (I)) (D)
local notation "B" => rebook q z live
local notation "Z" => Book.strand (B) Mode.decoder
local notation "X" => [Strand.pointAt (Z) 0]
local notation "F" => fun k => List.map (arc d k) ((H) k)

theorem backPath (k : Nat) (hk : k ≤ count q) :
    paths ((X).map (pin d 0)) (F) k = [(Z).trace d k] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have lt : k<count q := hk
    rw [paths,ih (by omega),← (Z).only d _ hk,paths,(Z).only d _ (Nat.le_of_lt lt),
      joins,joins,List.flatMap_singleton,List.flatMap_singleton,←backStep q z live k lt]
    apply withoutDead
    intro e ne
    rw [Strand.tipAt]
    apply ite_eq_right
    intro same
    have he := (Shared.recover (Prod.mk.inj same).2).2
    change e.src=(B).vertex k at he
    rw [fixNode] at he
    have eq := congrArg Prod.snd he
    exact ne (_root_.decide_eq_true eq)
def rearOut := branch (q:=q) (fun r => [(i,nul q,r)])
theorem backPins :
    (rearOut q z.home).filter (rightTail q (z.vertex (count q)).2) = [(Z).pointAt (count q)] := by
  have move (p : PinAt q → Bool) :
      (rearOut q z.home).filter p = branch (q:=q) (fun r => [(z.home,nul q,r)].filter p) := by
    simp only [rearOut,branch,spread,List.filter_flatMap]
  rw [move]
  have g (u : Trailer q) :
      [(z.home,nul q,u)].filter (rightTail q (z.vertex (count q)).2) =
        if u=(z.vertex (count q)).2 then [(z.home,nul q,u)] else [] := by rw [List.filter_cons,List.filter_nil];simp [rightTail]
  simp only [g,exactTail,Strand.pointAt,Book.strand,fixNode]
  rfl
#print axioms backPath
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
variable {K : Type} [CommRing K] (q : Plan) {w : Nat}
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w)
variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → Piece K w)
local notation "M" => allBack q z.home live
local notation "I" => condition q z.bits false
local notation "D" => condition q z.plain true
local notation "H" => guarded (guarded (M) (I)) (D)
local notation "B" => rebook q z live
local notation "Z" => Book.strand (B) Mode.decoder
local notation "X" => [Strand.pointAt (Z) 0]
local notation "F" => fun k => List.map (arc d k) ((H) k)

theorem backAccepted :
    accepted d (X) (rearOut q z.home) (H) =
      accepted d (X) [(Z).pointAt (count q)] (Z).links := by
  rw [accepted,accepted,complete,complete,backPath q d z live _ (Nat.le_refl _),
    (Z).only d _ (Nat.le_refl _),joins,joins,List.flatMap_singleton,List.flatMap_singleton]
  conv => rhs;rw [←backPins q z live]
  apply withoutDead
  intro e ne
  rw [Strand.tipAt]
  apply ite_eq_right
  intro same
  have he := (Shared.recover (Prod.mk.inj same).2).2
  change e.2=(B).vertex (count q) at he
  rw [fixNode] at he
  have eq := congrArg Prod.snd he
  exact ne (_root_.decide_eq_true eq)

def decoderAll (c : K) (j : Nat) :=
  normalize (Op.scalar c) (count q+1) (Shared.run d .decoder
    [(i,Deck.init q (nul q))] (rearOut q i) (allBack q i live) j (count q+j))

theorem decoderColumn (c : K) (h : c+c=1) (j : Nat) :
    Contact.spectator (frontPart z.plain q.B) *
      (decoderAll q d z.home live c j * Contact.spectator (tailPart z.bits 0)) =
    (B).lead d .decoder c j := by
  have g := Shared.fiber d z.bits Mode.decoder (X) (rearOut q z.home) (M) (I) z.plain (D)
    (fun k e he => (rearRule q z z.home live k e he).1)
    (fun k e he => (rearRule q z z.home live k e he).2) j c h
  refine Eq.trans g ?_
  simp only [Book.lead,(leading d _ _ _ _ j _ h).2,backAccepted q d z live]
#print axioms decoderColumn
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
attribute [local instance] dec
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w : Nat}
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (z : Book K q w) (s : Mode) (fx : Fin (Shared.ticks q) → v.Incidence → Piece K w)

local notation "S" => v.shortId q a cut


variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → v.Incidence → Piece K w)
open Crop
local notation "M" => v.allChoices q a cut z.home live
local notation "I" => condition q z.plain true
local notation "D" => condition q z.bits false
local notation "H" => guarded (guarded (M) (I)) (D)
local notation "G" => v.feeds q a cut z Mode.forward (v.localKey q z live)
local notation "A" => Graph.Signed.A K (Bank q w)
local notation "U" => [v.startHere q a cut z]
local notation "T" => v.render q a cut d z Mode.forward (v.localKey q z live)
local notation "F" => fun k => List.map (arc d k) ((G) k)
local notation "E" => fun k => List.map (arc d k) ((H) k)

open Lean.Grind.Semiring
variable (dst : Nat → Fin 16) (rear : Fin (Shared.ticks q) → Trailer q → Piece K w)
variable (middle : All K w)

theorem globalPair (j k : Nat) :
    (Contact.spectator (frontPart (shortRank q dst) q.B) *
      (decoderAll q d z.home rear v.half k * Contact.spectator (tailPart z.bits 0))) *
      (Graph.Signed.b .decoder (z.finish d) * Contact.spectator (widen middle)) *
    (Contact.spectator (frontPart z.bits q.B) *
      (v.forwardAll q a cut d z.home live j * Contact.spectator (tailPart z.plain 0))) =
    Shared.result q z.home z.plain (shortRank q dst)
      (Threshold.sum (v.route q a (Shared.ticks q)) fun p =>
        product (fun t : Fin (Shared.ticks q) => bankAt t ((rebook q { z with source := dst } rear).piece t).r) (Shared.ticks q) *
          middle * v.scorePath q .forward (v.localKey q z live) (Shared.ticks q) p) := by
  have h := decoderColumn q d { z with source := dst } rear v.half v.hh k
  have eq : Contact.spectator (frontPart (shortRank q dst) q.B) *
      (decoderAll q d z.home rear v.half k * Contact.spectator (tailPart z.bits 0)) =
    (rebook q { z with source := dst } rear).lead d .decoder v.half k := h
  rw [eq,v.fanColumn,v.mergedLead,←Threshold.left,←Shared.sumResults]
  apply Ghost.sameSum
  intro p _
  rw [(rebook q { z with source := dst } rear).normalized d _ _ v.hh,Book.aside _ _ (show (z.finish d).1=((rebook q { z with source := dst } rear).finish d).1 from rfl),
    (rebook q { z with source := dst } rear).completed]
  let g := product (fun t : Fin (Shared.ticks q) => bankAt t ((rebook q { z with source := dst } rear).piece t).r) (Shared.ticks q)
  have lift (n : Nat) : product ((rebook q { z with source := dst } rear).port .decoder) n =
      widen (product (fun t : Fin (Shared.ticks q) => bankAt t ((rebook q { z with source := dst } rear).piece t).r) n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [product,product,ih]
      split <;>rfl
  rw [lift]
  change Graph.Signed.b .forward (z.finish d) * Contact.spectator
    (product (rows z.bits (shortRank q dst)) q.B * widen g * widen middle *
      (product (rows z.plain z.bits) q.B * widen
      (v.scorePath q .forward (v.localKey q z live) (Shared.ticks q) p))) = _
  rw [Shared.both]
  rfl
#print axioms globalPair
end EntryClock.Instance

set_option synthInstance.maxSize 512
namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Graph.Paths Graph.Signed Shared
variable {K : Type} [CommRing K] (q : Plan) {w : Nat}
variable (d : Capped q.D (4*q.b+1)) (z : Book K q w)
variable (i : Nat) (live : Fin (Shared.ticks q) → Trailer q → Piece K w)
local notation "M" => allBack q i live
local notation "I" => condition q z.bits false
local notation "D" => condition q z.plain true
local notation "H" => guarded (guarded (M) (I)) (D)

open Lean.Grind.Semiring Crop
local notation "A" => Graph.Signed.A K (Bank q w)
variable (j : Fin q.B) (h : Fin (q.B+1))

def undo (y : Fin (Y q)) (m : Fin (R q)) : A :=
  g (i,Shared.index q d ((patch q j).val+1) (nul q,newTail (h,y,m) y m)) *
   Contact.spectator (Shared.unit j m (embedRank q y))

theorem reverseSeparate (u : Fin (Y q)) (r : Fin (R q)) (y : Fin (Y q)) (m : Fin (R q)) :
    linkOp g (arc d _ (reversePatch q (w:=w) (K:=K) i j (h,u,r) y m)) =
      undo q d i j h y m * release q d i j h u r (nul q) := by
  rw [undo,release,mul_assoc,Contact.commutes,←mul_assoc]
  rfl

def rearScans :=
  sigma (q.B+1) fun l =>
    (sigma (Y q) fun y => sigma (R q) fun m => undo q (w:=w) (K:=K) d i j l y m) *
    (sigma (Y q) fun u => sigma (R q) fun r => release q d i j l u r (nul q))

theorem splitBack :
    Xk g (fun k => ((M) k).map (arc d k)) (patch q j) = rearScans q (K:=K) (w:=w) d i j := by
  rw [Xk,toSum]
  simp only [allBack,onPatch,Function.comp_apply,retAt,dite_true,branch,spread,reverseBatch,
    Threshold.bind_sum,Threshold.single,reverseSeparate,Threshold.right,Threshold.left,rearScans,sigma]

include d in
theorem costBack : Capped ((q.B+1)*(Y q*R q+Y q*R q)) (517*q.b+12) := by
  have e := trailerCap q d
  rw [Nat.mul_add]
  exact (e.add e).widen (by omega)
#print axioms splitBack
end EntryClock.Instance

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record
variable (q : Plan)

def readSrc (t : Nat) (r : Trailer q) : Fin 16 :=
  Fin.ofNat 16 ((Patch.unpack (List.replicate (64*q.b) 4) r.2.1.val)[t%pitch q]?.getD 0)

def readData (t : Nat) (r : Trailer q) : Visible :=
  ((expose q.b (kept q.b r.2.2.val))[t%pitch q]?).getD (none,none)

theorem rawInput (src : Nat → Fin 16) (t : Nat) (r : Trailer q)
    (h : r.2.1=ordinary q src (t/pitch q)) : readSrc q t r=src t := by
  have lt := Nat.mod_lt t (show 0<pitch q by unfold pitch;have := q.pos;omega)
  rw [readSrc,h,lookup,List.getElem?_map,List.getElem?_range lt]
  simp only [Option.map_some,Option.getD_some,show 64*q.b*(t/pitch q)+t%pitch q=t from Nat.div_add_mod ..]
  exact Fin.ext (Nat.mod_eq_of_lt (src t).isLt)

theorem splitVisible {b n : Nat} (xs : Record.Tape b)
    (len : xs.length=64*b*n) (j r : Nat) (hj : j<n) (hr : r<64*b) :
    (((blocks n xs).map retain)[j]?).bind (fun d => (expose b d)[r]?) =
      (xs.map view)[64*b*j+r]? := by
  induction n generalizing j xs with
  | zero => omega
  | succ n ih =>
    rw [Nat.mul_succ] at len
    rw [blocks,List.map_cons]
    cases j with
    | zero =>
      have h : (xs.take (64*b)).length=64*b := by rw [List.length_take];omega
      rw [List.getElem?_cons_zero,Option.bind_some,expose_retain h,List.getElem?_map,
        List.getElem?_take_of_lt hr,Nat.mul_zero,Nat.zero_add,List.getElem?_map]
    | succ j =>
      rw [List.getElem?_cons_succ,ih _ (by rw [List.length_drop];omega) j (by omega),
        List.getElem?_map,List.getElem?_drop,List.getElem?_map,Nat.mul_succ]
      rw [show 64*b+(64*b*j+r)=64*b*j+64*b+r by omega]
variable {q}
variable {H i : Nat} {ys : Record.Tape q.b} {ms : List Threshold.Mask}
theorem readChosen (h : History q H i ys) (m : ms ∈ admitted q ys) (t : Fin (Shared.ticks q))
    (r : Trailer q) (eq : r.2.2 = (issued h m).chosen ⟨t.val/pitch q,q.blockFits t.isLt⟩) :
    readData q t.val r = ((select ys ms.flatten).map view)[t.val]?.getD (none,none) := by
  obtain ⟨x,k,a⟩ := h.walk
  obtain ⟨mem,e⟩ := List.mem_filter.mp m
  obtain ⟨c,ok,_⟩ := selected_blocks h.full ((Threshold.tuples_exact ..).mp mem) (legalEnough e)
  have d := select_walk c a
  have l := (selection c).1.trans h.full
  have j := q.blockFits t.isLt
  have r0 := Nat.mod_lt t.val (show 0<pitch q by unfold pitch;have := q.pos;omega)
  have z := splitVisible _ l _ _ j r0
  have p := (replay i 0 (partition d l ok).1).1
  have eqs : (issued h m).data.map (kept q.b) = (blocks q.B (select ys ms.flatten)).map retain := by
    simpa only [issued,physical,padded,List.map_nil,List.append_nil] using p
  have lx : t.val/pitch q < (issued h m).data.length := by rw [(issued h m).size];exact j
  rw [←eqs,List.getElem?_map,List.getElem?_eq_getElem lx,Option.map_some,Option.bind_some,
    show 64*q.b*(t.val/pitch q)+t.val%pitch q=t.val from Nat.div_add_mod ..] at z
  rw [readData,eq,← z]
  rfl
#print axioms readChosen
end EntryClock.Shared

namespace EntryClock.Shared
open PhaseClock Patch.Clock Patch.Clock.Record KeySpace.Contact Graph Lean.Grind
variable {K : Type} [CommRing K] {w g b : Nat} {a : K} (L : Line K w g a)

def rearValue (ha : a+a=1) (fit : w≤g) (origin : Nat → Nat)
    (t : Nat) (dest : Fin 16) (x : Visible) : Piece K w :=
  let c : Tick K := ⟨t,origin (x.1.getD 0),0,dest,x.1.isSome,0,0⟩
  ⟨c.f g w a,c.m g w,c.r g w a,c.local_f fit ha,c.local_m ..,c.local_r fit ha⟩

def backRead (q : Plan) (ha : a+a=1) (fit : w≤g) (origin : Nat → Nat)
    (t : Fin (Shared.ticks q)) (r : Trailer q) : Piece K w :=
  rearValue ha fit origin t (readSrc q t r) (readData q t r)

def agrees (p r : Piece K w) := p.m=r.m ∧ p.r=r.r

theorem rearSim (t : Nat) (y : Record.Slot b) (pick : Bool) :
    agrees (rearValue L.half L.fit L.base t y.2
      (view ((if pick then y.1 else none),y.2))) (Ghost.merge L t y pick) := by
  rcases y with ⟨_|v,s⟩ <;> cases pick <;>exact ⟨rfl,rfl⟩
theorem indexed (s j : Nat) (ys : Record.Tape b) (m : Threshold.Mask) (hp : permit ys m)
    (hj : j<ys.length) (p : Piece K w) (h : (Ghost.circuit L s ys m)[j]?=some p) :
    agrees (rearValue L.half L.fit L.base (s+j) ys[j].2
      (((select ys m).map view)[j]?.getD (none,none))) p := by
  induction ys generalizing s j m with
  | nil => contradiction
  | cons y ys ih =>
    cases m with
    | nil => contradiction
    | cons a m =>
      cases j with
      | zero =>
        have e := Option.some.inj h
        subst p
        exact rearSim L s y a
      | succ j =>
        have t : permit ys m := by
          rcases y with ⟨_|v,x⟩ <;>cases a <;>first | exact hp | contradiction
        rw [show s+(j+1)=s+1+j by omega]
        exact ih (s+1) j m t (Nat.lt_of_succ_lt_succ hj) h
#print axioms indexed
end EntryClock.Shared

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock Patch.Clock.Record
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (dst : Nat → Fin 16)
theorem readLimit (es tail : List v.Call) (s t : Nat) (mask : Threshold.Mask)
    (h : ∀ e ∈ es, calls e → requestId e < 2^(2*v.b+64*v.m)) (lt : t<es.length) :
    ((((select (v.spool q (fun _ => true) dst s (es++tail)) mask).map view)[t]?).getD
       (none,none)).1.getD 0 < 2^(2*v.b+64*v.m) := by
  have z : 0<2^(2*v.b+64*v.m) := Nat.pow_pos (by decide)
  induction es generalizing s t mask with
  | nil => contradiction
  | cons x xs ih =>
    cases mask with
    | nil => cases t <;> exact z
    | cons a ms =>
      cases t with
      | succ t => exact ih (s+1) t ms (fun e u => h e (by simp [u])) (Nat.lt_of_succ_lt_succ lt)
      | zero =>
        cases a with
        | false => exact z
        | true =>
          cases u : calls x with
          | false => simp only [List.cons_append,spool,select,ite_true,u];exact z
          | true =>
            simp only [List.cons_append,spool,select,ite_true,u]
            exact Nat.lt_of_le_of_lt (Nat.mod_le (requestId x) (2^(4*q.b))) (h x (by simp) u)
#print axioms readLimit
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))
local notation "B" => v.packet q a dst src fit u cut hi size space p h ms m
local notation "F" => (B) src
local notation "D" => (B) dst
local notation "Y" => v.parts q dst src fit u i p ms
local notation "L" => v.traceLine dst src fit u (v.word p)
local notation "Z" => v.record q (fun _ => true) dst p

theorem realDest (t s : Nat) (es : List v.Call) (ht : t<(v.spool q take dst s es).length) :
    (v.spool q take dst s es)[t].2 = dst (s+t) := by
  induction es generalizing t s with
  | nil => contradiction
  | cons e es ih =>
    cases t with
    | zero => rfl
    | succ t =>
      rw [show s+(t+1)=s+1+t by omega]
      exact ih t (s+1) (Nat.lt_of_succ_lt_succ ht)

theorem ticksPart (line : Line K w g v.half) (t : Nat) (s : Nat) (es tail : List v.Call)
    (m : Threshold.Mask) (ht : t<es.length) :
    (Ghost.circuit line s (v.spool q take dst s (es++tail)) m)[t]? =
      (Ghost.circuit line s (v.spool q take dst s es) m)[t]? := by
  induction es generalizing t s m with
  | nil => contradiction
  | cons e es ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih t (s+1) m.tail (Nat.lt_of_succ_lt_succ ht)

def decoderJob (i : Nat) :=
  backRead q v.hh fit (fun leaf => origin v.m v.b w i (leaf % 2^(2*v.b+64*v.m)))

theorem actualRead (t : Fin (Shared.ticks q)) :
    agrees ((rebook q (D) (v.decoderJob q fit i)).piece t) ((D).piece t) := by
  have hist := v.history q a (fun _ => true) dst hi size space p h
  have eq := v.controls q a dst src fit u cut hi size space p h ms m dst t
  have g : t.val < (v.word p).length := by rw [(v.tracked q a _ _ h).1];exact t.isLt
  have eq2 : (Ghost.circuit ((L) i) 0 (Z) ms.flatten)[t.val]?=some ((D).piece t) := by
    rw [record,longWord,v.ticksPart q _ dst _ _ _ _ _ _ g]
    exact eq
  have lt : t.val < (Z).length := by
    simp only [record,v.len,longWord,List.length_append]
    omega
  have a1 := Shared.indexed _ _ _ (Z) _ (hist.route m).1 lt _ eq2
  have eq3 : (Z)[t.val].2=dst t := by
    have e := v.realDest q (fun _ => true) dst t 0 (v.longWord q p) lt
    rw [Nat.zero_add] at e
    exact e
  rw [eq3,Nat.zero_add] at a1
  change agrees (backRead q v.hh fit (fun leaf => origin v.m v.b w i (leaf % 2^(2*v.b+64*v.m))) t ((D).vertex (Shared.tick q t)).2) _
  rw [Book.beforeTick,backRead,rawInput q dst _ _ rfl,readChosen hist m t _ rfl]
  have lim := v.readLimit q dst (v.word p) (List.replicate (delay q) .pass) 0 t ms.flatten (v.tracked q a _ _ h).2.2 g
  change ((((select (Z) ms.flatten).map view)[t.val]?).getD (none,none)).1.getD 0 < 2^(2*v.b+64*v.m) at lim
  simp only [rearValue,Nat.mod_eq_of_lt lim]
  exact a1
#print axioms actualRead
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat)
open Patch.Clock.Record
variable (take : Nat → Bool) (dst : Nat → Fin 16)
open KeySpace.Contact Graph Lean.Grind.Semiring
variable (src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (u : Fin (2^v.bits))
open Shared
variable (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (p : v.Journey) (h : p ∈ v.route q a (256*q.D))
    (ms : List Threshold.Mask) (m : ms ∈ admitted q (v.record q (fun _ => true) dst p))

variable (d : Capped q.D (4*q.b+1))
local notation "B" => v.packet q a dst src fit u cut hi size space p h ms m
local notation "F" => (B) src
local notation "D" => (B) dst
local notation "Y" => v.parts q dst src fit u i p ms
local notation "L" => v.traceLine dst src fit u (v.word p)
local notation "Z" => v.record q (fun _ => true) dst p

def returnColumn (i k : Nat) (rs : Ranks q) :=
  Contact.spectator (frontPart (shortRank q dst) q.B) *
    (decoderAll q d i (v.decoderJob q fit i) v.half k * Contact.spectator (tailPart rs 0))

theorem actualColumn (k : Nat) :
    v.returnColumn q dst fit d i k (D).bits = (D).lead d .decoder v.half k := by
  have eq : v.returnColumn q dst fit d i k (D).bits =
      (rebook q (D) (v.decoderJob q fit i)).lead d .decoder v.half k :=
    decoderColumn q d (D) _ _ v.hh k
  rw [eq,Book.normalized _ _ _ _ v.hh,Book.normalized _ _ _ _ v.hh,
    Book.completed,Book.completed]
  have keys : (rebook q (D) (v.decoderJob q fit i)).port .decoder = (D).port .decoder := by
    funext t
    rw [Book.port,Book.port,(v.actualRead q a dst src fit u cut hi size space p h ms m t).2]
  rw [keys]
  rfl
#print axioms actualColumn
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Lean.Grind.Semiring
open Patch.Clock.Record Shared
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (dst src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (i : Nat)
local notation "Addr" => Fin (2^v.bits)

def localLine (e : v.Call) (u : Addr) : Line K w g v.half where
  fit := fit
  half := v.hh
  base := origin v.m v.b w i
  src := src
  leaf _ := requestId e
  α _ := (e.inside v.half v.fetch).weight u
  β _ := Contact.beta v.half e

def privateStep (t : Nat) (e : v.Call) (x : Addr → Ghost.Series K w) (u : Addr) :=
  let flag := if calls e then some (Packet.low (4*q.b) (requestId e)) else none
  Ghost.read (v.localLine src fit i e u) t (flag,dst t)
    (x (Packet.low v.bits (u.val ^^^ (e.inside v.half v.fetch).mask)))

def privateWalk : Nat → List v.Call → (Addr → Ghost.Series K w) → Addr → Ghost.Series K w
  | _, [], x => x
  | t, e::es, x => privateWalk (t+1) es (v.privateStep q dst src fit i t e x)

variable (u : Fin (2^v.bits))
theorem walkRead (all : List v.Call) (t : Nat) (es : List v.Call)
    (tail : all.drop t = es) (x : Addr → Ghost.Series K w) :
    v.privateWalk q dst src fit i t es x u =
    Ghost.execute (v.traceLine dst src fit u all i) t (v.spool q (fun _ => true) dst t es)
      (x (v.before u es)) := by
  induction es generalizing t x with
  | nil => rfl
  | cons e es ih =>
    have nxt : all.drop (t+1) = es := by rw [← List.drop_drop,tail];rfl
    have event : v.eventAt all t = e := by
      unfold eventAt
      have val := congrArg (fun l => l[0]?) tail
      simp only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] at val
      rw [val];rfl
    have len : t < all.length := by
      have eq := congrArg List.length tail
      simp only [List.length_drop,List.length_cons] at eq
      omega
    rw [privateWalk,ih _ nxt,spool,Ghost.execute]
    apply congrArg (Ghost.execute _ _ _)
    funext l
    simp only [privateStep,Ghost.read,Line.quiet,traceLine,localLine,event,nxt,ite_true,
      len, Bool.true_and,before]

#print axioms walkRead

def privateActionAt (p : v.Journey) (x : Addr → All K w) :=
  v.privateWalk q dst src fit i 0 (v.word p) (fun j => Ghost.seed q (x j)) u []

theorem privateAt (p : v.Journey) (x : Addr → All K w) :
    v.privateActionAt q dst src fit i u p x =
    v.actionAt q dst src fit u i p (x (v.before u (v.word p))) := by
  unfold privateActionAt
  rw [v.walkRead q dst src fit i u (v.word p) 0 (v.word p) rfl]
  rfl

variable (a : Nat) (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (d : Capped q.D (4*q.b+1))

theorem privateSum (j k : Nat) (x : Addr → All K w) :
    Threshold.sum (v.route q a (256*q.D)).attach (fun p =>
      v.normalizedAll q a dst src fit u cut hi size space p.val p.property d j k *
      Contact.spectator (widen (x (v.before u (v.word p.val))))) =
    Shared.result q i (shortRank q src) (shortRank q dst)
      (Threshold.sum (v.route q a (256*q.D)) (fun p => v.privateActionAt q dst src fit i u p x)) := by
  rw [←Shared.sumResults,←Shared.attached (v.route q a (256*q.D)) (fun p =>
    Shared.result q i (shortRank q src) (shortRank q dst) (v.privateActionAt q dst src fit i u p x))]
  apply Ghost.sameSum
  rintro ⟨p,h⟩ _
  rw [v.privateAt]
  exact v.acceptedWord q a dst src fit u cut hi size space p h d j k _
#print axioms privateSum
end EntryClock.Instance

namespace EntryClock
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Lean.Grind.Semiring
open Patch.Clock.Record Shared
namespace Private
variable {K U X : Type} [CommRing K]
def pull (r : U → U) (A : U → Op K X) : Op K (U × X) where
  app f z := (A z.1).app (fun x => f (r z.1,x)) z.2
  linear f g z := (A z.1).linear (fun x => f (r z.1,x)) (fun x => g (r z.1,x)) _

theorem comp (r s : U → U) (A B : U → Op K X) :
    pull r A * pull s B = pull (s ∘ r) (fun u => A u * B (r u)) := rfl

theorem sumRead {P : Type} (ps : List P) (r : P → U → U) (A : P → U → Op K X)
    (f : U × X → K) (u : U) (x : X) :
    (Threshold.sum ps (fun p => pull (r p) (A p))).app f (u,x) =
      Threshold.sum ps (fun p => (A p u).app (fun y => f (r p u,y)) x) := by
  induction ps with
  | nil => simp only [Threshold.sum,Op.zero_apply]
  | cons p ps ih => rw [Threshold.sum,Threshold.sum,Op.add_apply,ih];rfl

theorem sumApp {P : Type} (ps : List P) (A : P → Op K X) (f : X → K) (x : X) :
    (Threshold.sum ps A).app f x = Threshold.sum ps (fun p => (A p).app f x) := by
  induction ps with
  | nil => simp only [Threshold.sum,Op.zero_apply]
  | cons p ps ih => rw [Threshold.sum,Threshold.sum,Op.add_apply,ih]
end Private
namespace Instance
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (dst src : Nat → Fin 16) {w g : Nat} (fit : w≤g)
variable (a : Nat) (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (d : Capped q.D (4*q.b+1))
local notation "Addr" => Fin (2^v.bits)
local notation "Run" => v.route q a (256*q.D)
local notation "BankX" => Graph.Signed.Index (Bank q w)
open Private
def restored (j k : Nat) : Op K (Addr × BankX) :=
  Threshold.sum (Run).attach fun p =>
    pull (fun u => v.before u (v.word p.val))
      (fun u => v.normalizedAll q a dst src fit u cut hi size space p.val p.property d j k)

theorem restored_read (j k : Nat) (f : Addr × BankX → K) (u : Addr) (x : BankX) :
    (v.restored q dst src fit a cut hi size space d j k).app f (u,x) =
      Threshold.sum (Run) (fun p =>
        (Shared.result q i (shortRank q src) (shortRank q dst)
          (v.actionAt q dst src fit u i p 1)).app (fun y => f (v.before u (v.word p),y)) x) := by
  rw [restored,sumRead,←Shared.attached (Run) (fun p =>
    (Shared.result q i (shortRank q src) (shortRank q dst)
      (v.actionAt q dst src fit u i p 1)).app (fun y => f (v.before u (v.word p),y)) x)]
  apply Ghost.sameSum
  rintro ⟨p,h⟩ _
  have eq := v.acceptedWord q a dst src fit u cut hi size space p h d j k 1
  have one : Contact.spectator (widen (q:=q) (1 : All K w)) = 1 := rfl
  rw [one,mul_one] at eq
  dsimp only
  rw [eq]
#print axioms restored_read
end Instance
end EntryClock

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Lean.Grind.Semiring
open Patch.Clock.Record Shared Private Graph.Signed
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) {w : Nat}
local notation "Addr" => Fin (2^v.bits)
local notation "Tick" => Fin (Shared.ticks q)
variable (live : Fin (Shared.ticks q) → v.Incidence → Fin (2^v.bits) → Piece K w)

def backOne (e : v.Call) (u : Addr) :=
  Packet.low v.bits (u.val ^^^ (e.inside v.half v.fetch).mask)

def privateScore : Nat → v.Journey → Op K (Addr × AllKeys w × Nat)
  | _,.start _ => 1
  | 0,.step _ _ => 1
  | t+1,.step p e => if h : t<Shared.ticks q then
      pull (v.backOne e.weight) (fun u => bankAt t (live ⟨t,h⟩ e u).f) * privateScore t p
    else 1

theorem before_append (u : Addr) (xs ys : List v.Call) :
    v.before u (xs++ys) = v.before (v.before u ys) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,before,before,ih]

def sampleAt (xs : List v.Call) (u : Addr) (t : Tick) (e : v.Incidence) :=
  live t e (v.before u (xs.drop (t.val+1)))

theorem sampleScore (a n : Nat) (p : v.Journey) (h : p ∈ v.route q a n) (hn : n ≤ Shared.ticks q)
    (xs : List v.Call) (u : Addr) (f : Addr × AllKeys w × Nat → K) (y : AllKeys w × Nat) :
    (v.privateScore q live n p).app f (v.before u xs,y) =
    (v.scorePath q .forward (v.sampleAt q live (v.word p ++ xs) u) n p).app
      (fun z => f (v.before u (v.word p ++ xs),z)) y := by
  induction n generalizing p xs y with
  | zero =>
    obtain rfl := List.mem_singleton.mp h
    rfl
  | succ n ih =>
    obtain ⟨p,hp,r⟩ := List.mem_flatMap.mp h
    obtain ⟨e,_,r⟩ := List.mem_flatMap.mp r
    split at r
    · obtain rfl := List.mem_singleton.mp r
      have len := (v.tracked q a n p hp).1
      have lt : n < Shared.ticks q := hn
      rw [privateScore,dite_eq_left lt,word,List.append_assoc,List.singleton_append,
        scorePath,dite_eq_left lt]
      have drop : (v.word p ++ e.weight::xs).drop (n+1) = xs := by
        rw [←len,←List.drop_drop,List.drop_left];rfl
      have first : Book.choose .forward (v.sampleAt q live (v.word p ++ e.weight::xs) u ⟨n,lt⟩ e) =
          (live ⟨n,lt⟩ e (v.before u xs)).f := by simp only [sampleAt,drop,Book.choose]
      rw [first,Op.mul_apply,Op.mul_apply]
      change (bankAt n (live ⟨n,lt⟩ e (v.before u xs)).f).app
        (fun z => (v.privateScore q live n p).app f (v.before u (e.weight::xs),z)) y = _
      rw [funext (ih p hp (Nat.le_of_lt lt) (e.weight::xs))]
    · contradiction

theorem unsampled (a n : Nat) (p : v.Journey) (h : p ∈ v.route q a n) (hn : n ≤ Shared.ticks q) :
    v.privateScore q live n p = pull (fun u => v.before u (v.word p))
      (fun u => v.scorePath q .forward (v.sampleAt q live (v.word p) u) n p) := by
  apply Op.point
  rintro f ⟨u,y⟩
  have r := v.sampleScore q live a n p h hn [] u f y
  rw [List.append_nil] at r
  exact r
#print axioms unsampled
end EntryClock.Instance

namespace EntryClock.Private
open Lean.Grind PhaseClock KeySpace.Contact Graph Lean.Grind.Semiring Shared
variable {K U : Type} [CommRing K] {w : Nat} (q : Plan)
local notation "Y" => AllKeys w × Nat
local notation "X" => Graph.Signed.Index (Bank q w)

def spread (A : Op K (U × Y)) : Op K (U × X) where
  app f z := A.app (fun p => f (p.1,z.2.1,z.2.2.1,z.2.2.2.1,p.2)) (z.1,z.2.2.2.2)
  linear f g z := A.linear (fun p => f (p.1,z.2.1,z.2.2.1,z.2.2.2.1,p.2))
    (fun p => g (p.1,z.2.1,z.2.2.1,z.2.2.2.1,p.2)) _

def finish (i : Nat) (x y : Ranks q) (A : Op K (U × Y)) :=
  pull (id : U → U) (fun _ => Shared.result q i x y (1 : All K w)) * spread q A

theorem finish_pull (i : Nat) (x y : Ranks q) (r : U → U) (A : U → All K w) :
    finish q i x y (pull r A) = pull r (fun u => Shared.result q i x y (A u)) := by
  apply Op.point
  rintro f ⟨u,m,p,b,z⟩
  simp only [finish,Op.mul_apply,pull,Shared.result,Graph.Signed.b,Contact.spectator,
    id_eq,Shared.matrix,widen,Op.one_apply,spread]

theorem finish_sum {P : Type} (ps : List P) (A : P → Op K (U × Y)) (i : Nat) (x y : Ranks q) :
    finish q i x y (Threshold.sum ps A) = Threshold.sum ps (fun p => finish q i x y (A p)) := by
  unfold finish
  rw [Threshold.left]
  congr 1
  apply Op.point
  intro f z
  rw [sumApp]
  unfold spread
  simp only [sumApp]
end EntryClock.Private
namespace EntryClock.Instance
open Lean.Grind PhaseClock KeySpace.Contact Graph Lean.Grind.Semiring Shared Private
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat) {w : Nat}
variable (live : Fin (Shared.ticks q) → v.Incidence → Fin (2^v.bits) → Piece K w)
local notation "Run" => v.route q a (Shared.ticks q)
theorem restoreScores (i : Nat) (x y : Ranks q) (B : All K w) :
    Private.finish q i x y
      (pull id (fun _ => B) * Threshold.sum (Run) (v.privateScore q live (Shared.ticks q))) =
    Threshold.sum (Run) (fun p => pull (fun u => v.before u (v.word p)) (fun u =>
      Shared.result q i x y (B * v.scorePath q .forward (v.sampleAt q live (v.word p) u)
        (Shared.ticks q) p))) := by
  rw [←Threshold.left,finish_sum]
  apply Ghost.sameSum
  intro p hp
  rw [v.unsampled q live a _ p hp (Nat.le_refl _),Private.comp,finish_pull]
  rfl
#print axioms restoreScores
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Lean.Grind.Semiring
open Patch.Clock.Record Shared Private
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (dst src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (i : Nat)
local notation "Addr" => Fin (2^v.bits)

def now (t : Nat) (e : v.Call) (mark : Bool) (u : Addr) :=
  let flag := if calls e then some (Packet.low (4*q.b) (requestId e)) else none
  Ghost.merge (v.localLine src fit i e u) t (flag,dst t) mark

def localWord (part : Piece K w → KeySpace.A K w) :
    Nat → List v.Call → Threshold.Mask → Op K (Addr × AllKeys w × Nat)
  | _, [], _ => 1
  | t, e::es, m =>
      localWord part (t+1) es m.tail *
        pull (v.backOne e) (fun u => bankAt t (part (v.now q dst src fit i t e (m.headD false) u)))

theorem unpin (part : Piece K w → KeySpace.A K w) (all : List v.Call) (t : Nat) (es : List v.Call)
    (tail : all.drop t = es) (m : Threshold.Mask) :
    v.localWord q dst src fit i part t es m =
      pull (fun u => v.before u es) (fun u =>
        Piece.run part t (Ghost.circuit (v.traceLine dst src fit u all i) t
          (v.spool q (fun _ => true) dst t es) m)) := by
  induction es generalizing t m with
  | nil => rfl
  | cons e es ih =>
    have nxt : all.drop (t+1) = es := by rw [← List.drop_drop,tail];rfl
    have event : v.eventAt all t = e := by
      unfold eventAt
      have val := congrArg (fun l => l[0]?) tail
      simp only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] at val
      rw [val];rfl
    have len : t < all.length := by
      have eq := congrArg List.length tail
      simp only [List.length_drop,List.length_cons] at eq
      omega
    rw [localWord,ih _ nxt,Private.comp]
    apply congrArg (pull (fun u => v.before u (e::es)))
    funext u
    rw [spool,Ghost.circuit,Piece.run]
    simp only [now,Bool.true_and]
    congr 3
    cases f : calls e <;> cases b : m.headD false <;>
      simp only [Ghost.merge,Line.stage,Line.quiet,Line.hit,traceLine,localLine,event,nxt,
        ite_true,len,Bool.false_eq_true,ite_false] <;> rfl
#print axioms unpin
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Lean.Grind.Semiring
open Patch.Clock.Record Shared Private
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (dst src : Nat → Fin 16) {w g : Nat} (fit : w≤g)
variable (a : Nat) (cut : v.markers q a ≤ C q) {H i : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (d : Capped q.D (4*q.b+1))
local notation "Addr" => Fin (2^v.bits)
local notation "Run" => v.route q a (256*q.D)
local notation "Y" => AllKeys w × Nat
def localPaths (i : Nat) :=
  Threshold.sum (Run) fun p =>
    Threshold.sum (admitted q (v.record q (fun _ => true) dst p)) fun ms =>
      pull (id : Addr → Addr) (fun _ => Threshold.lambda (All K w) (29*q.b) q.threshold ms) *
      v.localWord q dst src fit i Piece.fused 0 (v.word p) ms.flatten

theorem restored_paths (j k : Nat) :
    v.restored q dst src fit a cut hi size space d j k =
    Private.finish q i (shortRank q src) (shortRank q dst) (v.localPaths q dst src fit a i) := by
  rw [restored,localPaths,finish_sum,←Shared.attached (Run) (fun p =>
    Private.finish q i (shortRank q src) (shortRank q dst)
      (Threshold.sum (admitted q (v.record q (fun _ => true) dst p)) fun ms =>
        pull (id : Addr → Addr) (fun _ => Threshold.lambda (All K w) (29*q.b) q.threshold ms) *
        v.localWord q dst src fit i Piece.fused 0 (v.word p) ms.flatten))]
  apply Ghost.sameSum
  rintro ⟨p,h⟩ _
  dsimp only
  have L := v.unpin q dst src fit i Piece.fused (v.word p) 0 (v.word p) rfl
  rw [finish_sum]
  apply Op.point
  rintro f ⟨u,y⟩
  simp only [L,Private.comp,finish_pull]
  rw [sumRead]
  change (v.normalizedAll q a dst src fit u cut hi size space p h d j k).app
    (fun z => f (v.before u (v.word p),z)) y = _
  erw [normalizedAll,sumApp,←Shared.attached (admitted q (v.record q (fun _ => true) dst p))
    (fun ms => (Shared.result q i (shortRank q src) (shortRank q dst)
      (Threshold.lambda (All K w) (29*q.b) q.threshold ms * Piece.run Piece.fused 0
        (v.parts q dst src fit u i p ms))).app (fun z => f (v.before u (v.word p),z)) y)]
  apply Ghost.sameSum
  rintro ⟨ms,m⟩ _
  dsimp only
  rw [v.forwardEq]
  exact congrArg (fun A => A.app (fun z => f (v.before u (v.word p),z)) y)
    (Shared.billOn i (shortRank q src) (shortRank q dst) _ _)
#print axioms restored_paths
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Lean.Grind.Semiring
open Patch.Clock.Record Shared Private
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (dst src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (i : Nat)
local notation "Addr" => Fin (2^v.bits)

theorem rearPrivate (u z : Addr) (es : List v.Call) (t : Nat)
    (ys : Record.Tape q.b) (m : Threshold.Mask) :
    let f := fun a => Ghost.circuit (v.traceLine dst src fit a es i) t ys m
    Piece.run Piece.r t (f u) = Piece.run Piece.r t (f z) ∧
    Piece.run Piece.m t (f u) = Piece.run Piece.m t (f z) := by
  dsimp only
  induction ys generalizing t m with
  | nil => exact ⟨rfl,rfl⟩
  | cons y ys ih =>
    rw [Ghost.circuit,Ghost.circuit,Piece.run,Piece.run,Piece.run,Piece.run,
      (ih (t+1) m.tail).1,(ih (t+1) m.tail).2]
    obtain ⟨_|j,s⟩ := y <;> cases m.headD false <;> exact ⟨rfl,rfl⟩

def fixedRear (p : v.Journey) (ms : List Threshold.Mask) :=
  let ys := v.parts q dst src fit (Packet.low v.bits 0) i p ms
  Piece.run Piece.r 0 ys * Piece.run Piece.m 0 ys

theorem splitPrivate (p : v.Journey) (ms : List Threshold.Mask) :
    v.localWord q dst src fit i Piece.fused 0 (v.word p) ms.flatten =
    pull (id : Addr → Addr) (fun _ => v.fixedRear q dst src fit i p ms) *
      v.localWord q dst src fit i Piece.f 0 (v.word p) ms.flatten := by
  have E (l : Piece K w → KeySpace.A K w) := v.unpin q dst src fit i l (v.word p) 0 (v.word p) rfl ms.flatten
  rw [E,E,Private.comp]
  apply congrArg (pull (fun u => v.before u (v.word p)))
  funext u
  have e := v.rearPrivate q dst src fit i u (Packet.low v.bits 0) (v.word p) 0
    (v.spool q (fun _ => true) dst 0 (v.word p)) ms.flatten
  dsimp only at e
  rw [←Piece.combine,e.1,e.2]
  rfl
#print axioms splitPrivate
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind PhaseClock Program Patch.Clock KeySpace.Contact Graph Lean.Grind.Semiring
open Patch.Clock.Record Shared Private
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (dst src : Nat → Fin 16) {w g : Nat} (fit : w≤g) (i : Nat)
local notation "Addr" => Fin (2^v.bits)
variable (a : Nat)

def currentPiece (m : Threshold.Mask) (t : Fin (Shared.ticks q)) (e : v.Incidence) (u : Addr) :=
  v.now q dst src fit i t e.weight ((m.drop t.val).headD false) u

theorem word_append (es : List v.Call) (e : v.Call) (t : Nat) (m : Threshold.Mask) :
    v.localWord q dst src fit i Piece.f t (es ++ [e]) m =
      pull (v.backOne e) (fun u => bankAt (t+es.length)
        (v.now q dst src fit i (t+es.length) e ((m.drop es.length).headD false) u).f) *
        v.localWord q dst src fit i Piece.f t es m := by
  induction es generalizing t m with
  | nil => rw [List.nil_append,localWord,localWord,localWord,one_mul,mul_one];rfl
  | cons y es ih =>
    rw [List.cons_append,localWord,ih,localWord,mul_assoc,List.length_cons,
      show t+1+es.length=t+(es.length+1) by omega,
      show m.tail.drop es.length=m.drop (es.length+1) by
        rw [←List.drop_one,List.drop_drop,Nat.add_comm]]

theorem scoreNow (n : Nat) (p : v.Journey) (h : p ∈ v.route q a n) (hn : n ≤ Shared.ticks q)
    (m : Threshold.Mask) :
    v.privateScore q (v.currentPiece q dst src fit i m) n p =
      v.localWord q dst src fit i Piece.f 0 (v.word p) m := by
  induction n generalizing p with
  | zero =>
    obtain rfl := List.mem_singleton.mp h
    rfl
  | succ n ih =>
    obtain ⟨p,hp,r⟩ := List.mem_flatMap.mp h
    obtain ⟨e,_,r⟩ := List.mem_flatMap.mp r
    split at r
    · obtain rfl := List.mem_singleton.mp r
      have lt : n < Shared.ticks q := hn
      rw [privateScore,dite_eq_left lt,ih p hp (Nat.le_of_lt lt),word,word_append,
        (v.tracked q a n p hp).1,Nat.zero_add]
      rfl
    · contradiction

def privateTransfers (p : v.Journey) (ms : List Threshold.Mask) :=
  pull (id : Addr → Addr) (fun _ =>
    Threshold.lambda (All K w) (29*q.b) q.threshold ms *
    v.fixedRear q dst src fit i p ms) *
  v.privateScore q (v.currentPiece q dst src fit i ms.flatten) (Shared.ticks q) p

theorem byTransfers :
    v.localPaths q dst src fit a i =
      Threshold.sum (v.route q a (Shared.ticks q)) (fun p =>
        Threshold.sum (admitted q (v.record q (fun _ => true) dst p))
          (v.privateTransfers q dst src fit i p)) := by
  apply Ghost.sameSum
  intro p hp
  apply Ghost.sameSum
  intro m _
  rw [privateTransfers,v.scoreNow q dst src fit i a _ p hp (Nat.le_refl _),
    splitPrivate,←mul_assoc,Private.comp]
  rfl
#print axioms byTransfers
variable (cut : v.markers q a ≤ C q) {H : Nat} (hi : i<2^H) (size : 64*H ≤ q.D)
    (space : 2*v.b+64*v.m ≤ 4*q.b) (d : Capped q.D (4*q.b+1))
theorem privateColumn (j k : Nat) :
    v.restored q dst src fit a cut hi size space d j k =
      Private.finish q i (shortRank q src) (shortRank q dst)
        (Threshold.sum (v.route q a (Shared.ticks q)) (fun p =>
          Threshold.sum (admitted q (v.record q (fun _ => true) dst p))
            (v.privateTransfers q dst src fit i p))) := by
  rw [restored_paths,byTransfers]
#print axioms privateColumn
end EntryClock.Instance

namespace Graph.Signed.Sweep
open Lean.Grind Lean.Grind.Semiring Graph.Paths
variable {K : Type} [CommRing K] {L : Layout} {G d N m : Nat} {t : K}

theorem normalize_app (c : K) (n : Nat) (u : A K Data) (x : Index Data → K) (z : Index Data) :
    (normalize (Op.scalar c) n u).app x z = c^n * u.app x z := by
  induction n generalizing u with
  | zero => rw [normalize,pow_zero,one_mul]
  | succ n ih => rw [normalize,ih,pow_succ,Op.mul_apply,Op.scalar_apply,mul_assoc]

variable {I J : Cell L G (2*G) K} {X : Nat → Cell L G (2*G) K}
theorem physical {q : V m → Nat} {s : Mode} {us : List (U K Data m)}
    {es : Nat → List (E K Data m)} {vs : List (U K Data m)}
    (o : Ordered q s us es vs d)
    (ht : t+t=1) (start : Cell.Sound t I) (stop : Cell.Sound t J)
    (steps : ∀ i, i<d → Cell.Sound t (X i))
    (first : I.action = Paths.M g (a s) us) (last : J.action = Paths.J g (b s) vs)
    (mid : (fun i => (X i).action) = Xk g es)
    (rank : ∀ i, i<L.size → (L.rank (L.read i)).val = i)
    (call : Rows.Child K) (ready : Rows.Ready G t call) (y : Rows.Tape K)
    (H z r f j : Nat) (hz : z < H) (hr : r < 2^(2*G)) (hf : f < L.size)
    (hj : d+j ≤ N) :
    let out := column I J X N d j
    let entry := fun i =>
      Rows.get (Rows.applyPlan call G H L.size (out.out (d+i)) (out.rows.map Rows.record) y)
        ((z*L.size+f)*2^(2*G)+r) 0
    (∀ i, i<j → entry i = 0) ∧
    t^(d+1)*entry j =
      (total (result (b s)) (complete us es d vs)).app
        (Keys.vector L G y z) (bundle (L.read f) r) := by
  have h : L.Reads (2*G) (Rows.initial L.size (2^(2*G)) y) 0 (Keys.vector L G y) := by
    intro h i k _ hk
    change Rows.get y ((h*L.size+k)*2^(2*G)+i) 0 =
      Rows.get y ((h*L.size+(L.rank (L.read k)).val)*2^(2*G)+i) 0
    rw [rank k hk]
  have u := column_ok (N:=N) start stop steps h j
  rw [first,last,mid] at u
  have e := o.retained t ht j
  dsimp only
  constructor
  · intro i hi
    have v := u.read y (d+i) (by omega) call ready H z r f hz hr hf
    rw [e.1 i hi,Op.zero_apply] at v
    exact v
  · rw [←e.2,normalize_app]
    exact congrArg (fun a => t^(d+1)*a) (u.read y (d+j) hj call ready H z r f hz hr hf)
#print axioms physical
end Graph.Signed.Sweep
end
