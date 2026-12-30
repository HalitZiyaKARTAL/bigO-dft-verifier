import Submission.HalitZiyaKARTAL_01_RecordsAndSignedGraphs




section
namespace Graph.Signed
open Lean.Grind Lean.Grind.Semiring Graph.Paths

structure Layout where
  size : Nat
  positive : 0 < size
  read : Nat → Control
  rank : Control → Fin size

variable {K : Type} [CommRing K]
namespace Layout
variable (L : Layout)

def Fits (k : Nat) (t : Table K) : Prop :=
  ∀ i, i < L.size → ∀ e ∈ t,
    L.read (L.rank (e.src (L.read i))).val = e.src (L.read i) ∧ e.mask (L.read i) < 2^k

def edge (a i : Nat) (e : Line K) : Port.Edge K :=
  ⟨a,(L.rank (e.src (L.read i))).val,e.c (L.read i),e.mask (L.read i)⟩

def row (a : Nat) (t : Table K) : Port.Row K where
  size := L.size
  width := 0
  edges i := t.map (L.edge a i)
  aligned := Nat.one_dvd _
  positive := L.positive

omit [CommRing K] in
theorem valid {k p a : Nat} {t : Table K} (hf : L.Fits k t)
    (ha : a ≤ p) {shape : Port.Shape} (hs : shape a = L.size) (g : Nat) :
    (L.row a t).Valid p shape g (2^k) := by
  refine ⟨.inl rfl,?_⟩
  intro i hi e he
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
  rw [show (L.edge a i w).src = a from rfl,hs]
  exact ⟨ha,(L.rank _).isLt,(hf i hi w hw).2⟩

def Reads (k : Nat) (x : Port.Store K) (a : Nat) (f : Nat → Index Data → K) : Prop :=
  ∀ h d i, d < 2^k → i < L.size → x a h d i = f h (bundle (L.read i) d)

theorem atRow {k a : Nat} {t : Table K} (hf : L.Fits k t) (c : K)
    {x : Port.Store K} {f : Nat → Index Data → K} (r : L.Reads k x a f)
    (h d i : Nat) (hd : d < 2^k) (hi : i < L.size) :
    Port.sumEdges (Window.arithmetic c) x h d (t.map (L.edge a i)) =
      (run t).app (f h) (bundle (L.read i) d) := by
  induction t with
  | nil => exact (Op.zero_apply ..).symm
  | cons e t ih =>
    obtain ⟨he,hm⟩ := hf i hi e (List.mem_cons_self ..)
    have ft : L.Fits k t := fun j hj p hp => hf j hj p (List.mem_cons_of_mem _ hp)
    rw [List.map_cons,Port.sumEdges,ih ft,cons,Op.add_apply]
    simp only [Window.arithmetic,edge,execute,index,bundle]
    rw [r h _ _ (Nat.xor_lt_two_pow hd hm) (L.rank _).isLt,he]
    rfl

theorem evaluate {k a : Nat} {t : Table K} (hf : L.Fits k t) (c : K)
    {x : Port.Store K} {f : Nat → Index Data → K} (r : L.Reads k x a f)
    (h d i : Nat) (hd : d < 2^k) (hi : i < L.size) :
    (L.row a t).eval (Window.arithmetic c) x h d i =
      (run t).app (f h) (bundle (L.read i) d) :=
  L.atRow hf c r h d i hd hi

def initial (f : Nat → Index Data → K) : Port.Store K :=
  fun _ h d i => f h (bundle (L.read i) d)

def physical (k : Nat) (t : Table K) (c : K) (f : Nat → Index Data → K) :=
  Port.physical (Window.arithmetic c) (2^k) [L.row 0 t] 0 (fun _ => L.size) (fun _ => 1)
    (fun a => Port.pack (2^k) L.size 1 (L.initial f a)) 1

theorem read_packed {k : Nat} {t : Table K} (hf : L.Fits k t) (c : K)
    (f : Nat → Index Data → K) (h d i : Nat) (hd : d < 2^k) (hi : i < L.size) :
    Port.read (2^k) L.size 1 (L.physical k t c f) h d i =
      (run t).app (f h) (bundle (L.read i) d) := by
  have hv : Port.Good 0 (2^k) [L.row 0 t] 0 (fun _ => L.size) :=
    ⟨L.valid hf (Nat.le_refl _) rfl _,trivial⟩
  have h0 := Port.initial (D:=2^k) (fun _ => L.size) (fun _ => 1) (L.initial f)
  have z := Port.packed_prefix (Window.arithmetic c) _ hv h0 1 (Nat.le_refl _) h d i hd hi
  rw [Port.newest] at z
  exact z.trans (L.evaluate (a:=0) (f:=f) hf c (fun _ _ _ _ _ => rfl) h d i hd hi)

omit [CommRing K] in
theorem price (a : Nat) (t : Table K) (J : Nat) (rate : Nat → Nat) :
    Port.scans J (L.row a t) = J*(L.size + L.size*t.length) ∧
    Port.price J rate (L.row a t) = 0 := by
  refine ⟨?_,rfl⟩
  simp only [Port.scans,Port.Row.count,row,List.length_map,Port.total_const]

#print axioms read_packed
end Layout

namespace Plan
variable {m : Nat} (P : Plan K m) (L : Layout)

theorem read_link {k : Nat} (n : Nat) (hf : L.Fits k (P.link n)) (c : K)
    (f : Nat → Index Data → K) (h d i : Nat) (hd : d < 2^k) (hi : i < L.size) :
    Port.read (2^k) L.size 1 (L.physical k (P.link n) c f) h d i =
      (Xk g P.es n).app (f h) (bundle (L.read i) d) := by
  rw [L.read_packed hf c f h d i hd hi,P.link_eq]

theorem read_init {k : Nat} (s : Mode) (hf : L.Fits k (P.init s)) (c : K)
    (f : Nat → Index Data → K) (h d i : Nat) (hd : d < 2^k) (hi : i < L.size) :
    Port.read (2^k) L.size 1 (L.physical k (P.init s) c f) h d i =
      (M g (a s) P.us).app (f h) (bundle (L.read i) d) := by
  rw [L.read_packed hf c f h d i hd hi,P.init_eq]

theorem read_exit {k : Nat} (s : Mode) (hf : L.Fits k (P.exit s)) (c : K)
    (f : Nat → Index Data → K) (h d i : Nat) (hd : d < 2^k) (hi : i < L.size) :
    Port.read (2^k) L.size 1 (L.physical k (P.exit s) c f) h d i =
      (J g (b s) P.vs).app (f h) (bundle (L.read i) d) := by
  rw [L.read_packed hf c f h d i hd hi,P.exit_eq]

#print axioms read_link
end Plan
end Graph.Signed

namespace Graph.Signed
open Lean.Grind Lean.Grind.Semiring Graph.Paths
variable {K : Type} [CommRing K] {m : Nat}



inductive Expr (K : Type) where
  | raw (t : Table K)
  | key (i : Nat) (chirp : Bool)
  | plus (left right : Expr K)
  | seq (left right : Expr K)

namespace Expr

def expand (T : Nat → Bool → Table K) : Expr K → Table K
  | .raw t => t
  | .key i c => T i c
  | .plus l r => expand T l ++ expand T r
  | .seq l r => times (expand T l) (expand T r)

def value (T : Nat → Bool → Table K) : Expr K → A K Data
  | .raw t => run t
  | .key i c => run (T i c)
  | .plus l r => value T l + value T r
  | .seq l r => value T l * value T r

def calls : Expr K → Nat
  | .raw _ => 0
  | .key _ _ => 1
  | .plus l r => calls l + calls r
  | .seq l r => calls l + calls r

theorem correct (T : Nat → Bool → Table K) (e : Expr K) :
    run (expand T e) = value T e := by
  induction e with
  | raw | key => rfl
  | plus l r ih jh => rw [expand,append,ih,jh,value]
  | seq l r ih jh => rw [expand,times_run,ih,jh,value]

def surround (i : Nat) (c : Bool) (r : Expr K) : Expr K :=
  .seq (.key i c) (.seq r (.key i c))

def sum : List (Expr K) → Expr K
  | [] => .raw []
  | e::es => .plus e (sum es)

def inside (p i : Nat) (R : Nat → Nat → Table K) : Expr K :=
  sum ((List.range (p-i)).map fun k => surround (i+1+k) true (.raw (R i (i+1+k))))

def group (p i : Nat) (R : Nat → Nat → Table K) : Expr K :=
  surround i (i == 0) (inside p i R)

def program (p : Nat) (s : Mode) (R : Nat → Nat → Table K) : Expr K :=
  match s with
  | .forward => sum ((List.range p).map fun i => group p i R)
  | .decoder => group p 0 R

theorem shared (T : Nat → Bool → Table K) (i : Nat) (c : Bool) (es : List (Expr K)) :
    value T (surround i c (sum es)) =
      total (fun e => value T (surround i c e)) es := by
  induction es with
  | nil => simp only [surround,sum,value,run,total,mul_zero,zero_mul]
  | cons e es ih =>
    rw [total,← ih]
    simp only [surround,sum,value,right_distrib,left_distrib]

theorem group_eq (T : Nat → Bool → Table K) (p i : Nat) (R : Nat → Nat → Table K) :
    value T (group p i R) =
      total (fun k => run (T i (i == 0)) * (run (T (i+1+k) true) *
        (run (R i (i+1+k)) * run (T (i+1+k) true)) * run (T i (i == 0))))
        (List.range (p-i)) := by
  rw [group,inside,shared]
  generalize List.range (p-i) = js
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.map_cons,total,total,ih]; rfl

omit [CommRing K] in
theorem count_sum (xs : List Nat) (f : Nat → Expr K) (n : Nat)
    (hf : ∀ i, calls (f i) = n) :
    calls (sum (xs.map f)) = xs.length*n := by
  induction xs with
  | nil => simp [sum,calls]
  | cons x xs ih => rw [List.map_cons,sum,calls,ih,hf,List.length_cons,Nat.succ_mul,Nat.add_comm]

omit [CommRing K] in
theorem count_group (p i : Nat) (R : Nat → Nat → Table K) :
    calls (group p i R) = 2 + (p-i)*2 := by
  simp only [group,surround,calls,inside]
  rw [count_sum _ _ 2 (fun _ => rfl),List.length_range]
  omega

def totalGroups (p : Nat) : List Nat → Nat
  | [] => 0
  | i::is => 2 + (p-i)*2 + totalGroups p is

omit [CommRing K] in
theorem count_groups (p : Nat) (is : List Nat) (R : Nat → Nat → Table K) :
    calls (sum (is.map fun i => group p i R)) = totalGroups p is := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.map_cons,sum,calls,count_group,ih,totalGroups]

omit [CommRing K] in
theorem price (R : Nat → Nat → Table K) :
    calls (program 16 .forward R) = 304 ∧ calls (program 16 .decoder R) = 34 := by
  constructor
  · rw [program,count_groups]; decide
  · rw [program,count_group]

theorem packed (L : Layout) (T : Nat → Bool → Table K) (e : Expr K)
    {k : Nat} (hf : L.Fits k (expand T e)) (c : K)
    (f : Nat → Index Data → K) (h d i : Nat) (hd : d < 2^k) (hi : i < L.size) :
    Port.read (2^k) L.size 1 (L.physical k (expand T e) c f) h d i =
      (value T e).app (f h) (bundle (L.read i) d) := by
  rw [L.read_packed hf c f h d i hd hi,correct]

#print axioms group_eq
#print axioms price
#print axioms packed
end Expr
end Graph.Signed

namespace Graph.Signed.Key
open Lean.Grind Lean.Grind.Semiring Graph.Paths
variable {K : Type} [CommRing K]

def shift (i w u v : Nat) (t : K) : Line K :=
  let m := v*2^w + u
  lift (localEdit i (fun x => x ^^^ m)
    (fun _ => t^w * Window.sign w u v) (fun _ => 0))

def cat (f : Nat → Table K) : Nat → Table K
  | 0 => []
  | n+1 => cat f n ++ f n

def kernel (i w : Nat) (t : K) := cat (fun u => cat (fun v =>
  pure (shift i w u v t)) (2^w)) (2^w)

theorem loop (f : Nat → Table K) (n : Nat) (x : Index Data → K) (z : Index Data) :
    (run (cat f n)).app x z = Window.sum (fun i => (run (f i)).app x z) n := by
  induction n with
  | zero => exact Op.zero_apply ..
  | succ n ih => rw [cat,append,Op.add_apply,ih,Window.sum]

theorem scale (n : Nat) (c : K) (f : Nat → K) :
    c * Window.sum f n = Window.sum (fun i => c * f i) n := by
  induction n with
  | zero => exact mul_zero _
  | succ n ih => rw [Window.sum,left_distrib,ih,Window.sum]

def xorKey (i m : Nat) (z : Control) : Control :=
  (z.1,z.2.1,put z.2.2 i (z.2.2 i ^^^ m))

theorem eval (i w : Nat) (t : K) (x : Index Data → K) (z : Control) (d : Nat) :
    (run (kernel i w t)).app x (bundle z d) =
      t^w * Window.sum (fun u => Window.sum (fun v => Window.sign w u v *
        x (bundle (xorKey i (v*2^w+u) z) d)) (2^w)) (2^w) := by
  simp only [kernel,loop,scale,pure_run,execute,lift,shift,localEdit,index,bundle,xorKey,
    Nat.xor_zero,mul_assoc]

structure Aligned (L : Layout) (i w : Nat) : Prop where
  blocks : 2^(4*w) ∣ L.size
  order : ∀ r, r < L.size → ∀ m, m < 2^(2*w) →
    L.read (r/2^(4*w)*2^(4*w) + ((r%2^(4*w)) ^^^ m)) = xorKey i m (L.read r)

variable {i w : Nat} {L : Layout}
def call (h : Aligned L i w) (a : Nat) : Port.Row K where
  size := L.size
  width := w
  aligned := h.blocks
  positive := L.positive
  edges r := [⟨a,r,1,0⟩]

theorem valid (h : Aligned L i w) (a p g k : Nat) (ha : a ≤ p) (hg : w < g)
    (hw : ∃ j : Nat, w = 2^j) {shape : Port.Shape} (hs : shape a = L.size) :
    (call (K:=K) h a).Valid p shape g (2^k) := by
  refine ⟨.inr ⟨hg,hw⟩,?_⟩
  intro r hr e he
  rw [show (call (K:=K) h a).edges r = [⟨a,r,1,0⟩] from rfl,List.mem_singleton] at he
  subst e
  exact ⟨ha,hs.symm ▸ (show r < L.size from hr),Nat.pow_pos (by decide)⟩

theorem read (h : Aligned L i w) (hw : w ≠ 0) (a k : Nat) (t : K)
    {x : Port.Store K} {f : Nat → Index Data → K} (r : L.Reads k x a f)
    (z d j : Nat) (hd : d < 2^k) (hj : j < L.size) :
    (call h a).eval (Window.arithmetic t) x z d j =
      (run (kernel i w t)).app (f z) (bundle (L.read j) d) := by
  rw [Window.row_kernel t (call h a) hw,eval]
  simp only [call,Port.Row.block,Port.sumEdges,Window.arithmetic,Nat.xor_zero,
    one_mul,add_zero,Window.kernel]
  refine congrArg _ (Window.sum_congr fun u hu => Window.sum_congr fun v hv => ?_)
  have hm : v*2^w+u < 2^(2*w) := by
    rw [Nat.two_mul,Nat.pow_add]
    exact Port.below hv hu
  have hb : 0 < 2^(4*w) := Nat.pow_pos (by decide)
  have hs := Nat.xor_lt_two_pow (Nat.mod_lt j hb)
    (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*w ≤ 4*w)))
  rw [r z _ _ hd (Port.block_inside hb h.blocks hj hs),h.order j hj _ hm]

theorem invoice (h : Aligned L i w) (hw : w ≠ 0) (a J : Nat) (rate : Nat → Nat) :
    Port.scans J (call (K:=K) h a) = J*(L.size+L.size) ∧
    Port.price J rate (call (K:=K) h a) = J*L.size*rate w := by
  rw [Port.exact_price]
  simp [call,hw,Port.scans,Port.Row.count,Port.total_const]

#print axioms read
#print axioms invoice
end Graph.Signed.Key

namespace Graph.Signed.Key
open Lean.Grind Lean.Grind.Semiring
variable {K : Type} [CommRing K] {i w : Nat}

def diagonal (i w : Nat) (c : Bool) : Line K :=
  ⟨id,fun z => if c then Window.sign w (z.2.2 i) (z.2.2 i / 2^w) else 1,fun _ => 0⟩

def prep (w : Nat) (t : K) (i : Nat) (c : Bool) : Table K :=
  times (pure (diagonal i w c)) (times (kernel i w t) (pure (diagonal i w c)))

theorem prep_eq (t : K) (c : Bool) (i w : Nat) :
    run (prep w t i c) = execute (diagonal i w c) *
      (run (kernel i w t) * execute (diagonal i w c)) := by
  rw [prep,times_run,times_run,pure_run]

structure Perm (L M : Layout) where
  same : M.size = L.size
  into : Nat → Fin L.size
  back : Nat → Fin M.size
  forward : ∀ j, j < M.size → L.read (into j).val = M.read j
  reverse : ∀ j, j < L.size → M.read (back j).val = L.read j

variable {L M : Layout}

def move (L : Layout) (n : Nat) (p : Nat → Fin n) (i w a : Nat) (c : Bool) : Port.Row K where
  width := 0
  size := L.size
  positive := L.positive
  aligned := Nat.one_dvd _
  edges j := [⟨a,(p j).val,(diagonal i w c).c (L.read j),0⟩]

theorem move_read (p : Nat → Fin L.size) (ep : ∀ j, j < M.size → L.read (p j).val = M.read j)
    (i w a k : Nat) (t : K) (c : Bool)
    {x : Port.Store K} {f : Nat → Index Data → K} (r : L.Reads k x a f)
    (z d j : Nat) (hd : d < 2^k) (hj : j < M.size) :
    (move M _ p i w a c).eval (Window.arithmetic t) x z d j =
      (execute (diagonal i w c)).app (f z) (bundle (M.read j) d) := by
  simp only [move,Port.Row.eval,ite_true,Port.sumEdges,Window.arithmetic,Nat.xor_zero,add_zero]
  rw [r _ _ _ hd (p _).isLt, ep j hj]
  simp [execute,index,bundle,diagonal]

def rows (p : Perm L M) (h : Aligned M i w) (a n : Nat) (c : Bool) : List (Port.Row K) :=
  [move M _ p.into i w a c,call h (n+1),move L _ p.back i w (n+2) c]

theorem stage (p : Perm L M) (h : Aligned M i w) (hw : w ≠ 0)
    (a n k : Nat) (t : K) (c : Bool)
    {x : Port.Store K} {f : Nat → Index Data → K} (r : L.Reads k x a f) :
    L.Reads k (Port.run (Window.arithmetic t) (rows p h a n c) n x) (n+3)
      (fun z => (run (prep w t i c)).app (f z)) := by
  let u := move (K:=K) M _ p.into i w a c
  let y := Port.put x (n+1) (u.eval (Window.arithmetic t) x)
  let v := call (K:=K) h (n+1)
  let z := Port.put y (n+2) (v.eval (Window.arithmetic t) y)
  have hy : M.Reads k y (n+1) (fun j => (execute (diagonal i w c)).app (f j)) := by
    intro b d j hd hj
    simp only [y,Port.put,ite_true]
    exact move_read _ p.forward _ _ _ _ _ _ r _ _ _ hd hj
  have hz : M.Reads k z (n+2)
      (fun j => (run (kernel i w t)).app ((execute (diagonal i w c)).app (f j))) := by
    intro b d j hd hj
    simp only [z,Port.put,ite_true]
    exact read h hw _ _ t hy _ _ _ hd hj
  intro b d j hd hj
  rw [rows,Port.run,Port.run,Port.newest,prep_eq]
  exact move_read _ p.reverse _ _ _ _ _ _ hz _ _ _ hd hj

theorem move_valid {p : Nat → Fin L.size} {a n : Nat} (ha : a ≤ n) {shape : Port.Shape}
    (hs : shape a = L.size) (i w : Nat) (c : Bool) (M : Layout) (g k : Nat) :
    (move (K:=K) M _ p i w a c).Valid n shape g (2^k) := by
  refine ⟨.inl rfl,?_⟩
  intro r _ e he
  simp only [move,List.mem_singleton] at he
  subst e
  simp only [ha,hs,(p _).isLt,true_and]
  exact Nat.pow_pos (by decide)

theorem good (p : Perm L M) (h : Aligned M i w) (c : Bool)
    {a n g : Nat} (k : Nat) (ha : a ≤ n) {shape : Port.Shape}
    (hs : shape a = L.size) (hg : w < g) (hw : ∃ j : Nat, w = 2^j) :
    Port.Good g (2^k) (rows (K:=K) p h a n c) n shape := by
  refine ⟨move_valid ha hs _ _ _ _ _ _,valid h _ _ _ _ (Nat.le_refl _) hg hw ?_,
    move_valid (Nat.le_refl _) ?_ _ _ _ _ _ _,trivial⟩
  · simp [Port.put,move]
  · simp [Port.put,call]

theorem bill (p : Perm L M) (h : Aligned M i w) (hw : w ≠ 0) (a n J : Nat)
    (c : Bool) (rate : Nat → Nat) :
    Port.bill (Port.price J rate) (rows (K:=K) p h a n c) = J*L.size*rate w ∧
    Port.bill (Port.scans J) (rows (K:=K) p h a n c) = 3*(J*(L.size+L.size)) := by
  simp only [rows,Port.bill,(invoice h hw _ _ rate).1,(invoice h hw _ _ rate).2]
  simp [move,Port.price,Port.scans,Port.Row.count,Port.total_const,p.same]
  omega

#print axioms stage
#print axioms good
#print axioms bill
end Graph.Signed.Key

namespace Window
open Lean.Grind Lean.Grind.Semiring
variable {K : Type}

def cat (f : Nat → List (Port.Edge K)) : Nat → List (Port.Edge K)
  | 0 => []
  | n+1 => cat f n ++ f n

theorem member {f : Nat → List (Port.Edge K)} {e : Port.Edge K} {n : Nat}
    (h : e ∈ cat f n) : ∃ i, i < n ∧ e ∈ f i := by
  induction n with
  | zero => simp [cat] at h
  | succ n ih =>
    rw [cat, List.mem_append] at h
    rcases h with h|h
    · obtain ⟨i,hi,he⟩ := ih h
      exact ⟨i,by omega,he⟩
    · exact ⟨n,by omega,h⟩

theorem length_cat {f : Nat → List (Port.Edge K)} {m : Nat}
    (hf : ∀ i, (f i).length = m) (n : Nat) : (cat f n).length = n*m := by
  induction n with
  | zero => simp [cat]
  | succ n ih => simp only [cat, List.length_append, ih, hf, Nat.succ_mul]

variable [Ring K]

theorem add_edges (half : K) (x : Port.Store K) (h d : Nat) (a b : List (Port.Edge K)) :
    Port.sumEdges (arithmetic half) x h d (a++b) =
    Port.sumEdges (arithmetic half) x h d a + Port.sumEdges (arithmetic half) x h d b := by
  induction a with
  | nil => simp only [List.nil_append, Port.sumEdges, arithmetic]; grind
  | cons e a ih =>
    rw [List.cons_append, Port.sumEdges, Port.sumEdges, ih]
    exact (add_assoc _ _ _).symm

theorem grouped (half : K) (x : Port.Store K) (h d : Nat)
    (f : Nat → List (Port.Edge K)) (n : Nat) :
    Port.sumEdges (arithmetic half) x h d (cat f n) =
    sum (fun i => Port.sumEdges (arithmetic half) x h d (f i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cat, add_edges, ih, sum]

theorem scale (c : K) (f : Nat → K) (n : Nat) :
    c * sum f n = sum (fun i => c * f i) n := by
  induction n with
  | zero => simp only [sum,mul_zero]
  | succ n ih => rw [sum,left_distrib,ih,sum]

def base (half : K) (w : Nat) : Port.Row K where
  width := 0
  size := 1
  edges := fun _ => cat (fun u => cat (fun v =>
    [⟨0,0,half^w * sign w u v,v*2^w+u⟩]) (2^w)) (2^w)
  positive := by decide
  aligned := by decide

theorem valid (half : K) (w : Nat) :
    (base half w).Valid 0 (fun _ => 1) w (2^(2*w)) := by
  refine ⟨Or.inl rfl, ?_⟩
  intro i _ e he
  obtain ⟨u,hu,ev⟩ := member he
  obtain ⟨v,hv,eq⟩ := member ev
  rw [List.mem_singleton] at eq
  subst e
  refine ⟨Nat.le_refl _, Nat.zero_lt_one, ?_⟩
  rw [Nat.two_mul, Nat.pow_add]
  exact Port.below hv hu

theorem direct (half : K) (w : Nat) (x : Port.Store K) (h d : Nat) :
    Port.run (arithmetic half) [base half w] 0 x 1 h d 0 =
      kernel half w (fun i => x 0 h i 0) d := by
  rw [Port.newest]
  unfold Port.Row.eval
  simp only [base, ite_true, grouped, kernel]
  simp only [scale,Port.sumEdges,arithmetic,add_zero,mul_assoc]

theorem invoice (half : K) (w J : Nat) (rate : Nat → Nat) :
    Port.scans J (base half w) = J*(1+2^(2*w)) ∧ Port.price J rate (base half w) = 0 := by
  rw [Port.exact_price]
  refine ⟨?_, rfl⟩
  have count : ((base half w).edges 0).length = 2^(2*w) := by
    rw [Nat.two_mul, Nat.pow_add]
    apply length_cat
    intro u
    rw [length_cat (m := 1) (hf := fun _ => rfl), Nat.mul_one]
  change J * (1 + (0 + ((base half w).edges 0).length)) = _
  rw [count,Nat.zero_add]

#print axioms valid
#print axioms direct
#print axioms invoice

def execute (half : K) (w : Nat) (x : Nat → Nat → K) : Port.Packed K :=
  let D := 2^(2*w)
  let input : Port.Store K := fun _ h d _ => x h d
  Port.physical (arithmetic half) D [base half w] 0 (fun _ => 1) (fun _ => 1)
    (fun a => Port.pack D 1 1 (input a)) 1

theorem packed (half : K) (w : Nat) (x : Nat → Nat → K) (h d : Nat) (hd : d < 2^(2*w)) :
    Port.read (2^(2*w)) 1 1 (execute half w x) h d 0 = kernel half w (x h) d := by
  let input : Port.Store K := fun _ h d _ => x h d
  have init := Port.initial (D := 2^(2*w)) (fun _ => 1) (fun _ => 1) input
  have good : Port.Good w (2^(2*w)) [base half w] 0 (fun _ => 1) :=
    ⟨valid half w, trivial⟩
  have out := Port.packed_prefix (arithmetic half) _ good init 1 (Nat.le_refl 1) h d 0 hd Nat.zero_lt_one
  exact out.trans (direct half w input h d)

#print axioms packed
end Window


namespace Table
open Lean.Grind
variable {K : Type} [Ring K]

abbrev Grid (A : Type) := Array (Array (Nat × A))
def read (t : Grid K) (u v : Nat) : Nat × K := ((t[u]?.getD #[])[v]?).getD (0,0)
def square (n : Nat) (f : Nat → Nat → Nat × K) : Grid K :=
  Array.ofFn fun u : Fin n => Array.ofFn fun v : Fin n => f u.val v.val

theorem point {f : Nat → Nat → Nat × K} {u v n : Nat} (hu : u < n) (hv : v < n) :
    read (square n f) u v = f u v := by
  simp [read,square,hu,hv]

def update (t : Grid K) (u v : Nat) : Nat × K :=
  let a := read t (u/2) (v/2)
  (2*a.1+(u+v)%2, if u%2=1 ∧ v%2=1 then -a.2 else a.2)

def make : Nat → Grid K
  | 0 => square 1 (fun _ _ => (0,1))
  | n+1 => square (2^(n+1)) (update (make n))

theorem low (u v : Nat) : (u ^^^ v)%2 = (u+v)%2 := by
  change (u ^^^ v)%2^1 = _
  rw [Nat.xor_mod_two_pow,Nat.add_mod u v 2]
  have hu : u%2^1 = 0 ∨ u%2^1 = 1 := by omega
  have hv : v%2^1 = 0 ∨ v%2^1 = 1 := by omega
  change _ = (u%2^1+v%2^1)%2
  rcases hu with h|h <;> rcases hv with k|k <;> rw [h,k] <;> rfl

theorem half_bound {n u : Nat} (h : u < 2^(n+1)) : u/2 < 2^n := by
  rw [Nat.pow_succ] at h
  omega

theorem paired (n u v : Nat) (hu : u < 2^n) (hv : v < 2^n) :
    read (make (K := K) n) u v = (u ^^^ v, Window.sign n u v) := by
  induction n generalizing u v with
  | zero =>
    rw [make,point hu hv,Window.sign]
    have a : u = 0 := by simp at hu; exact hu
    have b : v = 0 := by simp at hv; exact hv
    subst u v
    rfl
  | succ n ih =>
    rw [make,point hu hv, update,ih _ _ (half_bound hu) (half_bound hv),Window.sign]
    have h := Nat.div_add_mod (u ^^^ v) 2
    rw [Nat.xor_div_two,low] at h
    exact congrArg (fun z => (z,_)) h

def shift (t : Grid K) (s d m : Nat) : Nat :=
  s*(read t (d/s) (m/s)).1 + (read t (d%s) (m%s)).1

theorem lookup (g d m : Nat) (hd : d < 2^(2*g)) (hm : m < 2^(2*g)) :
    shift (make (K := K) g) (2^g) d m = d ^^^ m := by
  rw [Nat.two_mul,Nat.pow_add] at hd hm
  have p : 0 < 2^g := Nat.pow_pos (by decide)
  rw [shift, paired _ _ _ ((Nat.div_lt_iff_lt_mul p).mpr hd) ((Nat.div_lt_iff_lt_mul p).mpr hm),
    paired _ _ _ (Nat.mod_lt _ p) (Nat.mod_lt _ p)]
  have h := Nat.div_add_mod (d ^^^ m) (2^g)
  rw [Nat.xor_mod_two_pow, ← Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at h
  exact h

def cells : Nat → Nat
  | 0 => 1
  | n+1 => cells n + 2^(n+1)*2^(n+1)

theorem cost (n : Nat) : 3*cells n + 1 = 4*2^(2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : 2^(n+1)*2^(n+1) = 2^(2*(n+1)) := by rw [Nat.two_mul,← Nat.pow_add]
    rw [cells,h,Nat.mul_succ 2 n,Nat.pow_add]
    omega

#print axioms paired
#print axioms lookup
#print axioms cost
end Table



namespace Rows
open Lean.Grind
variable {K : Type} [Ring K] {A : Type}

def tab (n : Nat) (f : Nat → A) := Array.ofFn (fun i : Fin n => f i.val)
def get (t : Array A) (i : Nat) (z : A) := t[i]?.getD z
theorem get_tab {i n : Nat} (f : Nat → A) (z : A) (h : i < n) :
    get (tab n f) i z = f i := by simp [tab,get,h]

abbrev Tape (A : Type) := Array A
abbrev Volume (A : Type) := Array (Array (Array (Tape A)))
abbrev Saved (A : Type) := Array (Nat × Volume A)
abbrev Child (A : Type) := Nat → Tape A → Tape A

def fetch (store : Saved K) (a h d j : Nat) : K :=
  let (v,lines) := get store a (1,#[])
  get (get (get (get lines h #[]) d #[]) (j/v) #[]) (j%v) 0

def load (H D B : Nat) (x : Tape K) : Saved K :=
  #[(1,tab H fun h => tab D fun d => tab B fun j =>
    #[get x ((h*B+j)*D+d) 0])]

def agrees (H D n : Nat) (s : Port.Shape) (y : Saved K) (x : Port.Store K) : Prop :=
  y.size = n+1 ∧ ∀ a, a ≤ n → ∀ h d j, h < H → d < D → j < s a →
    fetch y a h d j = x a h d j

def initial (B D : Nat) (x : Tape K) : Port.Store K :=
  fun _ h d j => get x ((h*B+j)*D+d) 0

theorem load_ok (H D B : Nat) (x : Tape K) :
    agrees H D 0 (fun _ => B) (load H D B x) (initial B D x) := by
  refine ⟨rfl,?_⟩
  intro a ha h d j hh hd hj
  have ha' : a = 0 := by omega
  subst a
  simp [fetch,initial,load,get,tab,hh,hd,hj,Nat.mod_one]

def sum (t : Table.Grid K) (s : Nat) (y : Saved K) (h d : Nat) :
    List (Port.Edge K) → K
  | [] => 0
  | e::es => e.coeff * fetch y e.src h (Table.shift t s d e.mask) e.rank + sum t s y h d es

theorem sum_ok {g H n h d : Nat} {s : Port.Shape} {y : Saved K} {x : Port.Store K}
    (eq : agrees H (2^(2*g)) n s y x) (half : K) (hh : h < H) (hd : d < 2^(2*g))
    (es : List (Port.Edge K)) (ok : ∀ e ∈ es, e.src ≤ n ∧ e.rank < s e.src ∧ e.mask < 2^(2*g)) :
    sum (Table.make g) (2^g) y h d es =
      Port.sumEdges (Window.arithmetic half) x h d es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b,c⟩ := ok e (by simp)
    rw [sum, Port.sumEdges,Table.lookup _ _ _ hd c,eq.2 _ a _ _ _ hh (Nat.xor_lt_two_pow hd c) b,
        ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))]
    rfl

def encode (r : Port.Row K) := tab r.size r.edges

def line (t : Table.Grid K) (s : Nat) (y : Saved K) (h d : Nat)
    (raw : Array (List (Port.Edge K))) (v b : Nat) : Tape K :=
  tab v fun j => sum t s y h d (get raw (b*v+j) [])

abbrev Record (A : Type) := Nat × Array (List (Port.Edge A))

def record (r : Port.Row K) : Record K := (r.width,encode r)

def save (call : Child K) (t : Table.Grid K) (s H D : Nat) (y : Saved K)
    (e : Record K) : Nat × Volume K :=
  let v := 2^(4*e.1)
  (v,tab H fun h => tab D fun d => tab (e.2.size/v) fun b =>
    let z := line t s y h d e.2 v b
    if e.1 = 0 then z else call e.1 z)

omit [Ring K] in
theorem size_encode (r : Port.Row K) : (encode r).size = r.size := by
  simp [encode,tab]

def Ready (g : Nat) (half : K) (call : Child K) : Prop :=
  ∀ w, w < g → (∃ j : Nat, w = 2^j) → ∀ z : Tape K, z.size = 2^(4*w) →
    ∀ i, i < 2^(4*w) → get (call w z) i 0 = Window.kernel half w (fun j => get z j 0) i

theorem advance {g H n : Nat} {s : Port.Shape} {y : Saved K} {x : Port.Store K}
    {r : Port.Row K} {call : Child K} {half : K} (ready : Ready g half call)
    (eq : agrees H (2^(2*g)) n s y x) (ok : r.Valid n s g (2^(2*g))) :
    agrees H (2^(2*g)) (n+1) (Port.put s (n+1) r.size)
      (y.push (save call (Table.make g) (2^g) H (2^(2*g)) y (record r)))
      (Port.put x (n+1) (r.eval (Window.arithmetic half) x)) := by
  refine ⟨by rw [Array.size_push,eq.1],?_⟩
  intro a ha h d j hh hd hj
  by_cases hnew : a = n+1
  · subst a
    simp only [Port.put,ite_true] at hj ⊢
    have hb : j/r.block < r.size/r.block := (Nat.div_lt_iff_lt_mul r.block_pos).mpr (by
      rw [Nat.div_mul_cancel (show r.block ∣ r.size from r.aligned)]; exact hj)
    let z := line (Table.make g) (2^g) y h d (encode r) r.block (j/r.block)
    have hz : ∀ i < r.block, get z i 0 = Port.sumEdges (Window.arithmetic half) x h d
        (r.edges (j/r.block*r.block+i)) := by
      intro i hi
      have bound := Port.block_inside r.block_pos r.aligned hj hi
      unfold z line encode
      rw [get_tab _ _ hi,get_tab _ _ bound,sum_ok eq half hh hd _ (ok.2 _ bound)]
    have hj' := Nat.mod_lt j r.block_pos
    unfold fetch
    simp only [get, Array.getElem?_push,eq.1,ite_true,Option.getD_some,save,record,size_encode]
    change get (get (get (get (tab H _) h #[]) d #[]) (j/r.block) #[]) (j%r.block) 0 = _
    rw [get_tab _ _ hh,get_tab _ _ hd]
    change get (get (tab (r.size/r.block) (fun b => if r.width = 0 then line (Table.make g) (2^g) y h d (encode r) r.block b else call r.width (line (Table.make g) (2^g) y h d (encode r) r.block b))) (j/r.block) #[]) (j%r.block) 0 = _
    rw [get_tab _ _ hb]
    by_cases plain : r.width = 0
    · rw [ite_eq_left plain, Port.Row.eval]
      simp only [ite_eq_left plain]
      have p := hz _ hj'
      rw [Nat.div_add_mod'] at p
      exact p
    · obtain ⟨lt,dy⟩ := ok.1.resolve_left plain
      rw [ite_eq_right plain, ready _ lt dy z (by simp [z,line,tab,Port.Row.block]) _ hj',
        Window.row_kernel half r plain]
      exact Window.window half (show 2*r.width ≤ 4*r.width by omega) hj' hz
  · simp only [Port.put,ite_eq_right hnew] at hj ⊢
    have v := eq.2 a (by omega) h d j hh hd hj
    simpa only [fetch,get,Array.getElem?_push,eq.1,ite_eq_right hnew] using v

#print axioms advance

def run (call : Child K) (t : Table.Grid K) (s H D : Nat) :
    List (Record K) → Saved K → Saved K
  | [], y => y
  | e::es, y => run call t s H D es (y.push (save call t s H D y e))

theorem run_ok {g H n : Nat} {s : Port.Shape} {y : Saved K} {x : Port.Store K}
    {call : Child K} {half : K} (ready : Ready g half call)
    (rs : List (Port.Row K)) (eq : agrees H (2^(2*g)) n s y x)
    (ok : Port.Good g (2^(2*g)) rs n s) :
    agrees H (2^(2*g)) (n+rs.length) (Port.finalSize rs n s)
      (run call (Table.make g) (2^g) H (2^(2*g)) (rs.map record) y)
      (Port.run (Window.arithmetic half) rs n x) := by
  induction rs generalizing n s y x with
  | nil => exact eq
  | cons r rs ih =>
    rw [List.length_cons,show n+(rs.length+1)=n+1+rs.length by omega]
    exact ih (advance ready eq ok.1) ok.2

def drain (H B D out : Nat) (y : Saved K) : Tape K :=
  tab (H*B*D) fun i => fetch y out (i/(D*B)) (i%D) ((i/D)%B)

def applyPlan (call : Child K) (g H B out : Nat) (rs : List (Record K)) (x : Tape K) : Tape K :=
  let D := 2^(2*g)
  drain H B D out (run call (Table.make g) (2^g) H D rs (load H D B x))

structure Fits (g B out : Nat) (rs : List (Port.Row K)) : Prop where
  valid : Port.Good g (2^(2*g)) rs 0 (fun _ => B)
  index : out ≤ rs.length
  back : Port.finalSize rs 0 (fun _ => B) out = B

theorem result_at (call : Child K) {half : K} {g H B out h j d : Nat} (r : Ready g half call)
    (rs : List (Port.Row K)) (fit : Fits g B out rs) (x : Tape K)
    (hh : h < H) (hj : j < B) (hd : d < 2^(2*g)) :
    get (applyPlan call g H B out (rs.map record) x) ((h*B+j)*2^(2*g)+d) 0 =
    Port.run (Window.arithmetic half) rs 0 (initial B (2^(2*g)) x) out h d j := by
  have m := run_ok r rs (load_ok H _ B x) fit.valid
  unfold applyPlan drain
  rw [get_tab _ _ (Port.below (Port.below hh hj) hd)]
  obtain ⟨e1,e2,e3⟩ := Port.decode (h := h) hj hd
  unfold Port.flat at e1 e2 e3
  rw [e1,e2,e3]
  exact m.2 out (by rw [Nat.zero_add];exact fit.index) _ _ _ hh hd (by rw [fit.back];exact hj)

theorem strip_mask (q k d v : Nat) (hd : d < 2^k) (hv : v < 2^k) :
    ((q*2^k+d) ^^^ v) = q*2^k + (d ^^^ v) := by
  have e := Nat.div_add_mod' ((q*2^k+d) ^^^ v) (2^k)
  rw [Nat.xor_mod_two_pow,Port.mod_at _ hd,Nat.mod_eq_of_lt hv,
      ← Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib,Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow,Port.div_at _ hd,Nat.div_eq_of_lt hv,Nat.xor_zero] at e
  exact e.symm

theorem fibre (half : K) (g q d : Nat) (x : Nat → K) (hd : d < 2^(2*g)) :
    Window.kernel half g (fun i => x (q*2^(2*g)+i)) d =
      Window.kernel half g x (q*2^(2*g)+d) := by
  unfold Window.kernel
  refine congrArg _ (Window.sum_congr fun u hu => Window.sum_congr fun v hv => ?_)
  have fit : v*2^g+u < 2^(2*g) := by
    rw [Nat.two_mul,Nat.pow_add]
    exact Port.below hv hu
  rw [strip_mask _ _ _ _ hd fit]

#print axioms run_ok
#print axioms result_at
#print axioms fibre
end Rows


namespace Graph.Signed
open Lean.Grind Lean.Grind.Semiring

variable {K : Type} [CommRing K] {L : Layout} {w g k : Nat}
structure Keys (L : Layout) (w : Nat) where
  bank : Nat → Layout
  perm : ∀ i, Key.Perm L (bank i)

namespace Keys
variable (D : Keys L w)

def addRow (L : Layout) (a b : Nat) : Port.Row K where
  width := 0
  size := L.size
  edges j := [⟨a,j,1,0⟩,⟨b,j,1,0⟩]
  positive := L.positive
  aligned := Nat.one_dvd _

def emit (i n : Nat) (a : Nat) (c : Bool) : List (Port.Row K) :=
  if h : 2^(4*w) ∣ (D.bank i).size then
    [Key.move (D.bank i) _ (D.perm i).into i w a c,
     ⟨w,(D.bank i).size,fun r => [⟨n+1,r,1,0⟩],(D.bank i).positive,h⟩,
     Key.move L _ (D.perm i).back i w (n+2) c]
  else []

theorem emit_eq (i n a : Nat) (c : Bool) (h : Key.Aligned (D.bank i) i w) :
    D.emit (K:=K) i n a c = Key.rows (D.perm i) h a n c := by
  rw [emit,dite_eq_left h.blocks]; rfl

def compile : Expr K → Nat → Nat → List (Port.Row K)
  | .raw t, _, a => [L.row a t]
  | .key i c, n, a => D.emit i n a c
  | .seq l r, n, a =>
      let rs := compile r n a
      rs ++ compile l (n+rs.length) (n+rs.length)
  | .plus l r, n, a =>
      let ls := compile l n a
      let b := n+ls.length
      let rs := compile r b a
      ls ++ rs ++ [addRow L b (b+rs.length)]

def Ready (g k : Nat) : Expr K → Prop
  | .raw t => L.Fits k t
  | .key i _ => Key.Aligned (D.bank i) i w ∧ w < g ∧ (∃ j : Nat, w = 2^j)
  | .seq l r | .plus l r => Ready g k l ∧ Ready g k r

def Legal (L : Layout) (g k : Nat) : List (Port.Row K) → Nat → Prop
  | [], _ => True
  | r::rs, n => r.size = L.size ∧ r.Valid n (fun _ => L.size) g (2^k) ∧ Legal L g k rs (n+1)

omit [CommRing K] in
theorem cat {rs ss : List (Port.Row K)} {n : Nat} (a : Legal L g k rs n)
    (b : Legal L g k ss (n+rs.length)) : Legal L g k (rs++ss) n := by
  induction rs generalizing n with
  | nil => exact b
  | cons r rs ih =>
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm n] at b
    exact ⟨a.1,a.2.1,ih a.2.2 b⟩

omit [CommRing K] in
theorem shape (L : Layout) (n : Nat) :
    Port.put (fun _ => L.size) n L.size = (fun _ => L.size) := by
  funext j; simp [Port.put]

omit [CommRing K] in
theorem good {rs : List (Port.Row K)} {n : Nat} (a : Legal L g k rs n) :
    Port.Good g (2^k) rs n (fun _ => L.size) ∧
    Port.finalSize rs n (fun _ => L.size) = (fun _ => L.size) := by
  induction rs generalizing n with
  | nil => exact ⟨trivial,rfl⟩
  | cons r rs ih =>
    obtain ⟨h,v,u⟩ := a
    rw [Port.Good,Port.finalSize,h,shape]
    exact ⟨⟨v,(ih u).1⟩,(ih u).2⟩

theorem plus_valid {a b n : Nat} (ha : a ≤ n) (hb : b ≤ n) :
    (addRow (K:=K) L a b).Valid n (fun _ => L.size) g (2^k) := by
  refine ⟨.inl rfl,?_⟩
  intro j hj e he
  simp [addRow] at he
  rcases he with rfl | rfl
  · exact ⟨ha,hj,Nat.pow_pos (by decide)⟩
  · exact ⟨hb,hj,Nat.pow_pos (by decide)⟩

theorem legal {e : Expr K} (h : D.Ready g k e) {n a : Nat} (ha : a ≤ n) :
    Legal L g k (D.compile e n a) n := by
  induction e generalizing n a with
  | raw t => exact ⟨rfl,L.valid h ha rfl _,trivial⟩
  | key i c =>
    obtain ⟨p,hg,hw⟩ := h
    rw [compile,emit_eq D _ _ _ _ p]
    have same := (D.perm i).same
    refine ⟨same,Key.move_valid ha rfl _ _ _ _ _ _,same,
      Key.valid p _ _ _ _ (Nat.le_refl _) hg hw same.symm,rfl,
      Key.move_valid (Nat.le_refl _) same.symm _ _ _ _ _ _,trivial⟩
  | seq l r ih jh =>
    rw [compile]
    exact cat (jh h.2 ha) (ih h.1 (Nat.le_refl _))
  | plus l r ih jh =>
    rw [compile]
    apply cat (cat (ih h.1 ha) (jh h.2 (Nat.le_trans ha (Nat.le_add_right ..))))
    rw [List.length_append,← Nat.add_assoc]
    exact ⟨rfl,plus_valid (Nat.le_add_right ..) (Nat.le_refl _),trivial⟩

theorem sum_read {a b n : Nat} (c : K) {x : Port.Store K}
    {f u : Nat → Index Data → K} (fa : L.Reads k x a f) (fb : L.Reads k x b u) :
    L.Reads k (Port.run (Window.arithmetic c) [addRow L a b] n x) (n+1)
      (fun h z => f h z + u h z) := by
  intro h d j hd hj
  rw [Port.newest]
  simp only [addRow,Port.Row.eval,ite_true,Port.sumEdges,Window.arithmetic,Nat.xor_zero,
    one_mul,add_zero,fa h d j hd hj,fb h d j hd hj]

theorem preserve {a n : Nat} (ha : a ≤ n) {c : K} {x : Port.Store K}
    {f : Nat → Index Data → K} (u : L.Reads k x a f) (rs : List (Port.Row K)) :
    L.Reads k (Port.run (Window.arithmetic c) rs n x) a f := by
  intro h d j hd hj
  rw [Port.old _ _ _ _ _ ha,u h d j hd hj]

theorem correct {e : Expr K} (h : D.Ready g k e) {n a : Nat} (ha : a ≤ n)
    (c : K) {x : Port.Store K} {f : Nat → Index Data → K} (u : L.Reads k x a f) :
    L.Reads k (Port.run (Window.arithmetic c) (D.compile e n a) n x)
      (n+(D.compile e n a).length) (fun j => (Expr.value (Key.prep w c) e).app (f j)) := by
  induction e generalizing a n x f with
  | raw t =>
    intro z d i hd hi
    rw [compile,List.length_singleton,Port.newest]
    exact L.evaluate h c u _ _ _ hd hi
  | key i q =>
    obtain ⟨p,_,⟨j,rfl⟩⟩ := h
    rw [compile,emit_eq D _ _ _ _ p]
    exact Key.stage (D.perm i) p (Nat.ne_of_gt (Nat.pow_pos (by decide))) _ _ _ _ _ u
  | seq l r ih jh =>
    rw [compile]
    rw [Port.run_append,List.length_append,← Nat.add_assoc]
    exact ih h.1 (Nat.le_refl _) (jh h.2 ha u)
  | plus l r ih jh =>
    rw [compile]
    rw [Port.run_append,Port.run_append,List.length_append,List.length_append,
      ← Nat.add_assoc,← Nat.add_assoc]
    have hl := ih h.1 ha u
    have hr := jh h.2 (Nat.le_trans ha (Nat.le_add_right n (D.compile l n a).length))
      (preserve (c:=c) ha u (D.compile l n a))
    rw [List.length_append,← Nat.add_assoc]
    exact sum_read c (preserve (Nat.le_refl _) hl _) hr

#print axioms legal
#print axioms correct
end Keys
end Graph.Signed

namespace Graph.Signed.Keys
open Lean.Grind Lean.Grind.Semiring
variable {K : Type} [CommRing K] {L : Layout} {w g k : Nat} (D : Keys L w)

omit [CommRing K] in
theorem append_bill (f : Port.Row K → Nat) (r s : List (Port.Row K)) :
    Port.bill f (r++s) = Port.bill f r + Port.bill f s := by
  induction r with
  | nil => simp [Port.bill]
  | cons x r ih => rw [List.cons_append,Port.bill,Port.bill,ih,Nat.add_assoc]

def scans : Expr K → Nat
  | .raw t => 1+t.length
  | .key _ _ => 6
  | .seq l r => scans l + scans r
  | .plus l r => scans l + scans r + 3

theorem invoice {e : Expr K} (h : D.Ready g k e)
    (n a J : Nat) (rate : Nat → Nat) :
    Port.bill (Port.price J rate) (D.compile e n a) = e.calls*(J*L.size*rate w) ∧
    Port.bill (Port.scans J) (D.compile e n a) = scans e*(J*L.size) := by
  induction e generalizing n a with
  | raw t =>
    simp only [compile,Port.bill,(L.price a t J rate).1,(L.price a t J rate).2,Expr.calls,scans]
    simp [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc]
  | key i c =>
    obtain ⟨p,_,⟨j,rfl⟩⟩ := h
    have hw := Nat.ne_of_gt (Nat.pow_pos (n:=j) (by decide : 0 < 2))
    obtain ⟨q,r⟩ := Key.bill (K:=K) (D.perm i) p hw a n J c rate
    rw [compile,D.emit_eq _ _ _ _ p,q,r,Expr.calls,scans,Nat.one_mul,Nat.mul_add]
    omega
  | seq l r ih jh =>
    obtain ⟨a₁,a₂⟩ := jh h.2 n a
    obtain ⟨b₁,b₂⟩ := ih h.1 (n+(D.compile r n a).length) (n+(D.compile r n a).length)
    rw [compile,append_bill,append_bill,a₁,a₂,b₁,b₂,Expr.calls,scans,Nat.add_mul,Nat.add_mul]
    omega
  | plus l r ih jh =>
    obtain ⟨a₁,a₂⟩ := ih h.1 n a
    obtain ⟨b₁,b₂⟩ := jh h.2 (n+(D.compile l n a).length) a
    rw [compile,append_bill,append_bill,append_bill,append_bill,a₁,a₂,b₁,b₂,Expr.calls,scans]
    simp only [Port.bill,Port.price,addRow,Port.scans,Port.Row.count,List.length_cons,
      List.length_nil,Port.total_const,ite_true,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one]
    omega

def vector (L : Layout) (g : Nat) (x : Rows.Tape K) (h : Nat) (z : Index Data) :=
  Rows.get x ((h*L.size + (L.rank (index z)).val)*2^(2*g)+z.2.2.2) 0

theorem fits {e : Expr K} (h : D.Ready g (2*g) e) :
    Rows.Fits g L.size (D.compile e 0 0).length (D.compile e 0 0) := by
  obtain ⟨u,v⟩ := good (D.legal h (Nat.le_refl 0))
  exact ⟨u,Nat.le_refl _,by rw [v]⟩

theorem array_read {e : Expr K} (h : D.Ready g (2*g) e)
    (rank : ∀ i, i < L.size → (L.rank (L.read i)).val = i)
    (t : K) (call : Rows.Child K) (ready : Rows.Ready g t call)
    (x : Rows.Tape K) (H z d j : Nat) (hz : z < H) (hd : d < 2^(2*g)) (hj : j < L.size) :
    let rs := D.compile e 0 0
    Rows.get (Rows.applyPlan call g H L.size rs.length (rs.map Rows.record) x)
      ((z*L.size+j)*2^(2*g)+d) 0 =
      (Expr.value (Key.prep w t) e).app (vector L g x z) (bundle (L.read j) d) := by
  have u : L.Reads (2*g) (Rows.initial L.size (2^(2*g)) x) 0 (vector L g x) := by
    intro b m i _ hi
    change Rows.get x ((b*L.size+i)*2^(2*g)+m) 0 =
      Rows.get x ((b*L.size+(L.rank (L.read i)).val)*2^(2*g)+m) 0
    rw [rank i hi]
  have q := D.correct h (Nat.le_refl 0) t u z d j hd hj
  rw [Nat.zero_add] at q
  exact (Rows.result_at call ready _ (D.fits h) x hz hj hd).trans q

theorem price_338 (R S : Nat → Nat → Table K) (J : Nat) (rate : Nat → Nat)
    (u : D.Ready g k (Expr.program 16 .forward R))
    (v : D.Ready g k (Expr.program 16 .decoder S)) :
    Port.bill (Port.price J rate) (D.compile (Expr.program 16 .forward R) 0 0) +
    Port.bill (Port.price J rate) (D.compile (Expr.program 16 .decoder S) 0 0) =
      338*(J*L.size*rate w) := by
  rw [(D.invoice u 0 0 J rate).1,(D.invoice v 0 0 J rate).1,(Expr.price R).1,(Expr.price S).2,
    ← Nat.add_mul]

#print axioms array_read
#print axioms price_338
end Graph.Signed.Keys

namespace Graph.Signed
open Lean.Grind Lean.Grind.Semiring Graph.Paths

variable {K : Type} [CommRing K] {m : Nat}

def strip (e : Line K) : Atom K :=
  let z := fun x => ((fun _ _ => false),(fun _ => false),x)
  ⟨fun x => (e.src (z x)).2.2,fun x => e.c (z x),fun x => e.mask (z x)⟩

def Free (t : Table K) : Prop := ∀ e ∈ t, lift (strip e) = e

theorem free_times {t u : Table K} (a : Free t) (b : Free u) : Free (times t u) := by
  intro e he
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  rw [← a _ hp,← b _ hq]
  rfl

theorem free_prep (i w : Nat) (t : K) (c : Bool) : Free (Key.prep w t i c) := by
  have pureDiag : Free (pure (Key.diagonal (K:=K) i w c)) := by
    intro e he; rw [pure,List.mem_singleton] at he; subst e; rfl
  have cat {f : Nat → Table K} (a : ∀ j, Free (f j)) (n : Nat) : Free (Key.cat f n) := by
    induction n with
    | zero => intro e he; contradiction
    | succ n ih =>
      intro e he
      rw [Key.cat,List.mem_append] at he
      exact he.elim (ih e) (a n e)
  refine free_times pureDiag (free_times ?_ pureDiag)
  unfold Key.kernel
  apply cat
  intro u
  apply cat
  intro v e he
  rw [pure,List.mem_singleton] at he; subst e; rfl

omit [CommRing K] in
theorem free_map {t : Table K} (a : Free t) : (t.map strip).map lift = t := by
  rw [List.map_map]
  induction t with
  | nil => rfl
  | cons p t ih =>
    rw [List.map_cons,ih (fun q h => a q (List.mem_cons_of_mem _ h))]
    exact congrArg (fun v => v::t) (a p (List.mem_cons_self ..))

theorem free_weight {t : Table K} (a : Free t) : weight (t.map strip) = run t := by
  rw [← payload,free_map a]

def dress (t : Table K) (e : Move K m) : Move K m :=
  ⟨e.src,e.dst,(times t (times (e.weight.map lift) t)).map strip⟩

theorem dress_run {t : Table K} (a : Free t) (e : Move K m) :
    run (stepTable (dress t e)) = run t * (run (stepTable e) * run t) := by
  have h : Free (e.weight.map lift) := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    rfl
  have co := (bare .forward (t.map strip)).middle (stepPos e)
  rw [free_weight a] at co
  rw [steps,steps]
  change pair g (stepPos e) * weight ((times t (times (e.weight.map lift) t)).map strip) =
    run t * (pair g (stepPos e) * weight e.weight * run t)
  rw [free_weight (free_times a (free_times h a)),times_run,times_run,payload,
    mul_assoc _ (weight _),← mul_assoc (run t) (pair g (stepPos e)),co,mul_assoc]

inductive Family (K : Type) (m : Nat) where
  | raw (es : List (Move K m))
  | join (l r : Family K m)
  | prep (i : Nat) (c : Bool) (e : Family K m)

namespace Family

def code : Family K m → Expr K
  | .raw es => .raw (es.flatMap stepTable)
  | .join l r => .plus (code l) (code r)
  | .prep i c e => Expr.surround i c (code e)

def edges (w : Nat) (t : K) : Family K m → List (Move K m)
  | .raw es => es
  | .join l r => edges w t l ++ edges w t r
  | .prep i c e => (edges w t e).map (dress (Key.prep w t i c))

theorem around {t : Table K} (a : Free t) (es : List (Move K m)) :
    run ((es.map (dress t)).flatMap stepTable) =
      run t * (run (es.flatMap stepTable) * run t) := by
  induction es with
  | nil => simp only [List.map_nil,List.flatMap_nil,run,total,zero_mul,mul_zero]
  | cons e es ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,append,append,
      dress_run a,ih,right_distrib,left_distrib]

theorem same (w : Nat) (t : K) (e : Family K m) :
    Expr.value (Key.prep w t) e.code = run ((e.edges w t).flatMap stepTable) := by
  induction e with
  | raw => rfl
  | join l r ih jh =>
    rw [code,Expr.value,ih,jh,edges,List.flatMap_append,append]
  | prep i c e ih =>
    rw [edges,around (free_prep i w t c),← ih]; rfl

def sum : List (Family K m) → Family K m
  | [] => .raw []
  | e::es => .join e (sum es)

theorem sum_code (es : List (Family K m)) : (sum es).code = Expr.sum (es.map code) := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [sum,code,ih]; rfl

def group (p i : Nat) (R : Nat → Nat → List (Move K m)) : Family K m :=
  .prep i (i == 0) (sum ((List.range (p-i)).map fun k =>
    .prep (i+1+k) true (.raw (R i (i+1+k)))))

def sweep (p : Nat) (s : Mode) (R : Nat → Nat → List (Move K m)) : Family K m :=
  match s with
  | .forward => sum ((List.range p).map fun i => group p i R)
  | .decoder => group p 0 R

theorem group_code (p i : Nat) (R : Nat → Nat → List (Move K m)) :
    (group p i R).code = Expr.group p i (fun a b => (R a b).flatMap stepTable) := by
  rw [group,code,sum_code,List.map_map]
  rfl

theorem sweep_code (p : Nat) (s : Mode) (R : Nat → Nat → List (Move K m)) :
    (sweep p s R).code = Expr.program p s (fun a b => (R a b).flatMap stepTable) := by
  cases s with
  | decoder => exact group_code p 0 R
  | forward =>
    rw [sweep,sum_code,List.map_map,Expr.program]
    simp only [Function.comp_def,group_code]

end Family

structure Shared (K : Type) (m : Nat) where
  depth : Nat
  first : List (Pin K m)
  links : Nat → Family K m
  last : List (Pin K m)

namespace Shared
variable (P : Shared K m) {L : Layout} {w g₀ : Nat}
def plan (w : Nat) (t : K) : Plan K m :=
  ⟨P.depth,P.first,fun i => (P.links i).edges w t,P.last⟩

theorem join (w : Nat) (t : K) (i : Nat) :
    Expr.value (Key.prep w t) (P.links i).code = Xk g (P.plan w t).es i :=
  ((P.links i).same w t).trans ((P.plan w t).link_eq i)

theorem emitted (D : Keys L w) (i : Nat)
    (h : D.Ready g₀ (2*g₀) (P.links i).code)
    (rank : ∀ j, j < L.size → (L.rank (L.read j)).val = j)
    (t : K) (call : Rows.Child K) (ready : Rows.Ready g₀ t call)
    (x : Rows.Tape K) (H z d j : Nat) (hz : z < H) (hd : d < 2^(2*g₀)) (hj : j < L.size) :
    let rs := D.compile (P.links i).code 0 0
    Rows.get (Rows.applyPlan call g₀ H L.size rs.length (rs.map Rows.record) x)
      ((z*L.size+j)*2^(2*g₀)+d) 0 =
      (Xk g (P.plan w t).es i).app (Keys.vector L g₀ x z) (bundle (L.read j) d) := by
  rw [← P.join]
  exact D.array_read h rank t call ready x H z d j hz hd hj

theorem retained (w : Nat) (t : K) (ht : t+t=1) {q : V m → Nat}
    (h : (P.plan w t).Check q) (s : Mode) (j : Nat) :
    let Q := P.plan w t
    let out := Slices.bracket (run (Q.init s)) (fun i => Expr.value (Key.prep w t) (P.links i).code)
      Q.depth (run (Q.exit s)) (Slices.pulse j 1)
    (∀ i, i < j → out (Q.depth+i) = 0) ∧
    normalize (Op.scalar t) (Q.depth+1) (out (Q.depth+j)) =
      total (result (b s)) (complete Q.us Q.es Q.depth Q.vs) := by
  dsimp only
  rw [Plan.init_eq,Plan.exit_eq,funext (P.join w t)]
  exact (P.plan w t).retained h s t ht j

#print axioms emitted
#print axioms retained
end Shared
end Graph.Signed
end


section
namespace Graph.Signed


structure Codec (X : Type) where
  size : Nat
  pos : 0 < size
  ok : X → Prop
  read : Nat → X
  rank : X → Fin size
  valid : ∀ i, i < size → ok (read i)
  read_rank : ∀ x, ok x → read (rank x).val = x
  rank_read : ∀ i, i < size → (rank (read i)).val = i

namespace Codec
variable {X Y : Type}
def pair (p : Codec X) (q : Codec Y) : Codec (X × Y) where
  size := p.size*q.size
  pos := Nat.mul_pos p.pos q.pos
  ok z := p.ok z.1 ∧ q.ok z.2
  read i := (p.read (i/q.size),q.read (i%q.size))
  rank z := ⟨(p.rank z.1).val*q.size+(q.rank z.2).val,
    Port.below (p.rank z.1).isLt (q.rank z.2).isLt⟩
  valid i h := ⟨p.valid _ ((Nat.div_lt_iff_lt_mul q.pos).mpr h),q.valid _ (Nat.mod_lt _ q.pos)⟩
  read_rank z hz := by
    rw [Port.div_at _ (q.rank _).isLt,Port.mod_at _ (q.rank _).isLt,p.read_rank _ hz.1,q.read_rank _ hz.2]
  rank_read i hi := by
    dsimp only
    rw [p.rank_read _ ((Nat.div_lt_iff_lt_mul q.pos).mpr hi),q.rank_read _ (Nat.mod_lt _ q.pos),
      Nat.div_add_mod']

def bit : Codec Bool where
  size := 2
  pos := by decide
  ok _ := True
  read n := n == 1
  rank b := if b then 1 else 0
  valid _ _ := trivial
  read_rank b _ := by cases b <;> rfl
  rank_read n h := by
    have c : n = 0 ∨ n = 1 := by omega
    rcases c with rfl|rfl <;> rfl

def nat (b : Nat) (hb : 0 < b) : Codec Nat where
  size := b
  pos := hb
  ok n := n < b
  read n := n
  rank n := ⟨n%b,Nat.mod_lt _ hb⟩
  valid _ h := h
  read_rank _ h := Nat.mod_eq_of_lt h
  rank_read _ h := Nat.mod_eq_of_lt h

def empty (z : X) : Codec (Nat → X) where
  size := 1
  pos := Nat.zero_lt_one
  ok f := f = fun _ => z
  read _ _ := z
  rank _ := 0
  valid _ _ := rfl
  read_rank _ h := h.symm
  rank_read i hi := by show 0 = i; omega

def cons (a : X) (f : Nat → X) : Nat → X
  | 0 => a
  | i+1 => f i

def tail (f : Nat → X) := fun i => f (i+1)

def more (p : Codec (Nat → X)) (q : Codec X) : Codec (Nat → X) where
  size := p.size*q.size
  pos := Nat.mul_pos p.pos q.pos
  ok f := p.ok (tail f) ∧ q.ok (f 0)
  read i := cons (q.read (i%q.size)) (p.read (i/q.size))
  rank f := (pair p q).rank (tail f,f 0)
  valid i h := (pair p q).valid i h
  read_rank f hf := by
    simp only [pair,Port.mod_at _ (q.rank _).isLt,Port.div_at _ (q.rank _).isLt]
    rw [p.read_rank _ hf.1,q.read_rank _ hf.2]
    funext j
    cases j <;> rfl
  rank_read i hi := (pair p q).rank_read i hi

def bank (q : Codec X) (z : X) : Nat → Codec (Nat → X)
  | 0 => empty z
  | n+1 => more (bank q z n) q

def Bounded (q : Codec X) (z : X) (n : Nat) (f : Nat → X) : Prop :=
  (∀ i, i < n → q.ok (f i)) ∧ ∀ i, n ≤ i → f i = z

theorem bank_ok (q : Codec X) (z : X) (n : Nat) (f : Nat → X) :
    (bank q z n).ok f ↔ Bounded q z n f := by
  induction n generalizing f with
  | zero =>
    change (f = fun _ => z) ↔ _
    constructor
    · rintro rfl; exact ⟨fun i h => by omega,fun _ _ => rfl⟩
    · intro h; exact funext fun i => h.2 i (Nat.zero_le _)
  | succ n ih =>
    change ((bank q z n).ok (tail f) ∧ q.ok (f 0)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h,h0⟩
      constructor
      · intro i hi
        cases i with
        | zero => exact h0
        | succ i => exact h.1 i (by omega)
      · intro i hi
        cases i with
        | zero => omega
        | succ i => exact h.2 i (by omega)
    · intro h
      exact ⟨⟨fun i hi => h.1 (i+1) (by omega),fun i hi => h.2 (i+1) (by omega)⟩,
        h.1 0 (by omega)⟩

theorem bank_size (q : Codec X) (z : X) (n : Nat) :
    (bank q z n).size = q.size^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (bank q z n).size*q.size = _
    rw [ih,Nat.pow_succ]

def word (m : Nat) := bank bit false m
theorem word_ok (m : Nat) (x : Bits.Word) : (word m).ok x ↔ ∀ i, m ≤ i → x i = false := by
  rw [word,bank_ok]
  exact ⟨fun h => h.2,fun h => ⟨fun _ _ => trivial,h⟩⟩

theorem flip_ok {m j : Nat} {x : Bits.Word} (hx : (word m).ok x) (hj : j < m) :
    (word m).ok (Bits.flip x j) := by
  rw [word_ok] at *
  intro i hi
  simp [Bits.flip,show i ≠ j by omega,hx _ hi]

def layout (C : Codec Control) : Layout := ⟨C.size,C.pos,C.read,C.rank⟩

def marks (H m : Nat) := bank (word m) (fun _ => false) H
def key (w : Nat) := nat (2^(4*w)) (Nat.pow_pos (by decide))
def regs (R w : Nat) := bank (key w) 0 R
def all (H m R w : Nat) := pair (marks H m) (pair (word H) (regs R w))

theorem all_size (H m R w : Nat) :
    (all H m R w).size = (2^m)^H*(2^H*(2^(4*w))^R) := by
  change (marks H m).size * ((word H).size * (regs R w).size) = _
  simp only [marks,regs,word,bank_size]
  rfl

theorem mark_ok {H m : Nat} (v : V m) (h : v.1 < H)
    {x : Nat → Bits.Word} (u : (marks H m).ok x) :
    (marks H m).ok (mark v x) := by
  rw [marks,bank_ok] at u ⊢
  constructor
  · intro i hi
    simp only [mark]
    split
    · exact flip_ok (u.1 i hi) v.2.isLt
    · exact u.1 i hi
  · intro i hi
    simp [mark,show i ≠ v.1 by omega,u.2 _ hi]

#print axioms bank_ok
#print axioms mark_ok
end Codec
end Graph.Signed

namespace OccupiedCube.Dense
open Graph.Signed Parity Price Substitute Spectators Copies
variable {X Y : Type}

def via (p : Codec X) (get : X → Y) (put : Y → X) (h : ∀ x, p.ok x → put (get x) = x) :
    Codec Y where
  size := p.size
  pos := p.pos
  ok y := p.ok (put y) ∧ get (put y) = y
  rank y := p.rank (put y)
  read i := get (p.read i)
  valid i hi := by rw [h _ (p.valid i hi)]; exact ⟨p.valid i hi,rfl⟩
  read_rank y hy := by rw [p.read_rank _ hy.1,hy.2]
  rank_read i hi := by rw [h _ (p.valid i hi),p.rank_read _ hi]

def blank : Word := fun _ => false

def ctrl (n : Nat) : Codec Word :=
  via (Codec.word (m n-1)) (Codec.cons false) Codec.tail fun _ _ => rfl

def aux (n : Nat) : Codec Collector.XBank := Codec.bank (ctrl n) blank (m n)

def cell (n : Nat) : Codec Local := Codec.pair (Codec.word (helpers n)) (Codec.word (Q n^7))

def banks (n : Nat) := Codec.bank (cell n) (blank,blank) (m n)

def tag (n : Nat) := Codec.nat (volume (m n-1)) (by rw [tag_eq]; exact Nat.pow_pos (by decide))

def slice (n : Nat) : Codec Slice :=
  via ((tag n).pair ((aux n).pair (banks n))) (fun r => ⟨r.1,r.2.1,r.2.2⟩)
    (fun r => (r.rank,r.aux,r.banks)) (fun _ _ => rfl)

def chart (n : Nat) := (slice n).pair (Codec.word n)

theorem word_size (n : Nat) : (Codec.word n).size = 2^n :=
  Codec.bank_size Codec.bit false n

theorem slice_size (n : Nat) : (slice n).size = 2^bits n := by
  change volume (m n-1) * ((aux n).size * (banks n).size) = _
  rw [aux,banks,Codec.bank_size,Codec.bank_size]
  change volume _ * ((Codec.word (m n-1)).size ^ m n *
    ((Codec.word (helpers n)).size * (Codec.word (Q n^7)).size)^m n) = _
  rw [tag_eq,word_size,word_size,word_size,← Nat.pow_add,← Nat.pow_mul,← Nat.pow_mul,
    ← Nat.pow_add,← Nat.pow_add,split_bits,controlSize,helperSize,rowSize,Nat.add_mul]
  congr 1; ac_rfl

theorem chart_size (n : Nat) : (chart n).size = 2^(bits n+n) := by
  change (slice n).size * (Codec.word n).size = _
  rw [slice_size,word_size,Nat.pow_add]

theorem slice_ok (n : Nat) (r : Slice) : (slice n).ok r ↔
    r.rank < volume (m n-1) ∧ (aux n).ok r.aux ∧ (banks n).ok r.banks :=
  ⟨fun h => h.1,fun h => ⟨h,rfl⟩⟩

theorem ctrl_ok (n : Nat) (w : Word) : (ctrl n).ok w ↔ w 0 = false ∧ ∀ b, m n ≤ b → w b = false := by
  change ((Codec.word (m n-1)).ok (Codec.tail w) ∧ Codec.cons false (Codec.tail w) = w) ↔ _
  rw [Codec.word_ok]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨(congrFun k 0).symm,?_⟩
    intro b hb
    cases b with
    | zero => have := mpos n;omega
    | succ b => exact h b (by omega)
  · rintro ⟨h,k⟩
    refine ⟨fun i hi => k (i+1) (by omega),?_⟩
    funext i; cases i with
    | zero => exact h.symm
    | succ => rfl


#print axioms chart_size
end OccupiedCube.Dense

namespace OccupiedCube.Dense
open Graph.Signed Parity Price Substitute Spectators Copies Triangle Lean.Grind Lean.Grind.Semiring
variable {X K : Type} [Ring K] (a : Codec X) (n : Nat)

def flat := a.pair (Codec.word n)
def source (i j : Nat) :=
  let r := (flat a n).read i
  ((flat a n).rank (r.1,toggle r.2 j)).val

theorem reread (i j : Nat) (hi : i < (flat a n).size) (hj : j < n) :
    let r := (flat a n).read i
    (flat a n).read (source a n i j) = (r.1,toggle r.2 j) := by
  have h := (flat a n).valid i hi
  exact (flat a n).read_rank _ ⟨h.1,Codec.flip_ok h.2 hj⟩

def edge (i j : Nat) : Port.Edge K := ⟨0,source a n i j,1,0⟩
def row : Port.Row K where
  width := 0
  size := (flat a n).size
  edges i := (List.range n).map (edge a n i)
  positive := (flat a n).pos
  aligned := Nat.one_dvd _

def direct (k : Nat) : Port.Box K k (flat a n).size where
  rows := [row a n]
  good := by
    refine ⟨⟨Or.inl rfl,?_⟩,trivial⟩
    intro i _ v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨Nat.le_refl _,((flat a n).rank _).isLt,Nat.pow_pos (by decide)⟩
  square := rfl

theorem invoice (k : Nat) :
    (direct (K:=K) a n k).fee = (flat a n).size * (n+1) := by
  simp only [Port.Box.fee,direct,Port.bill,Port.scans,Port.Row.count,row,List.length_map,
    List.length_range,Port.total_const,Nat.one_mul,Nat.zero_add,Nat.mul_succ,Nat.add_comm]

theorem eval (k : Nat) (c : K) (y : Port.Bank K) (p d i : Nat) :
    (direct a n k).eval c y p d i =
      sum (fun j => y p d (source a n i j)) n := by
  let v := fun j => edge (K:=K) a n i j
  let f := fun j => y p d (source a n i j)
  have go (l : Nat) (xs : List (Port.Edge K)) :
      Port.sumEdges (Window.arithmetic c) (fun _ => y) p d ((List.range l).map v ++ xs) =
      sum f l + Port.sumEdges (Window.arithmetic c) (fun _ => y) p d xs := by
    induction l generalizing xs with
    | zero => exact (AddCommMonoid.zero_add _).symm
    | succ l ih =>
      rw [List.range_succ,List.map_append,List.append_assoc,ih,sum,add_assoc]
      change _ + (1 * y p (d ^^^ 0) _ + _) = _
      rw [Nat.xor_zero,one_mul]; rfl
  have h := go n []
  rw [List.append_nil,Port.sumEdges,show (Window.arithmetic c).zero = 0 from rfl,add_zero] at h
  exact h

def pull (a : Codec X) (y : Nat → K) (x : X) := y (a.rank x).val

#print axioms invoice
end OccupiedCube.Dense

namespace OccupiedCube.Dense
open Graph.Signed Parity Geometry Collector Lenses Price Substitute Copies

def rect (h k d : Nat) (x : XBank) :=
  ∀ i j, ¬ (i < h ∧ d ≤ j ∧ j-d < k) → x i j = false

def unfoldBits (k d : Nat) := inject k d (fun _ => blank)

variable {h k d : Nat} {x : XBank} {w : Word}

theorem unpack_ok (u : (Codec.word (h*k)).ok w) : rect h k d (unfoldBits k d w) := by
  intro i j bad
  unfold unfoldBits inject
  split
  next a =>
    have ht : h ≤ i := by omega
    exact (Codec.word_ok _ _).mp u _ (Nat.le_trans (Nat.mul_le_mul_right _ ht)
      (by rw [pack,Nat.mul_comm i];omega))
  · rfl

theorem pack_ok (u : rect h k d x) : (Codec.word (h*k)).ok (extract k d x) := by
  apply (Codec.word_ok _ _).mpr
  intro i hi
  apply u
  intro bad
  have p : 0 < k := by omega
  exact Nat.not_lt.mpr hi ((Nat.div_lt_iff_lt_mul p).mp bad.1)

theorem readback (u : rect h k d x) : unfoldBits k d (extract k d x) = x := by
  funext a b
  unfold unfoldBits inject
  split
  next r =>
    rw [extract,(Rows.unpack k _ a r.2).1,(Rows.unpack k _ a r.2).2,Nat.sub_add_cancel r.1]
  next r => exact (u a b (fun c => r c.2)).symm

theorem writeback (u : (Codec.word (h*k)).ok w) : extract k d (unfoldBits k d w) = w := by
  funext i
  by_cases p : 0 < k
  · have l := Nat.mod_lt i p
    simp only [extract,unfoldBits,inject,Nat.add_sub_cancel,pack,Nat.mod_add_div,
      ite_eq_left (show d ≤ i%k + d ∧ i%k < k by omega)]
  · have e : k = 0 := by omega
    subst k
    simp [extract,unfoldBits,inject,blank,(Codec.word_ok _ _).mp u i (by simp)]

theorem aux_rect (n : Nat) (x : XBank) :
    (aux n).ok x ↔ rect (m n) (m n-1) 1 x := by
  rw [aux,Codec.bank_ok]
  constructor
  · rintro ⟨a,b⟩ i j bad
    by_cases h : i < m n
    · have u := (ctrl_ok n _).mp (a i h)
      by_cases e : j=0
      · subst j;exact u.1
      exact u.2 j (by omega)
    · rw [b i (by omega)];rfl
  · intro u
    exact ⟨fun i _ => (ctrl_ok _ _).mpr ⟨u i 0 (by omega),fun j h => u i j (by omega)⟩,
      fun i h => funext (fun j => u i j (by omega))⟩

theorem cells_rect (n : Nat) (v : Nat → Local) : (banks n).ok v ↔
    rect (m n) (helpers n) 0 (fun i => (v i).1) ∧ rect (m n) (Q n^7) 0 (fun i => (v i).2) := by
  rw [banks,Codec.bank_ok]
  constructor
  · rintro ⟨a,b⟩
    constructor <;> intro i j bad <;> by_cases h : i < m n
    · exact (Codec.word_ok _ _).mp (a i h).1 j (by omega)
    · dsimp only;rw [b _ (by omega : m n ≤ i)];rfl
    · exact (Codec.word_ok _ _).mp (a i h).2 j (by omega)
    · dsimp only;rw [b _ (by omega : m n ≤ i)];rfl
  · rintro ⟨a,b⟩
    exact ⟨fun i _ => ⟨(Codec.word_ok _ _).mpr (fun j h => a i j (by omega)),
      (Codec.word_ok _ _).mpr (fun j h => b i j (by omega))⟩,
      fun i h => Prod.ext (funext fun j => a i j (by omega)) (funext fun j => b i j (by omega))⟩

#print axioms readback
#print axioms writeback
end OccupiedCube.Dense

namespace OccupiedCube.Dense
open Graph.Signed Parity Geometry Collector Lenses Price Substitute Copies

abbrev Full := Slice × Word
abbrev Grid := (Nat × Word × Word × Word) × Word

def grid (n : Nat) : Codec Grid :=
  ((tag n).pair ((Codec.word (controlSize n)).pair ((Codec.word (rowSize n)).pair
    (Codec.word (helperSize n))))).pair (Codec.word n)

def splitAt (n : Nat) (v : Full) : Grid :=
  let a := v.1
  ((a.rank,extract (m n-1) 1 a.aux,extract (Q n^7) 0 (fun i => (a.banks i).2),
    extract (helpers n) 0 (fun i => (a.banks i).1)),v.2)

def joinAt (n : Nat) (z : Grid) : Full :=
  let a := z.1
  (⟨a.1,unfoldBits (m n-1) 1 a.2.1,fun i =>
      (unfoldBits (helpers n) 0 a.2.2.2 i,unfoldBits (Q n^7) 0 a.2.2.1 i)⟩,z.2)

variable (n : Nat)
theorem divided (v : Full) (h : (chart n).ok v) :
    (grid n).ok (splitAt n v) ∧ joinAt n (splitAt n v) = v := by
  obtain ⟨a,b,c⟩ := (slice_ok n _).mp h.1
  obtain ⟨u,w⟩ := (cells_rect n _).mp c
  have key := (aux_rect n _).mp b
  refine ⟨⟨⟨a,pack_ok key,pack_ok w,pack_ok u⟩,h.2⟩,?_⟩
  simp only [joinAt,splitAt,readback key,readback u,readback w]

theorem reunited (z : Grid) (h : (grid n).ok z) :
    (chart n).ok (joinAt n z) ∧ splitAt n (joinAt n z) = z := by
  have a : (Codec.word (m n*(m n-1))).ok z.1.2.1 := h.1.2.1
  have b : (Codec.word (m n*Q n^7)).ok z.1.2.2.1 := h.1.2.2.1
  have c : (Codec.word (m n*helpers n)).ok z.1.2.2.2 := h.1.2.2.2
  refine ⟨⟨(slice_ok n _).mpr ⟨h.1.1,(aux_rect n _).mpr (unpack_ok a),
    (cells_rect n _).mpr ⟨unpack_ok c,unpack_ok b⟩⟩,h.2⟩,?_⟩
  simp only [splitAt,joinAt,writeback a,writeback b,writeback c]

inductive Axis where
  | control | rows | helpers

namespace Axis
variable (q : Axis)
def width : Nat := match q with
  | .control => controlSize n
  | .rows => rowSize n
  | .helpers => helperSize n

def outer := match q with
  | .control => (tag n).pair ((Codec.word n).pair ((Codec.word (rowSize n)).pair (Codec.word (helperSize n))))
  | .rows => (tag n).pair ((Codec.word n).pair ((Codec.word (controlSize n)).pair (Codec.word (helperSize n))))
  | .helpers => (tag n).pair ((Codec.word n).pair ((Codec.word (controlSize n)).pair (Codec.word (rowSize n))))

def low := flat (q.outer n) (q.width n)

def roll (z : Grid) : Grid :=
  let (t,c,r,h) := z.1
  match q with
  | .control => ((t,z.2,r,h),c)
  | .rows => ((t,z.2,c,h),r)
  | .helpers => ((t,z.2,c,r),h)

def unroll (z : Grid) : Grid :=
  let (t,d,a,b) := z.1
  match q with
  | .control => ((t,z.2,a,b),d)
  | .rows => ((t,a,z.2,b),d)
  | .helpers => ((t,a,b,z.2),d)

theorem valid (z : Grid) (h : (grid n).ok z) : (q.low n).ok (q.roll z) := by
  obtain ⟨⟨t,c,r,u⟩,d⟩ := h
  cases q
  · exact ⟨⟨t,d,r,u⟩,c⟩
  · exact ⟨⟨t,d,c,u⟩,r⟩
  · exact ⟨⟨t,d,c,r⟩,u⟩

theorem back (z : Grid) (h : (q.low n).ok z) : (grid n).ok (q.unroll z) := by
  cases q <;> obtain ⟨⟨t,d,a,b⟩,w⟩ := h
  · exact ⟨⟨t,w,a,b⟩,d⟩
  · exact ⟨⟨t,a,w,b⟩,d⟩
  · exact ⟨⟨t,a,b,w⟩,d⟩

theorem dim : (q.low n).size = (chart n).size := by
  rw [chart_size,Spectators.split_bits]
  cases q <;> simp only [low,outer,width,flat,Codec.pair,word_size,tag,Codec.nat,
    Spectators.tag_eq,← Nat.pow_add] <;> congr 1 <;> ac_rfl

end Axis
end OccupiedCube.Dense
#print axioms OccupiedCube.Dense.Axis.dim

namespace Port.Box
open Lean.Grind
variable {K : Type} {k m g : Nat} (b : Box K k m g)

theorem append_good {rs ts : List (Row K)} {p D g : Nat} {s : Shape}
    (a : Good g D rs p s) (u : Good g D ts (p+rs.length) (finalSize rs p s)) :
    Good g D (rs++ts) p s := by
  induction rs generalizing p s with
  | nil => exact u
  | cons r rs ih =>
    rw [List.length_cons,show p+(rs.length+1)=p+1+rs.length by omega] at u
    exact ⟨a.1,ih a.2 u⟩

theorem append_size (rs ts : List (Row K)) (p : Nat) (s : Shape) :
    finalSize (rs++ts) p s = finalSize ts (p+rs.length) (finalSize rs p s) := by
  induction rs generalizing p s with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons,show p+(rs.length+1)=p+1+rs.length by omega]
    exact ih _ _

theorem earlier (rs : List (Row K)) (p : Nat) (s : Shape) {a : Nat} (ha : a ≤ p) :
    finalSize rs p s a = s a := by
  induction rs generalizing p s with
  | nil => rfl
  | cons r rs ih =>
    rw [finalSize,ih _ _ (by omega)]
    simp [put,show a ≠ p+1 by omega]

theorem append_fee (f : Row K → Nat) (rs ts : List (Row K)) :
    bill f (rs++ts) = bill f rs + bill f ts := by
  induction rs with
  | nil => simp [bill]
  | cons r rs ih => rw [List.cons_append,bill,bill,ih,Nat.add_assoc]

theorem splice_length {p a L n : Nat} (l : 0 < L) (rs : List (Row K)) (s : Shape) :
    (splice p a L l rs n s).length = rs.length := by
  induction rs generalizing n s with
  | nil => rfl
  | cons r rs ih => rw [splice,List.length_cons,List.length_cons,ih]

def place (p a : Nat) := splice p a 1 (Nat.lt_succ_self 0) b.rows 0 (fun _ => m)
def dest (p a : Nat) := tau p a b.rows.length

theorem place_length (p a : Nat) : (b.place p a).length = b.rows.length :=
  splice_length _ _ _

theorem dest_le {p a : Nat} (ha : a ≤ p) : b.dest p a ≤ p+(b.place p a).length := by
  rw [place_length,dest,tau];split <;> omega

theorem place_fee (p a : Nat) : bill (scans 1) (b.place p a) = b.fee := by
  exact (copy_bill p a 1 (Nat.lt_succ_self 0) 1 (fun _ => 0) b.rows 0 (fun _ => m)).1.trans
    (Nat.one_mul _)

theorem place_ok {p a : Nat} {s : Shape} (ha : a ≤ p) (hs : s a = m) :
    Good g (2^k) (b.place p a) p s ∧ finalSize (b.place p a) p s (b.dest p a) = m := by
  have hf : Fits p a 0 1 (fun _ => m) s := by
    intro i hi
    have h : i = 0 := by omega
    subst i
    simp [tau,hs]
  refine ⟨splice_good (Nat.lt_succ_self 0) ha b.rows b.good hf,?_⟩
  have t := splice_shape (Nat.lt_succ_self 0) ha b.rows hf b.rows.length (by omega)
  rw [b.square,Nat.one_mul] at t
  exact t

theorem place_eval [Ring K] (c : K) {p a : Nat} (ha : a ≤ p) (x : Store K)
    (h d i : Nat) (hi : i < m) :
    run (Window.arithmetic c) (b.place p a) p x (b.dest p a) h d i =
      b.eval c (x a) h d i := by
  have corr : Correspond p a 0 0 (fun _ => m) (fun _ => x a) x := by
    intro j hj h' d' i' _
    have e : j=0 := by omega
    simp [e,tau]
  have t := splice_read (Nat.lt_succ_self 0) ha (Window.arithmetic c) b.rows b.good corr
    b.rows.length (by omega) h d i (by rw [b.square];exact hi)
  rw [Nat.zero_mul,Nat.zero_add] at t
  exact t

#print axioms place_eval
#print axioms place_ok
end Port.Box

namespace Port.Box
open Lean.Grind
variable {K : Type} {k m g : Nat} (a b : Box K k m g)

theorem atTail (p : Nat) : b.dest p p = p+(b.place p p).length := by
  rw [place_length,dest,tau];split <;> omega


def serial : Box K k m g where
  rows := a.rows ++ b.place a.rows.length a.rows.length
  good := by
    apply append_good a.good
    rw [Nat.zero_add]
    exact (b.place_ok (Nat.le_refl _) a.square).1
  square := by
    rw [append_size,List.length_append,Nat.zero_add,← b.atTail]
    exact (b.place_ok (Nat.le_refl _) a.square).2

theorem serial_length :
    (a.serial b).rows.length = a.rows.length+b.rows.length := by
  rw [serial,List.length_append,place_length]

theorem serial_fee : (a.serial b).fee = a.fee+b.fee := by
  rw [fee,serial,append_fee,place_fee];rfl

theorem serial_eval [Ring K] (c : K) (x : Bank K) (h d i : Nat) (hi : i < m) :
    (a.serial b).eval c x h d i = b.eval c (a.eval c x) h d i := by
  rw [eval,serial,run_append,List.length_append,Nat.zero_add,← b.atTail]
  exact b.place_eval c (Nat.le_refl _) _ h d i hi

def chain : List (Box K k m g) → Box K k m g
  | [] => skip
  | b::bs => b.serial (chain bs)

variable (xs : List (Box K k m g))
theorem chain_fee : (chain xs).fee = (xs.map fee).sum := by
  induction xs with
  | nil => rfl
  | cons b bs ih => rw [chain,serial_fee,ih,List.map_cons,List.sum_cons]

theorem chain_eval [Ring K] (c : K) (x : Bank K) (h d i : Nat) (hi : i < m) :
    (chain xs).eval c x h d i = xs.foldl (fun y u => u.eval c y) x h d i := by
  induction xs generalizing x with
  | nil => rfl
  | cons b bs ih => rw [chain,serial_eval _ _ _ _ _ _ _ hi,ih,List.foldl_cons]


def Same (k m : Nat) (x y : Bank K) :=
  ∀ h d i, d < 2^k → i < m → x h d i = y h d i

theorem respect [Ring K] (c : K) {x y : Bank K} (e : Same k m x y) :
    Same k m (a.eval c x) (a.eval c y) := by
  intro h d i hd hi
  have input : Match (2^k) 0 (fun _ => m) (fun _ => 1) (fun _ => x)
      (fun _ => pack (2^k) m 1 y) := by
    intro j _ g v r hv hr
    exact (read_pack hv hr 1 y).trans (e g v r hv hr).symm
  have u := packed_prefix (Window.arithmetic c) _ a.good input
  have v := packed_prefix (Window.arithmetic c) _ a.good
    (initial (D:=2^k) (fun _ => m) (fun _ => 1) (fun _ => y))
  rw [Nat.zero_add] at u v
  have z : i < finalSize a.rows 0 (fun _ => m) a.rows.length := by rw [a.square];exact hi
  exact (u _ (Nat.le_refl _) h d i hd z).symm.trans (v _ (Nat.le_refl _) h d i hd z)

theorem serial_with [Ring K] (c : K) {x y z : Bank K}
    (p : Same k m (a.eval c x) y) (q : Same k m (b.eval c y) z) :
    Same k m ((a.serial b).eval c x) z := by
  intro h d i hd hi
  rw [serial_eval _ _ _ _ _ _ _ hi,b.respect c p h d i hd hi,q _ _ _ hd hi]

#print axioms serial_eval
#print axioms chain_eval
#print axioms serial_with
end Port.Box

namespace OccupiedCube.Dense
open Graph.Signed Parity Geometry Collector Lenses Price Substitute Copies Lean.Grind Lean.Grind.Semiring
variable {K : Type} [Ring K]
namespace Axis
variable (n : Nat) (q : Axis)
def toLow (i : Nat) : Fin (chart n).size :=
  ⟨((q.low n).rank (q.roll (splitAt n ((chart n).read i)))).val,
    (q.dim n) ▸ ((q.low n).rank _).isLt⟩
def toFull (i : Nat) :=
  (chart n).rank (joinAt n (q.unroll ((q.low n).read i)))

theorem toLow_read (i : Nat) (hi : i < (chart n).size) :
    (q.low n).read (q.toLow n i).val = q.roll (splitAt n ((chart n).read i)) :=
  (q.low n).read_rank _ (q.valid n _ (divided n _ ((chart n).valid i hi)).1)

theorem toFull_read (i : Nat) (hi : i < (q.low n).size) :
    (chart n).read (q.toFull n i).val = joinAt n (q.unroll ((q.low n).read i)) :=
  (chart n).read_rank _ (reunited n _ (q.back n _ ((q.low n).valid i hi))).1

theorem left (i : Nat) (hi : i < (chart n).size) :
    (q.toFull n (q.toLow n i).val).val = i := by
  have h (r : Grid) : q.unroll (q.roll r) = r := by cases q <;> rfl
  rw [toFull,toLow_read n q i hi,h,(divided n _ ((chart n).valid i hi)).2,
    (chart n).rank_read _ hi]

theorem right (i : Nat) (hi : i < (q.low n).size) :
    (q.toLow n (q.toFull n i).val).val = i := by
  have h (r : Grid) : q.roll (q.unroll r) = r := by cases q <;> rfl
  simp only [toLow,toFull_read n q i hi,
    (reunited n _ (q.back n _ ((q.low n).valid i hi))).2,h,(q.low n).rank_read _ hi]

#print axioms left
#print axioms right
end Axis
end OccupiedCube.Dense
end


section
namespace OccupiedCube.Dense
open Graph.Signed Parity Geometry Collector Lenses Price Substitute Copies Triangle Lean.Grind

theorem unflip {h k d i j : Nat} {x : XBank} (u : rect h k d x) (hj : j < k) :
    unfoldBits k d (toggle (extract k d x) (pack k j i)) = Collector.flip x i (j+d) := by
  rw [← inject_change k d x i j hj]
  funext a b
  simp only [unfoldBits,inject]
  split
  · rfl
  · next r => exact (u a b (fun c => r c.2)).symm

namespace Axis
variable (n : Nat) (q : Axis)

def step (z : Full) (a : Nat) :=
  let r := q.roll (splitAt n z)
  joinAt n (q.unroll (r.1,toggle r.2 a))

def lane (z : Full) (i j : Nat) : Full :=
  let s := z.1
  match q with
  | .control => (⟨s.rank,Collector.flip s.aux i (j+1),s.banks⟩,z.2)
  | .rows => (⟨s.rank,s.aux,fun t =>
      ((s.banks t).1,Collector.flip (fun a => (s.banks a).2) i j t)⟩,z.2)
  | .helpers => (⟨s.rank,s.aux,fun t =>
      (Collector.flip (fun a => (s.banks a).1) i j t,(s.banks t).2)⟩,z.2)

def stride : Nat := match q with
  | .control => m n-1
  | .rows => Q n^7
  | .helpers => Price.helpers n

theorem height : q.width n = m n * q.stride n := by cases q <;> rfl

theorem identify (z : Full) (h : (chart n).ok z) (i j : Nat) (hj : j < q.stride n) :
    q.step n z (pack (q.stride n) j i) = q.lane z i j := by
  obtain ⟨_,b,c⟩ := (slice_ok n _).mp h.1
  obtain ⟨u,w⟩ := (cells_rect n _).mp c
  have v := (aux_rect n _).mp b
  cases q
  · simp only [step,stride,lane,roll,unroll,joinAt,splitAt,unflip v hj,readback u,readback w]
  · simp only [step,stride,lane,roll,unroll,joinAt,splitAt,unflip w hj,readback u,readback v,Nat.add_zero]
  · simp only [step,stride,lane,roll,unroll,joinAt,splitAt,unflip u hj,readback w,readback v,Nat.add_zero]

theorem at_source (i j : Nat) (hi : i < (chart n).size) (hj : j < q.width n) :
    let l := source (q.outer n) (q.width n) (q.toLow n i).val j
    (q.toFull n l).val = ((chart n).rank (q.step n ((chart n).read i) j)).val := by
  have hh : (q.toLow n i).val < (q.low n).size := by rw [dim]; exact (q.toLow n i).isLt
  have a := reread (q.outer n) (q.width n) _ _ hh hj
  change (q.low n).read _ = ((q.low n |>.read (q.toLow n i).val).1,
    toggle ((q.low n).read (q.toLow n i).val).2 j) at a
  rw [toLow_read _ _ i hi] at a
  simp only [toFull,a,step]

#print axioms at_source
end Axis
end OccupiedCube.Dense

namespace OccupiedCube.Dense.Axis
open Graph.Signed Parity Geometry Collector Lenses Price Substitute Copies Triangle Lean.Grind Lean.Grind.Semiring
variable {K : Type} [Ring K] (n : Nat) (q : Axis)

def seek (i j : Nat) := (chart n).rank (q.step n ((chart n).read i) j)


#print axioms seek
end OccupiedCube.Dense.Axis

namespace OccupiedCube.Dense
open Graph.Signed Parity Price Substitute Triangle Lean.Grind
variable {X K : Type} [Ring K] {k M : Nat}

def target (n i j : Nat) :=
  let w := Codec.word n
  i/w.size*w.size + (w.rank (toggle (w.read (i%w.size)) j)).val

theorem canonical (a : Codec X) (n i j : Nat) (hi : i < (flat a n).size) :
    source a n i j = target n i j := by
  have ha := (Nat.div_lt_iff_lt_mul (Codec.word n).pos).mpr hi
  simp only [source,flat,Codec.pair,target,a.rank_read _ ha]

theorem shift {n B : Nat} (h : (Codec.word n).size ∣ B) (p i j : Nat) :
    target n (p*B+i) j = p*B + target n i j := by
  obtain ⟨a,rfl⟩ := h
  let w := (Codec.word n).size
  have hz := (Codec.word n).pos
  unfold target
  dsimp only
  rw [← Nat.mul_assoc,Nat.mul_comm p w,Nat.mul_assoc,Nat.mul_add_div hz,
    Nat.mul_add_mod,Nat.add_mul,← Nat.mul_assoc,Nat.mul_comm (p*a) w,Nat.add_assoc,Nat.mul_assoc w p a]

def Realizes (b : Port.Box K k M) (n : Nat) (c : K) :=
  ∀ (x : Port.Bank K) p d i, d<2^k → i<M →
    b.eval c x p d i = sum (fun j => x p d (target n i j)) n

structure Program (n : Nat) (c : K) (k M D : Nat) where
  box : Port.Box K k M
  live : box.rows ≠ []
  sound : Realizes box n c
  fee : box.fee ≤ M*Price.price D n

def base (a : Codec X) (n : Nat) (c : K) (k D : Nat) (h : Price.grade n < 12) :
    Program n c k (flat a n).size D where
  box := direct a n k
  live := List.cons_ne_nil _ _
  sound := by
    intro x p d i _ hi
    rw [eval]
    exact sum_congr _ (fun j _ => congrArg (x p d) (canonical a n i j hi))
  fee := by
    rw [invoice,Price.price];split <;> omega

namespace Program
open Port
variable {n D : Nat} {c : K} (u : Program n c k M D)

theorem finalPair {Y : Type} {l : List Y} (h : l ≠ []) : l.dropLast ++ [l.getLast h] = l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact congrArg (x :: ·) (ih (List.cons_ne_nil _ _))

def body : Box.Body K k M := by
  let rs := u.box.rows
  have h : rs ≠ [] := u.live
  let last := rs.getLast h
  have eq : rs.dropLast ++ [last] = rs := finalPair h
  refine ⟨rs.dropLast,last,by rw [eq];exact u.box.good,?_⟩
  have e := Box.endSize rs.dropLast last 0 (fun _ => M)
  rw [eq,Nat.zero_add,show rs.dropLast.length+1=rs.length by
    rw [List.length_dropLast];have := List.length_pos_iff.mpr h;omega] at e
  exact e.symm.trans u.box.square

theorem body_eq : u.body.box = u.box := by
  have hr : u.body.box.rows = u.box.rows := finalPair u.live
  exact (show ∀ a b : Box K k M, a.rows = b.rows → a=b from by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h;cases h;rfl) _ _ hr
end Program
end OccupiedCube.Dense
#print axioms OccupiedCube.Dense.Program.body_eq

namespace Port.Box
open Lean.Grind
variable {K : Type} [Ring K] {k M : Nat} {c : K}
    (u : Box K k M) {L : Nat} (hl : 0<L)

theorem unchanged (a : Nat) : tau 0 0 a = a := by rw [tau];split <;> omega

def tiled : Box K k (L*M) where
  rows := splice 0 0 L hl u.rows 0 (fun _ => M)
  good := splice_good hl (Nat.le_refl _) _ u.good (fun _ _ => rfl)
  square := by
    have e := splice_shape (p:=0) (a₀:=0) (n:=0) (s:=fun _ => M) (t:=fun _ => L*M)
      hl (Nat.le_refl _) u.rows (fun _ _ => rfl) u.rows.length (by omega)
    rw [unchanged,u.square] at e
    rw [Box.splice_length]
    exact e

omit [Ring K] in
theorem tiled_fee : (u.tiled hl).fee = L*u.fee :=
  (copy_bill 0 0 L hl 1 id u.rows 0 (fun _ => M)).1

theorem tiled_eval (x : Port.Bank K) (p d a i : Nat) (hi : i<M) :
    (u.tiled hl).eval c x p d (a*M+i) =
    u.eval c (fun h z j => x h z (a*M+j)) p d i := by
  have e := splice_read (p:=0) (a₀:=0) (u:=a) (x:=fun _ h z j => x h z (a*M+j)) (y:=fun _ => x)
    hl (Nat.le_refl _) (Window.arithmetic c) _ u.good (fun _ _ _ _ _ _ => rfl)
    u.rows.length (by omega)
  rw [unchanged,u.square] at e
  rw [Box.eval,tiled,Box.splice_length]
  exact e p d i hi

end Port.Box
namespace OccupiedCube.Dense.Program
open Graph.Signed Lean.Grind Port Triangle Price
variable {K : Type} [Ring K] {k M D n : Nat} {c : K}
    (u : Program n c k M D) {L : Nat} (hl : 0<L)

def repeatOn (hm : 0<M) (hw : (Codec.word n).size ∣ M) :
    Program n c k (L*M) D where
  box := u.box.tiled hl
  live := by
    apply List.length_pos_iff.mp
    rw [Box.tiled,Box.splice_length]
    exact List.length_pos_iff.mpr u.live
  sound := by
    intro x p d i hd _
    have h := Nat.mod_lt i hm
    have e := u.box.tiled_eval (c:=c) hl x p d (i/M) _ h
    rw [u.sound _ _ _ _ hd h] at e
    conv => lhs;rw [← Nat.div_add_mod' i M]
    rw [e]
    apply sum_congr;intro j _
    rw [← shift hw,Nat.div_add_mod']
  fee := by
    rw [Box.tiled_fee,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ u.fee

end OccupiedCube.Dense.Program
namespace OccupiedCube.Dense.Program
open Graph.Signed Lean.Grind Port Triangle Price
variable {K : Type} [Ring K] {k M D n : Nat} {c : K} (u : Program n c k M D)
def expand {V : Nat} (hv : 0<V) (hm : 0<M) (hw : (Codec.word n).size ∣ M)
    (dvd : M ∣ V) : Program n c k V D :=
  let eq : V/M*M = V := Nat.div_mul_cancel dvd
  let pos : 0 < V/M := by
    by_cases e : V/M = 0
    · rw [e,Nat.zero_mul] at eq;omega
    · exact Nat.pos_of_ne_zero e
  eq ▸ u.repeatOn pos hm hw

#print axioms repeatOn
end OccupiedCube.Dense.Program

namespace OccupiedCube.Dense.Axis
open Graph.Signed Parity Geometry Collector Lenses Price Substitute Copies Triangle Lean.Grind
variable {K : Type} [Ring K] {c : K} {k D : Nat} (n : Nat) (q : Axis)

def forward : Port.Chart.Map := ⟨fun i => (q.toFull n i).val,fun _ => 0⟩
def backward : Port.Chart.Map := ⟨fun i => (q.toLow n i).val,fun _ => 0⟩

theorem fits_in (k : Nat) : Port.Chart.Fits (q.forward n) (chart n).size k :=
  fun i _ => ⟨(q.toFull n i).isLt,Nat.pow_pos (by decide)⟩
theorem fits_out (k : Nat) : Port.Chart.Fits (q.backward n) (chart n).size k :=
  fun i _ => ⟨(q.toLow n i).isLt,Nat.pow_pos (by decide)⟩

def invert : Port.Chart.Inverse (q.backward n) (chart n).size where
  back := (q.forward n).rank
  forward i _ := (q.toLow n i).isLt
  reverse j _ := (q.toFull n j).isLt
  pair i j hi hj := by
    constructor
    · rintro rfl;exact (q.left n _ hi).symm
    · rintro rfl;exact (q.right n _ (by rw [dim];exact hj)).symm

def semantics (n : Nat) (q : Axis) (c : K) (b : Port.Box K k (chart n).size) :=
  ∀ (x : Port.Bank K) p d i, d<2^k → i<(chart n).size →
    b.eval c x p d i = sum (fun t => sum (fun j =>
      x p d ((chart n).rank (q.lane ((chart n).read i) t j)).val) (q.stride n)) (m n)

variable (b : Program (q.width n) c k (chart n).size D)
def fused := b.body.rechart _ _ (q.fits_in n k) (q.fits_out n k)

theorem fused_fee : (q.fused n b).fee = b.box.fee := by
  rw [fused,Port.Box.Body.fee_eq _ _ _ (q.invert n),b.body_eq]

theorem fused_eval : q.semantics n c (q.fused n b) := by
  intro x p d i hd hi
  have hh : (q.toLow n i).val < (q.low n).size := by rw [dim]; exact (q.toLow n i).isLt
  rw [fused,Port.Box.Body.read _ _ _ _ _ _ _ _ hd hi,b.body_eq,Port.Chart.Map.view]
  simp only [backward,Nat.xor_zero]
  rw [b.sound _ _ _ _ hd (q.toLow n i).isLt]
  simp only [Port.Chart.Map.view,forward,Nat.xor_zero]
  have e (j : Nat) (hj : j < q.width n) :
      (q.toFull n (target (q.width n) (q.toLow n i).val j)).val =
        ((chart n).rank (q.step n ((chart n).read i) j)).val := by
    rw [← canonical (q.outer n) _ _ _ hh,at_source _ _ _ _ hi hj]
  generalize hw : q.width n = w at e ⊢
  rw [height] at hw
  subst w
  rw [Copies.rect]
  apply sum_congr
  intro t ht
  apply sum_congr
  intro j hj
  rw [e (pack (q.stride n) j t) (by rw [Nat.mul_comm (m n)];exact pack_lt hj ht),
    identify _ _ _ ((chart n).valid i hi) t j hj]

#print axioms fused_eval
#print axioms fused_fee
end OccupiedCube.Dense.Axis

namespace OccupiedCube.Dense
open Graph.Signed Parity Geometry Collector Lenses Price Substitute Copies Triangle Lean.Grind
variable {K : Type} [Ring K] {c : K} {k D : Nat} (n : Nat)

structure Supply (n : Nat) (c : K) (k D : Nat) where
  slot : Axis → Port.Box K k (chart n).size
  live : ∀ q, (slot q).rows ≠ []
  sound : ∀ q : Axis, q.semantics n c (slot q)
  price : ∀ q, (slot q).fee ≤ (chart n).size * Price.price D (q.width n)

namespace Axis
variable (h : 12 ≤ grade n) (q : Axis)
include h in
theorem below : q.width n ≤ Price.u n := by
  obtain ⟨v,w,x⟩ := sizes n h
  cases q
  · exact v
  · exact w
  · exact x

include h in
theorem smaller : q.width n < n := Nat.lt_of_le_of_lt (below n h q) (decrease n h)

include h in
theorem room_for (big : 12 ≤ grade (q.width n)) :
    (chart (q.width n)).size ∣ (chart n).size := by
  rw [chart_size,chart_size]
  apply Nat.pow_dvd_pow
  have e := below n h q
  have a := Price.fits _ big
  have b := decrease _ big
  obtain ⟨l,r⟩ := room n h
  omega
end Axis

def provide (h : 12 ≤ grade n) (prev : ∀ j, j<n → Program j c k (chart j).size D)
    (q : Axis) : Program (q.width n) c k (chart n).size D :=
  if big : 12 ≤ grade (q.width n) then
    let z := prev _ (q.smaller n h)
    z.expand (chart n).pos (chart _).pos (Nat.dvd_mul_left _ _) (q.room_for n h big)
  else
    q.dim n ▸ base (q.outer n) (q.width n) c k D (Nat.lt_of_not_ge big)

def supply (h : 12 ≤ grade n) (prev : ∀ j, j<n → Program j c k (chart j).size D) :
    Supply n c k D where
  slot q := q.fused n (provide n h prev q)
  live q := by simp [Axis.fused,Port.Box.Body.rechart,Port.Chart.wrap]
  sound q := q.fused_eval _ _
  price q := by rw [Axis.fused_fee];exact (provide n h prev q).fee

#print axioms supply
end OccupiedCube.Dense

namespace OccupiedCube.Dense
open Graph.Signed Parity Geometry Collector Lenses Price Substitute Copies Triangle Lean.Grind
variable {K : Type} [Ring K] {c : K} {k D n : Nat}

namespace Supply
variable (u : Supply n c k D)

def six (q : Axis) : Port.Box K k (6*(chart n).size) :=
  (u.slot q).tiled (by decide)

theorem six_fee (q : Axis) : (u.six q).fee = 6*(u.slot q).fee :=
  Port.Box.tiled_fee _ _

theorem six_eval (q : Axis) (x : Port.Bank K) (p d : Nat) (a : Fin 6) (i : Nat)
    (hd : d<2^k) (hi : i<(chart n).size) :
    (u.six q).eval c x p d (a.val*(chart n).size+i) =
    sum (fun t => sum (fun j =>
      x p d (a.val*(chart n).size+((chart n).rank (q.lane ((chart n).read i) t j)).val))
        (q.stride n)) (m n) := by
  rw [six,Port.Box.tiled_eval _ _ _ _ _ _ _ hi,u.sound _ _ _ _ _ hd hi]

def allowance := 22875*(chart n).size + Price.node (u.slot .control).fee
    (u.slot .rows).fee (u.slot .helpers).fee (u.slot .helpers).fee

theorem fits (h : 12 ≤ grade n) (hd : 22875 ≤ D) :
    u.allowance ≤ (chart n).size * Price.price D n := by
  have a := u.price .control
  have b := u.price .rows
  have t := u.price .helpers
  simp only [Axis.width] at a b t
  have z := Nat.mul_le_mul_left (chart n).size hd
  rw [Price.price,dite_eq_left h]
  simp only [allowance,Price.node,square,Nat.mul_add,
    Nat.mul_left_comm (chart n).size, Nat.mul_comm (chart n).size 22875] at *
  omega
end Supply
#print axioms Supply.fits
end OccupiedCube.Dense

namespace OccupiedCube.Dense
open Graph.Signed Parity Geometry Collector Lenses Price Substitute Copies Triangle Lean.Grind
variable {K : Type} [Ring K] {k D n : Nat} (s : Scalars K)

def frame (n : Nat) (y : Nat → K) (i : Nat) :=
  let z := (chart n).read i
  Copies.execute (Q n) (capacity n) n s.c s.u s.v
    (fun t u v => pull (chart n) y (⟨t,u,v.2⟩,v.1)) z.1.rank z.1.aux (z.2,z.1.banks)

theorem frame_eq (h : 12 ≤ grade n) (x : Nat → K) (i : Nat) (hi : i<(chart n).size) :
    frame s n x i = sum (fun j => x (target n i j)) n := by
  have hr := ((slice_ok n _).mp ((chart n).valid _ hi).1).1
  rw [frame,Copies.occupied _ _ h _ _ _ s.hc s.hu s.hv _ hr]
  apply sum_congr
  intro j _
  rw [← canonical (slice n) _ _ _ hi]
  rfl

structure Circuit (u : Supply n s.c k D) where
  body : Port.Box.Body K k (chart n).size
  read : ∀ (x : Port.Bank K) p d i, d<2^k → i<(chart n).size →
    body.box.eval s.c x p d i = frame s n (x p d) i
  fee : body.box.fee ≤ u.allowance

abbrev Selector (k D : Nat) :=
  ∀ n, 12 ≤ grade n → (u : Supply n s.c k D) → Circuit s u

variable (make : Selector s k D) (hd : 22875 ≤ D)

def grow (n : Nat) (h : 12 ≤ grade n) (prev : ∀ j, j<n → Program j s.c k (chart j).size D)
    (hd : 22875 ≤ D) : Program n s.c k (chart n).size D :=
  let u := supply n h prev
  let t := make n h u
  { box := t.body.box
    live := fun h => t.body.pos (congrArg List.length h)
    sound := fun x p d i h₁ h₂ => (t.read x p d i h₁ h₂).trans (frame_eq s h _ i h₂)
    fee := Nat.le_trans t.fee (u.fits h hd) }

def build (n : Nat) : Program n s.c k (chart n).size D :=
  if h : 12 ≤ grade n then
    grow s make n h (fun j _ => build j) hd
  else base (slice n) n s.c k D (Nat.lt_of_not_ge h)
termination_by n
decreasing_by assumption

theorem finished (n : Nat) (x : Port.Bank K) (p d i : Nat) (hd' : d<2^k)
    (hi : i<(chart n).size) (J : Nat) (rate : Nat → Nat) :
    let b := (build s make hd n).box
    b.eval s.c x p d i = sum (fun j => x p d (target n i j)) n ∧
    Port.bill (Port.scans J) b.rows ≤ J*((chart n).size * (constant D * F n^42)) ∧
    Port.bill (Port.price J rate) b.rows = 0 := by
  let v := build s make hd n
  refine ⟨?_,?_,v.box.free J rate⟩
  · exact v.sound _ _ _ _ hd' hi
  · rw [v.box.scans_eq]
    exact Nat.mul_le_mul_left _ (Nat.le_trans v.fee (Nat.mul_le_mul_left _ (Price.bound _ _)))

#print axioms finished
end OccupiedCube.Dense

namespace OccupiedCube.Dense
open Graph.Signed Price Substitute Lean.Grind
variable {K : Type} [Ring K] {k D : Nat} (s : Scalars K)
    (make : Selector s k D) (hd : 22875 ≤ D)

def over (n M : Nat) (pos : 0<M) (hw : (Codec.word n).size ∣ M)
    (full : 12 ≤ grade n → (chart n).size ∣ M) : Program n s.c k M D :=
  if h : 12 ≤ grade n then
    (build s make hd n).expand pos (chart n).pos (Nat.dvd_mul_left _ _) (full h)
  else
    let a := Codec.nat 1 (by decide)
    (base a n s.c k D (Nat.lt_of_not_ge h)).expand pos (flat a n).pos
      (Nat.dvd_mul_left _ _) (by
        change 1*(Codec.word n).size ∣ M
        rw [Nat.one_mul];exact hw)

theorem sibling_word {n M : Nat} (hm : 2^(2*n) ∣ M) : (Codec.word n).size ∣ M := by
  rw [word_size]
  exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) hm

def sibling (n M : Nat) (pos : 0<M) (hm : 2^(2*n) ∣ M) : Program n s.c k M D :=
  over s make hd n M pos (sibling_word hm) (fun h => by
    rw [chart_size]
    have w := fits n h
    have e := decrease n h
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) hm)

#print axioms sibling
end OccupiedCube.Dense

namespace Port.Box
open Lean.Grind
variable {K : Type} {k m : Nat} (b : Box K k m)
def seen (j : Nat) := j ≤ b.rows.length ∧ finalSize b.rows 0 (fun _ => m) j = m
def atStep [Ring K] (c : K) (x : Bank K) := run (Window.arithmetic c) b.rows 0 (fun _ => x)

theorem latest : b.seen b.rows.length := ⟨Nat.le_refl _,b.square⟩

theorem inheritSeen {q : Box K k m} {rs : List (Row K)}
    (eq : q.rows = b.rows ++ rs) {j : Nat} (hj : b.seen j) : q.seen j := by
  unfold seen
  rw [eq,List.length_append,append_size,Nat.zero_add,earlier _ _ _ hj.1]
  exact ⟨Nat.le_trans hj.1 (Nat.le_add_right ..),hj.2⟩

theorem inheritAt [Ring K] (c : K) (x : Bank K) {q : Box K k m} {rs : List (Row K)}
    (eq : q.rows = b.rows ++ rs) {j : Nat} (hj : b.seen j) :
    q.atStep c x j = b.atStep c x j := by
  rw [atStep,eq,prefix_read _ _ _ _ _ _ (by rw [Nat.zero_add];exact hj.1)]
  rfl

namespace Tri
variable (U : Box K k m)
def index (r : Nat) := r*U.rows.length
def up : Nat → Box K k m
  | 0 => skip
  | n+1 => (up n).serial U

theorem up_length (n : Nat) : (up U n).rows.length = index U n := by
  induction n with
  | zero => simp [up,skip,index]
  | succ n ih => rw [up,serial_length,ih,index,index,Nat.succ_mul]

theorem up_fee (n : Nat) : (up U n).fee = n*U.fee := by
  induction n with
  | zero => rw [Nat.zero_mul];rfl
  | succ n ih => rw [up,serial_fee,ih,Nat.succ_mul]

theorem up_seen (n r : Nat) (h : r ≤ n) : (up U n).seen (index U r) := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero h,← up_length];exact latest _
  | succ n ih =>
    by_cases e : r=n+1
    · rw [e,← up_length];exact latest _
    rw [up]
    exact inheritSeen (up U n) (rs:=U.place _ _) rfl (ih (by omega))

theorem up_at [Ring K] (c : K) (x : Bank K) (n r : Nat) (h : r ≤ n) :
    (up U n).atStep c x (index U r) = (up U r).eval c x := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero h,← up_length];rfl
  | succ n ih =>
    by_cases e : r=n+1
    · rw [e,← up_length];rfl
    rw [up]
    exact (inheritAt (up U n) c x (q:=(up U n).serial U) (rs:=U.place _ _)
      rfl (up_seen U n r (by omega))).trans (ih (by omega))

structure Trace (U : Box K k m) (D : Nat) where
  plan : Box K k m
  extra : List (Row K)
  extended : plan.rows = (up U D).rows ++ extra

variable {U} {D : Nat}
namespace Trace
variable (t : Trace U D)

def start (U : Box K k m) (D : Nat) : Trace U D :=
  ⟨up U D,[],(List.append_nil _).symm⟩

def more : Trace U D where
  plan := t.plan.serial U
  extra := t.extra ++ U.place t.plan.rows.length t.plan.rows.length
  extended := by rw [← List.append_assoc,← t.extended];rfl

theorem known (r : Nat) (h : r ≤ D) : t.plan.seen (index U r) :=
  inheritSeen _ t.extended (up_seen U D r h)

theorem power [Ring K] (c : K) (x : Bank K) (r : Nat) (h : r ≤ D) :
    t.plan.atStep c x (index U r) = (up U r).eval c x :=
  (inheritAt _ c x t.extended (up_seen U D r h)).trans (up_at U c x D r h)
#print axioms power
end Trace
end Tri
end Port.Box

namespace Port.Box
open Lean.Grind Lean.Grind.Semiring
variable {K : Type} {k M : Nat} (u v : Box K k M) (m : 0<M) (a b : K)
    {i : Nat} (hi : u.seen i)

def linked (i : Nat) : Row K where
  size := M
  width := 0
  positive := m
  aligned := Nat.one_dvd _
  edges j := [⟨u.rows.length,j,a,0⟩,⟨v.dest u.rows.length i,j,b,0⟩]

def fork (hi : u.seen i) : Box K k M where
  rows := u.rows ++ (v.place u.rows.length i ++ [u.linked v m a b i])
  good := by
    apply append_good u.good
    rw [Nat.zero_add]
    have valid := v.place_ok hi.1 hi.2
    apply append_good valid.1
    refine ⟨⟨Or.inl rfl,?_⟩,trivial⟩
    intro j hj e he
    have s := (earlier (v.place u.rows.length i) _ _ (Nat.le_refl _)).trans u.square
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨Nat.le_add_right ..,by rw [show (Edge.mk _ j a 0).src=u.rows.length from rfl,s];exact hj,
        Nat.pow_pos (by decide)⟩
    · obtain rfl := List.mem_singleton.mp he
      exact ⟨v.dest_le hi.1,by change j < _;rw [valid.2];exact hj,Nat.pow_pos (by decide)⟩
  square := by
    simp only [append_size,List.length_append,List.length_nil,List.length_cons,finalSize,
      Nat.zero_add,← Nat.add_assoc,put,ite_true,linked]

theorem fork_fee : (u.fork v m a b hi).fee = u.fee+v.fee+3*M := by
  rw [fee,fork,append_fee,append_fee,place_fee]
  simp only [linked,bill,scans,Row.count,List.length_cons,List.length_nil,total_const,Nat.one_mul]
  unfold fee;omega

theorem fork_at [Ring K] (c : K) (x : Bank K) (h d j : Nat) (hj : j<M) :
    (u.fork v m a b hi).eval c x h d j =
    a * u.eval c x h d j + b * v.eval c (u.atStep c x i) h d j := by
  rw [eval,fork,run_append,Nat.zero_add,run_append,List.length_append,List.length_append,
    List.length_singleton,← Nat.add_assoc,newest]
  let E := u.atStep c x
  let p := u.rows.length

  let z := run (Window.arithmetic c) (v.place p i) p E
  change a*z p h (d ^^^ 0) j + (b*z (v.dest p i) h (d ^^^ 0) j + 0) = _
  rw [Nat.xor_zero,add_zero]
  unfold z
  rw [old _ _ _ _ _ (Nat.le_refl _),place_eval _ _ hi.1 _ _ _ _ hj]
  rfl

end Port.Box
#print axioms Port.Box.fork_at
end


section
namespace Port.Box
open Lean.Grind Lean.Grind.Semiring
variable {K : Type} [Ring K] {k M : Nat} (A B : Box K k M) (m : 0<M)

omit [Ring K] in
theorem origin : A.seen 0 :=
  ⟨Nat.zero_le _,earlier _ _ _ (Nat.le_refl _)⟩

omit [Ring K] in
theorem fork_seen (a b : K) {i j : Nat} (hi : A.seen i) (hj : A.seen j) :
    (A.fork B m a b hi).seen j :=
  A.inheritSeen (rs:=B.place A.rows.length i ++ [A.linked B m a b i]) rfl hj

omit [Ring K] in
theorem serial_seen {j : Nat} (hj : A.seen j) : (A.serial B).seen j :=
  A.inheritSeen (rs:=B.place _ _) rfl hj

def inner := (A.serial B).fork (B.serial A) m (-2) 1 (origin _)
def post := (A.inner B m).serial A

theorem sharedInput : (A.post B m).seen A.rows.length :=
  serial_seen _ _ (fork_seen _ _ _ _ _ _ (serial_seen _ _ A.latest))

def shared := (A.post B m).fork (A.serial B) m 1 1 (A.sharedInput B m)

theorem shared_fee : (A.shared B m).fee = 4*A.fee + 3*B.fee + 6*M := by
  rw [shared,fork_fee,post,serial_fee,inner,fork_fee,serial_fee,serial_fee]
  omega

variable (c : K) (x : Bank K)
theorem kept : (A.post B m).atStep c x A.rows.length = A.eval c x := by
  unfold post
  rw [inheritAt _ _ _ (rs:=A.place _ _) rfl
      (fork_seen _ _ _ _ _ _ (serial_seen _ _ A.latest))]
  rw [inheritAt _ _ _ (rs:=(B.serial A).place _ 0 ++ [_]) rfl (serial_seen _ _ A.latest),
      inheritAt _ _ _ (rs:=B.place _ _) rfl A.latest]
  rfl

def combine : Bank K := fun h d i =>
  (A.eval c (B.eval c x) h d i) - 2 * B.eval c (A.eval c x) h d i

theorem inner_ok : Same k M ((A.inner B m).eval c x) (A.combine B c x) := by
  intro h d i _ hi
  rw [inner,fork_at _ _ _ _ _ _ _ _ _ _ _ hi,serial_eval _ _ _ _ _ _ _ hi,
    serial_eval _ _ _ _ _ _ _ hi]
  have root : (A.serial B).atStep c x 0 = x := old _ _ _ _ _ (Nat.le_refl _)
  rw [root,one_mul,combine]
  grind

theorem shared_eval (h d i : Nat) (hd : d<2^k) (hi : i<M) :
    (A.shared B m).eval c x h d i =
    A.eval c (A.combine B c x) h d i +
      B.eval c (A.eval c (A.eval c x)) h d i := by
  rw [shared,fork_at _ _ _ _ _ _ _ _ _ _ _ hi,kept,post,
    serial_eval _ _ _ _ _ _ _ hi,serial_eval _ _ _ _ _ _ _ hi,
    one_mul,one_mul,A.respect c (A.inner_ok B m c x) h d i hd hi]

#print axioms shared_eval
#print axioms shared_fee
end Port.Box

namespace Port.Box.Body
open Lean.Grind Lean.Grind.Semiring
variable {K : Type} [Ring K] {k m : Nat} (t : Body K k m) (c : K) (w : Nat → K)

def stretch (u : K) (e : Edge K) : Edge K := { e with coeff := u * e.coeff }
def output := { t.last with edges := fun i => (t.last.edges i).map (stretch (w i)) }

theorem goodOut :
    Good 0 (2^k) (t.init++[t.output w]) 0 (fun _ => m) := by
  suffices ∀ (rs : List (Row K)) (p : Nat) (s : Shape),
      Good 0 (2^k) (rs++[t.last]) p s → Good 0 (2^k) (rs++[t.output w]) p s from
    this _ _ _ t.good
  intro rs p s h
  induction rs generalizing p s with
  | nil =>
    refine ⟨⟨h.1.1,?_⟩,trivial⟩
    intro i hi e he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    exact h.1.2 _ hi u hu
  | cons r rs ih => exact ⟨h.1,ih _ _ h.2⟩

def post : Body K k m := ⟨t.init,t.output w,t.goodOut w,t.size⟩

theorem post_fee : (t.post w).box.fee = t.box.fee := by
  simp only [fee,box,post,append_fee,bill,scans,Row.count,output,List.length_map]

theorem scaleSum (u : K) (x : Store K) (h d : Nat) (es : List (Edge K)) :
    sumEdges (Window.arithmetic c) x h d (es.map (stretch u)) =
    u * sumEdges (Window.arithmetic c) x h d es := by
  induction es with
  | nil => exact (mul_zero _).symm
  | cons e es ih =>
    rw [List.map_cons,sumEdges,sumEdges,ih]
    simp only [Window.arithmetic,stretch,mul_assoc,left_distrib]

theorem post_eval (x : Bank K) (h d i : Nat) :
    (t.post w).box.eval c x h d i = w i * t.box.eval c x h d i := by
  simp only [eval,box,post,run_append,List.length_append,List.length_cons,List.length_nil,
    Nat.zero_add,newest,Row.eval,output,t.ordinary,ite_true,scaleSum]

def flank (pre : Nat → K) := (t.post w).box.weigh pre

theorem flank_fee (pre : Nat → K) : (t.flank w pre).fee = t.box.fee := by
  rw [flank,weigh_fee,post_fee]

theorem flank_eval (pre : Nat → K) (x : Bank K) (h d i : Nat)
    (hd : d < 2^k) (hi : i < m) :
    (t.flank w pre).eval c x h d i = w i * t.box.eval c (times pre x) h d i := by
  rw [flank,weigh_eval _ _ _ (t.post w).pos _ _ _ _ hd hi,post_eval]
#print axioms flank_eval
#print axioms flank_fee
end Port.Box.Body

namespace Port.Box.Tri
open Lean.Grind Lean.Grind.Semiring OccupiedCube
variable {K : Type} [Ring K] {k m D : Nat} {U : Box K k m}

def takeAt (d l r : Nat) := (l+r)%2 = d%2
instance (d l r : Nat) : Decidable (takeAt d l r) := inferInstanceAs (Decidable ((l+r)%2 = d%2))

def count (d l : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if takeAt d l n then 1 else 0) + count d l n

def sparse (U : Box K k m) (d l i : Nat) (w : Nat → K) : Nat → List (Edge K)
  | 0 => []
  | n+1 => if takeAt d l n then ⟨index U n,i,w n,0⟩ :: sparse U d l i w n
           else sparse U d l i w n

omit [Ring K] in
theorem sparse_length (U : Box K k m) (d l i : Nat) (w : Nat → K) (n : Nat) :
    (sparse U d l i w n).length = count d l n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sparse,count];split <;> simp [ih,Nat.add_comm]

omit [Ring K] in
theorem sparse_edge (U : Box K k m) (d l i : Nat) (w : Nat → K) (n : Nat)
    (e : Edge K) (h : e ∈ sparse U d l i w n) :
    ∃ r, r < n ∧ e = ⟨index U r,i,w r,0⟩ := by
  induction n with
  | zero => cases h
  | succ n ih =>
    rw [sparse] at h
    have lower (a : e ∈ sparse U d l i w n) := ih a
    split at h
    · rcases List.mem_cons.mp h with z|z
      · exact ⟨n,Nat.lt_succ_self _,z⟩
      · obtain ⟨r,hr,u⟩ := lower z;exact ⟨r,by omega,u⟩
    · obtain ⟨r,hr,u⟩ := lower h;exact ⟨r,by omega,u⟩

namespace Trace
variable (t : Trace U D) (hm : 0 < m) (w : Nat → Nat → K) (j : Nat)

def carry (i : Nat) : List (Edge K) :=
  if j=0 then [] else [⟨t.plan.rows.length,i,1,0⟩]

def line : Row K where
  size := m
  width := 0
  positive := hm
  aligned := Nat.one_dvd _
  edges i := t.carry j i ++ sparse U D (D-j) i (w i) (j+1)

theorem valid (hj : j ≤ D) :
    (t.line hm w j).Valid t.plan.rows.length (finalSize t.plan.rows 0 (fun _ => m)) 0 (2^k) := by
  refine ⟨.inl rfl,?_⟩
  intro i hi e he
  change i < m at hi
  have a {q : Nat} {z : K} (u : t.plan.seen q) (v : e = ⟨q,i,z,0⟩) :
      e.src ≤ t.plan.rows.length ∧ e.rank < finalSize t.plan.rows 0 (fun _ => m) e.src ∧
      e.mask < 2^k := by
    subst e
    exact ⟨u.1,by rw [u.2];exact hi,Nat.pow_pos (by decide)⟩
  rcases List.mem_append.mp he with h|h
  · unfold carry at h
    split at h
    · cases h
    · exact a t.plan.latest (List.mem_singleton.mp h)
  · obtain ⟨r,hr,u⟩ := sparse_edge _ _ _ _ _ _ _ h
    exact a (t.known r (by omega)) u

def append (hj : j ≤ D) : Trace U D where
  plan := {
    rows := t.plan.rows ++ [t.line hm w j]
    good := append_good t.plan.good (by rw [Nat.zero_add];exact ⟨t.valid hm w j hj,trivial⟩)
    square := by simp [append_size,finalSize,put,line]
  }
  extra := t.extra ++ [t.line hm w j]
  extended := by rw [← List.append_assoc,← t.extended]

def charge (D j : Nat) := 1 + ((if j=0 then 0 else 1) + count D (D-j) (j+1))

theorem fee (hj : j ≤ D) :
    (t.append hm w j hj).plan.fee = t.plan.fee + m*charge D j := by
  have sz (i : Nat) : (t.carry j i).length = (if j=0 then 0 else 1) := by
    unfold carry;split <;> rfl
  simp only [Box.fee,append,append_fee,bill,scans,line,Row.count,List.length_append,sz,
    sparse_length,total_const,Nat.one_mul,Nat.add_zero,charge,Nat.mul_add,Nat.mul_one]
#print axioms fee
end Trace
end Port.Box.Tri

namespace Port.Box.Tri
open Lean.Grind Lean.Grind.Semiring OccupiedCube
attribute [local instance] Lean.Grind.Ring.intCast
variable {K : Type} [Ring K] {k m : Nat}
  (U : Box K k m) (hm : 0 < m) (D : Nat) (a : Triangle.Table) (v : Nat → K)

def weights (j i r : Nat) := v i * Int.cast (a (D-j) r)

def build : (j : Nat) → j ≤ D → Trace U D
  | 0, h => (Trace.start U D).append hm (weights D a v 0) 0 h
  | j+1, h => (build j (by omega)).more.append hm (weights D a v (j+1)) (j+1) h

def plan := (build U hm D a v D (Nat.le_refl _)).plan

def overhead (D : Nat) : Nat → Nat
  | 0 => Trace.charge D 0
  | j+1 => overhead D j + Trace.charge D (j+1)

theorem build_fee (j : Nat) (hj : j ≤ D) :
    (build U hm D a v j hj).plan.fee = (D+j)*U.fee + m*overhead D j := by
  induction j with
  | zero =>
    rw [build,Trace.fee,overhead]
    exact congrArg (· + _) (up_fee U D)
  | succ j ih =>
    rw [build,Trace.fee,Trace.more,serial_fee,ih,overhead,Nat.mul_add,← Nat.add_assoc D j 1,
      Nat.succ_mul]
    omega

set_option maxRecDepth 4096 in
theorem local_cost : overhead 35 35 = 413 := by decide

theorem price : (plan U hm 35 a v).fee = 70*U.fee + m*413 := by
  rw [plan,build_fee,local_cost]

namespace Trace
variable {U D} (t : Trace U D) (c : K) (x : Bank K) (h d i : Nat) (hi : i < m)

theorem reads (w : Nat → Nat → K) (j : Nat) (hj : j ≤ D) :
    (t.append hm w j hj).plan.eval c x h d i =
      (if j=0 then 0 else t.plan.eval c x h d i) +
      sumEdges (Window.arithmetic c) (t.plan.atStep c x) h d
        (sparse U D (D-j) i (w i) (j+1)) := by
  simp only [Box.eval,append,run_append,List.length_append,List.length_cons,
    List.length_nil,Nat.zero_add,newest,line,Row.eval,ite_true,carry]
  split
  · rw [List.nil_append,AddCommMonoid.zero_add];rfl
  · rw [List.cons_append,sumEdges]
    simp only [Nat.xor_zero,Window.arithmetic,one_mul]
    rfl

theorem dot (ha : Parity.Supported D a) (l n : Nat) (hn : n ≤ D+1) :
    sumEdges (Window.arithmetic c) (t.plan.atStep c x) h d
      (sparse U D l i (fun r => v i * Int.cast (a l r)) n) =
      v i * Triangle.sum (fun r => Int.cast (a l r) * (up U r).eval c x h d i) n := by
  induction n with
  | zero => rw [Triangle.sum,mul_zero];rfl
  | succ n ih =>
    rw [sparse,Triangle.sum,left_distrib]
    split
    · rw [sumEdges,ih (by omega)]
      simp only [Nat.xor_zero,Window.arithmetic,mul_assoc,t.power c x n (by omega)]
      rw [add_comm]
    · next bad =>
      have z : a l n = 0 := by
        by_cases e : a l n = 0
        · exact e
        · exact False.elim (bad (ha l n e).2)
      rw [z,Ring.intCast_zero,zero_mul,mul_zero,add_zero,ih (by omega)]

end Trace
#print axioms price
end Port.Box.Tri

namespace Port.Box.Tri
open Lean.Grind Lean.Grind.Semiring OccupiedCube Graph
attribute [local instance] Lean.Grind.Ring.intCast
variable {K X : Type} [Ring K] {k m : Nat} (c : K) (h d : Nat) (rank : X → Nat)
def line (x : Bank K) := fun z => x h d (rank z)

def Acts (B : Op K X) (U : Box K k m) :=
  ∀ x : Bank K, line h d rank (U.eval c x) = B.app (line h d rank x)

variable {c h d rank} {B V : Op K X} {U : Box K k m}
  (safe : ∀ z, rank z < m) (act : Acts c h d rank B U)
  (v : Nat → K) (diag : ∀ x z, V.app x z = v (rank z)*x z)

include safe act in
theorem serial {Y : Op K X} {q : Box K k m} (e : Acts c h d rank Y q) :
    Acts c h d rank (B*Y) (q.serial U) := by
  intro x
  rw [Op.mul_apply,← e x,← act (q.eval c x)]
  funext z
  exact serial_eval _ _ _ _ _ _ _ (safe z)

include safe act in
theorem powers (r : Nat) :
    Acts c h d rank (Triangle.inputs B 1 r) (up U r) := by
  induction r with
  | zero => intro x;funext z;exact (Op.one_apply ..).symm
  | succ r ih => exact serial safe act ih

theorem appSum (u : Nat → Op K X) (n : Nat) (x : X → K) (z : X) :
    (Triangle.sum u n).app x z = Triangle.sum (fun r => (u r).app x z) n := by
  induction n with
  | zero => exact Op.zero_apply ..
  | succ n ih => rw [Triangle.sum,Triangle.sum,Op.add_apply,ih]

variable {D : Nat} (a : Triangle.Table) (ha : Parity.Supported D a)
  (hm : 0 < m)

include safe act diag in
theorem row_eq (x : Bank K) (z : X) (l n : Nat) :
    (Triangle.row a B V 1 l n).app (line h d rank x) z =
    v (rank z) * Triangle.sum (fun r =>
      Int.cast (a l r) * (up U r).eval c x h d (rank z)) n := by
  rw [Triangle.row,Op.mul_apply,diag,appSum]
  apply congrArg (v (rank z) * ·)
  apply Triangle.sum_congr
  intro r _
  have e := congrFun (powers safe act r x) z
  exact congrArg (fun y : K => Int.cast (a l r) * y) e.symm

include safe act diag ha in
theorem sound_step (j : Nat) (hj : j ≤ D) :
    Acts c h d rank (Triangle.descend D a B V 1 j) (build U hm D a v j hj).plan := by
  induction j with
  | zero =>
    intro x
    funext z
    simp only [line,build,Trace.reads,ite_true,AddCommMonoid.zero_add,Nat.sub_zero,
      Triangle.descend]
    exact ((Trace.start U D).dot a v c x h d (rank z) ha D 1 (by omega)).trans
      (row_eq safe act v diag a x z D 1).symm
  | succ j ih =>
    intro x
    funext z
    let t := build U hm D a v j (by omega)
    have p := congrFun (serial safe act (ih (by omega)) x) z
    change t.more.plan.eval c x h d (rank z) = _ at p
    simp only [line,build,Trace.reads,Nat.succ_ne_zero,ite_false,
      Triangle.descend,Op.add_apply]
    exact congr (congrArg (· + ·) p)
      ((t.more.dot a v c x h d (rank z) ha (D-(j+1)) (j+2) (by omega)).trans
        (row_eq safe act v diag a x z _ _).symm)

include safe act diag ha in
theorem sound : Acts c h d rank (Triangle.eval D a B V) (plan U hm D a v) := by
  have e := sound_step safe act v diag a ha hm D (Nat.le_refl _)
  rw [Triangle.horner,mul_one] at e
  exact e
#print axioms sound
end Port.Box.Tri

namespace Port.Box.Tri
open Lean.Grind Lean.Grind.Semiring Lean.Grind.Ring OccupiedCube
attribute [local instance] Lean.Grind.Ring.intCast




def scaled (d l r : Nat) := (2:Int)^(d-(l+r)) * Parity.coeff d d l r

theorem supported (d : Nat) : Parity.Supported d (scaled d) := by
  intro l r h
  apply Parity.support d d l r
  intro e
  simp [scaled,e] at h

variable {R : Type} [Ring R]
theorem merge (x y : R) (a b : Int) :
    Int.cast a * x * (Int.cast b * y) = Int.cast (a*b) * (x*y) := by
  rw [intCast_mul,mul_assoc,← mul_assoc x,← intCast_mul_comm,mul_assoc,mul_assoc]

theorem powers2 (B : R) (n : Nat) :
    (2*B)^n = Int.cast ((2:Int)^n) * B^n := by
  induction n with
  | zero => rw [pow_zero (2*B),pow_zero B,Int.pow_zero,intCast_one,mul_one]
  | succ n ih =>
    rw [pow_succ (2*B),ih,pow_succ B,Int.pow_succ,← merge,intCast_ofNat]

theorem scaledTerm (B V : R) (d l r : Nat) (h : l+r ≤ d) :
    Int.cast (scaled d l r) * ((2*B)^l * V * (2*B)^r) =
    Int.cast ((2:Int)^d) * (Int.cast (Parity.coeff d d l r) * (B^l * V * B^r)) := by
  have eq : scaled d l r * ((2:Int)^l * 2^r) = 2^d * Parity.coeff d d l r := by
    rw [scaled,← Int.pow_add,Int.mul_assoc,Int.mul_comm (Parity.coeff _ _ _ _),← Int.mul_assoc,
      ← Int.pow_add,Nat.sub_add_cancel h]
  rw [powers2,powers2,mul_assoc (Int.cast _ : R) (B^l) V,merge,
    ← mul_assoc (Int.cast _ : R) (Int.cast _) _,← intCast_mul,eq,intCast_mul,mul_assoc]

theorem rescale (B V : R) (d : Nat) :
    Triangle.eval d (scaled d) (2*B) V =
      Int.cast ((2:Int)^d) * Triangle.eval d (Parity.coeff d d) B V := by
  rw [Triangle.eval,Triangle.eval,← Triangle.sum_left]
  apply Triangle.sum_congr
  intro l hl
  rw [← Triangle.sum_left]
  apply Triangle.sum_congr
  intro r hr
  exact scaledTerm B V d l r (by omega)

#print axioms rescale
end Port.Box.Tri

namespace Port.Box.Tri
open Lean.Grind Lean.Grind.Semiring Lean.Grind.Ring OccupiedCube OccupiedCube.Parity
  OccupiedCube.Physical Graph
attribute [local instance] Lean.Grind.Ring.intCast
variable {K : Type} [Ring K] {k m : Nat} (t : Body K k m)
  (N : Nat) (read : Nat → Word) {rank : Word → Nat}
  {c : K} {h d : Nat}


def letter : Box K k m :=
  t.flank (fun i => Int.cast (q N (read i))) (fun i => Int.cast (p N (read i)))

theorem letter_fee : (letter t N read).fee = t.box.fee := t.flank_fee _ _

def Aligned (rank : Word → Nat) := ∀ z i, i<N → read (rank z) i = z i

theorem count_eq (ok : Aligned N read rank) (z : Word) :
    Parity.count (read (rank z)) N = Parity.count z N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Parity.count,Parity.count,ih (fun y i hi => ok y i (by omega)),ok z N (by omega)]

theorem signed (ok : Aligned N read rank) (safe : ∀ z, rank z < m) (hc : c+c=1)
    (hd : d < 2^k) (bare : Acts c h d rank (C N) t.box) :
    Acts c h d rank (2*generator c N) (letter t N read) := by
  rw [link c hc N]
  intro x
  let w := fun i => (Int.cast (p N (read i)) : K)
  have enter : line h d rank (times w x) = (diag (p N)).app (line h d rank x) := by
    funext z
    simp only [line,times,w,diag,p,count_eq N read ok]
  funext z
  have b := congrFun (bare (times w x)) z
  rw [enter] at b
  rw [Op.mul_apply,Op.mul_apply]
  change (letter t N read).eval c x h d (rank z) =
    Int.cast (q N z) * (C N).app _ z
  rw [letter,t.flank_eval _ _ _ _ _ _ _ hd (safe z)]
  have e : q N (read (rank z)) = q N z := by rw [q,q,count_eq N read ok]
  rw [e]
  exact congrArg (Int.cast (q N z) * ·) b

def parity (x : Word) (w : K) : List Nat → K
  | [] => w
  | i::is => Int.cast (Physical.z i x) * parity x w is

theorem parity_eq (s : List Nat) (w : K) (y : Word → K) (x : Word) :
    (Rotation.product Z (Op.scalar w) s).app y x = parity x w s * y x := by
  induction s with
  | nil => rfl
  | cons i is ih =>
    change Int.cast (Physical.z i x) * (Rotation.product Z (Op.scalar w) is).app y x = _
    rw [ih,parity,mul_assoc]

theorem parity_read (ok : Aligned N read rank) (s : List Nat) (w : K)
    (bound : ∀ i ∈ s, i<N) (x : Word) : parity (read (rank x)) w s = parity x w s := by
  induction s with
  | nil => rfl
  | cons i is ih =>
    rw [parity,parity,ih (fun j hj => bound j (List.mem_cons_of_mem _ hj))]
    simp only [Physical.z,ok x i (bound _ (List.mem_cons_self ..))]
#print axioms signed
end Port.Box.Tri

namespace Port.Box.Tri
open Lean.Grind Lean.Grind.Semiring Lean.Grind.Ring OccupiedCube OccupiedCube.Parity
  OccupiedCube.Physical Graph
attribute [local instance] Lean.Grind.Ring.intCast
variable {K : Type} [Ring K] {k m : Nat} (t : Body K k m)
  (N : Nat) (read : Nat → Word) {rank : Word → Nat}
  (tags : Nat → Nat → List Nat) (wt : Nat → Nat → K) (r : Nat)
  {c : K} {h d : Nat}

def value (i : Nat) :=
  Triangle.sum (fun j => parity (read i) (wt i j) (tags i j)) r

def selector : Box K k m :=
  plan (letter t N read) (t.size ▸ t.last.positive) 35 (scaled 35) (value read tags wt r)

theorem exact_fee : (selector t N read tags wt r).fee = 70*t.box.fee + m*413 := by
  rw [selector,price,letter_fee]

def factor : Int := 2^35 * Triangle.factorial 35

variable (sets : Nat → List Nat) (weights : Nat → K)
  (ok : Aligned N read rank)
  (short : ∀ j, j<r → ∀ i ∈ sets j, i<N)
  (fixed : ∀ z j, j<r → tags (rank z) j = sets j ∧ wt (rank z) j = weights j)

include ok short fixed in
theorem diagonal (y : Word → K) (z : Word) :
    (Rotation.bank Z (fun j => Op.scalar (weights j)) sets r).app y z =
      value read tags wt r (rank z)*y z := by
  rw [Rotation.bank,applySum,value,← Triangle.sum_right]
  apply Triangle.sum_congr
  intro j hj
  rw [parity_eq,(fixed z j hj).1,(fixed z j hj).2,parity_read N read ok _ _ (short j hj)]

include ok short fixed in
theorem realize (width : ∀ j, j<r → (sets j).length = 35)
    (safe : ∀ z, rank z < m) (hc : c+c=1) (hd : d < 2^k)
    (bare : Acts c h d rank (C N) t.box) :
    Acts c h d rank (Int.cast factor * Rotation.bank X (fun j => Op.scalar (weights j)) sets r)
      (selector t N read tags wt r) := by
  have u := signed t N read ok safe hc hd bare
  have v := diagonal N read tags wt r sets weights ok short fixed
  have a := sound safe u _ v (scaled 35) (supported 35) (t.size ▸ t.last.positive)
  have g := Rotation.weighted 35 r sets (generator c N) Z X (fun j => Op.scalar (weights j))
    width (fun j hj => rotates_on c hc N _ (short j hj))
    (fun j _ => weight_commute c _ hc N)
  rw [rescale,g,← mul_assoc,← intCast_mul] at a
  exact a

include ok short fixed in
theorem occupied (width : ∀ j, j<r → (sets j).length = 35)
    (safe : ∀ z, rank z < m) (hc : c+c=1) (hd : d < 2^k)
    (bare : Acts c h d rank (C N) t.box) (x : Bank K) (z : Word) :
    (selector t N read tags wt r).eval c x h d (rank z) =
      Int.cast factor * Triangle.sum
       (fun j => weights j * x h d (rank (Geometry.change z (sets j)))) r := by
  suffices ∀ u : Box K k m, Acts c h d rank
      (Int.cast factor * Rotation.bank X (fun j => Op.scalar (weights j)) sets r) u →
      u.eval c x h d (rank z) =
      Int.cast factor * Triangle.sum
       (fun j => weights j * x h d (rank (Geometry.change z (sets j)))) r from
    this _ (realize t N read tags wt r sets weights ok short fixed width safe hc hd bare)
  intro u hu
  have a := congrFun (hu x) z
  refine a.trans ?_
  change Int.cast factor * (Rotation.bank X (fun j => Op.scalar (weights j)) sets r).app
    (line h d rank x) z = _
  rw [Rotation.bank,applySum]
  apply congrArg (Int.cast factor * ·)
  exact Triangle.sum_congr _ (fun j _ => toggled (sets j) (weights j) (line h d rank x) z)
#print axioms occupied
#print axioms exact_fee
end Port.Box.Tri

namespace OccupiedCube.Dense.Arms
open Graph.Signed Price Spectators Collector
variable (n : Nat)

def digits : Codec (Nat → Cell) :=
  Codec.bank ((Codec.nat (m n) (mpos n)).pair (Codec.nat 2 (by decide))) (0,0) (m n)

theorem dim : (digits n).size = volume (m n-1) := by
  rw [digits,Codec.bank_size,volume_eq,Nat.sub_add_cancel (mpos n)]
  change (m n * 2)^(m n) = _
  rw [Nat.mul_comm]

def decode (a r : Nat) : Chart :=
  (List.ofFn (fun i : Fin (m n) => (digits n).read r i.val),a)

def encode (p : Chart) : Fin (volume (m n-1)) :=
  ⟨((digits n).rank (atCell p)).val,by rw [← dim];exact ((digits n).rank _).isLt⟩

theorem read_cell (a r j : Nat) (hj : j < m n) :
    atCell (decode n a r) j = (digits n).read r j := by
  have h : j < (decode n a r).1.length := by simpa [decode] using hj
  rw [atCell,List.getElem?_eq_getElem h]
  simp [decode]

theorem within {a r : Nat} (ha : a < 6) (hr : r < volume (m n-1)) :
    Within (m n-1) (decode n a r) := by
  rw [Within,Nat.sub_add_cancel (mpos n)]
  refine ⟨List.length_ofFn,ha,?_⟩
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  have ok := (Codec.bank_ok ..).mp ((digits n).valid r (by rwa [dim]))
  have q := ok.1 _ i.isLt
  exact ⟨Nat.le_pred_of_lt q.1,q.2⟩

theorem fit {p : Chart} (hp : Within (m n-1) p) : (digits n).ok (atCell p) := by
  rw [digits,Codec.bank_ok]
  have len := hp.1
  rw [Nat.sub_add_cancel (mpos n)] at len
  constructor
  · intro i hi
    have h : i < p.1.length := by omega
    have z := hp.2.2 _ (List.getElem_mem h)
    rw [atCell,List.getElem?_eq_getElem h]
    exact ⟨show p.1[i].1 < m n from by have := mpos n;omega,z.2⟩
  · intro i hi
    rw [atCell,List.getElem?_eq_none (by omega)]
    rfl

theorem back {p : Chart} (hp : Within (m n-1) p) : decode n p.2 (encode n p).val = p := by
  have len := hp.1
  rw [Nat.sub_add_cancel (mpos n)] at len
  refine Prod.ext ?_ rfl
  apply List.ext_getElem
  · rw [len];exact List.length_ofFn
  intro i _ h
  change (List.ofFn (fun j : Fin (m n) => (digits n).read _ j.val))[i] = _
  simp only [encode,List.getElem_ofFn,(digits n).read_rank _ (fit n hp),atCell,
    List.getElem?_eq_getElem h,Option.getD_some]

theorem forth {a r : Nat} (ha : a < 6) (hr : r < volume (m n-1)) :
    (encode n (decode n a r)).val = r := by
  have lt : r < (digits n).size := by rwa [dim]
  have e : atCell (decode n a r) = (digits n).read r := by
    funext j
    by_cases h : j < m n
    · exact read_cell n a r _ h
    have w := (Codec.bank_ok ..).mp ((digits n).valid r lt)
    have y := (Codec.bank_ok ..).mp (fit n (within n ha hr))
    exact (y.2 j (by omega)).trans (w.2 j (by omega)).symm
  simp only [encode,e]
  exact (digits n).rank_read _ lt
#print axioms back
end OccupiedCube.Dense.Arms

namespace OccupiedCube.Dense.Arms
open Lean.Grind Lean.Grind.Semiring Port
variable {K : Type} [Ring K] {M k : Nat}

structure Endpoint (K : Type) [Ring K] (M : Nat) where
  atRank : Nat → Nat
  sign : Nat → K
  valid : ∀ i, i < M → atRank i < M
  inv : ∀ i, i < M → atRank (atRank i) = i
  fixed : ∀ i, i < M → sign (atRank i) = sign i
  square : ∀ i, i < M → sign i * sign i = 1

namespace Endpoint
variable (e : Endpoint K M) (b : Box K k M)

def map : Port.Chart.Map := ⟨e.atRank,fun _ => 0⟩
def view (x : Bank K) : Bank K := fun h d i => e.sign (e.atRank i) * x h d (e.atRank i)

theorem fits (k : Nat) : Port.Chart.Fits e.map M k :=
  fun i hi => ⟨e.valid i hi,Nat.pow_pos (by decide)⟩

def inverse : Port.Chart.Inverse e.map M where
  back := e.atRank
  forward := e.valid
  reverse := e.valid
  pair i j hi hj := by
    constructor
    · rintro rfl;exact (e.inv i hi).symm
    · rintro rfl;exact (e.inv j hj).symm

omit [Ring K] in
def body (h : b.rows ≠ []) : Box.Body K k M := by
  let rs := b.rows
  have q := Program.finalPair h
  refine ⟨rs.dropLast,rs.getLast h,by rw [q];exact b.good,?_⟩
  have u := Box.endSize rs.dropLast (rs.getLast h) 0 (fun _ => M)
  have z : rs.dropLast.length+1=rs.length := by
    rw [List.length_dropLast];have : 0 < rs.length := List.length_pos_iff.mpr h;omega
  rw [Nat.zero_add,z] at u
  unfold rs at u
  rw [q] at u;exact u.symm.trans b.square

omit [Ring K] in
theorem equal (h : b.rows ≠ []) : (body b h).box = b := by
  have a : (body b h).box.rows = b.rows := Program.finalPair h
  exact (show ∀ p q : Box K k M, p.rows=q.rows → p=q from by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ u;cases u;rfl) _ _ a

def moved (h : b.rows ≠ []) :=
  (body b h).rechart e.map e.map (e.fits k) (e.fits k)

theorem live (h : b.rows ≠ []) : (e.moved b h).rows ≠ [] := by
  simp [moved,Box.Body.rechart,Port.Chart.wrap]

def apply : Box K k M :=
  if h : b.rows ≠ [] then (body (e.moved b h) (e.live b h)).flank e.sign e.sign else b

theorem fee : (e.apply b).fee = b.fee := by
  unfold apply
  split
  · rw [Box.Body.flank_fee,equal,moved,Box.Body.fee_eq _ _ _ e.inverse,equal]
  · rfl

theorem eval (c : K) (x : Bank K) (h d i : Nat) (hd : d < 2^k) (hi : i < M) :
    (e.apply b).eval c x h d i = e.view (b.eval c (e.view x)) h d i := by
  unfold apply
  split
  · rw [Box.Body.flank_eval _ _ _ _ _ _ _ _ hd hi,equal,moved,
      Box.Body.read _ _ _ _ _ _ _ _ hd hi,equal]
    have z : e.map.view (Box.times e.sign x) = e.view x := by
      funext a v j
      simp [Port.Chart.Map.view,map,Box.times,view]
    rw [z];simp only [Port.Chart.Map.view,map,Nat.xor_zero,view,e.fixed i hi]
  · next emp =>
    have z : b.rows = [] := by exact Classical.byContradiction emp
    simp only [Box.eval,z,List.length_nil,run,view,e.inv i hi,← mul_assoc,e.fixed i hi,e.square i hi,one_mul]

#print axioms eval
#print axioms fee
end Endpoint
end OccupiedCube.Dense.Arms

namespace OccupiedCube.Dense.Arms
open Graph.Signed Geometry Price Lean.Grind Lean.Grind.Semiring Triangle
variable {K : Type} [Ring K] {n k D : Nat} {c : K}

abbrev Wide := Nat × Full
def Valid (n : Nat) (z : Wide) := z.1 < 6 ∧ (chart n).ok z.2
def rank (n : Nat) (z : Wide) := z.1*(chart n).size + ((chart n).rank z.2).val
def read (n i : Nat) : Wide := (i/(chart n).size,(chart n).read (i%(chart n).size))

theorem read_rank {z : Wide} (hz : Valid n z) : read n (rank n z) = z := by
  rw [read,rank,Port.div_at _ ((chart n).rank z.2).isLt,Port.mod_at _ ((chart n).rank z.2).isLt,
    (chart n).read_rank _ hz.2]

theorem rank_ok {z : Wide} (hz : Valid n z) : rank n z < 6*(chart n).size :=
  Port.below hz.1 ((chart n).rank _).isLt

theorem inRange {i : Nat} (hi : i < 6*(chart n).size) : Valid n (read n i) :=
  ⟨(Nat.div_lt_iff_lt_mul (chart n).pos).mpr hi,
    (chart n).valid _ (Nat.mod_lt _ (chart n).pos)⟩

theorem rank_read (i : Nat) : rank n (read n i) = i := by
  simp only [rank,read,(chart n).rank_read _ (Nat.mod_lt _ (chart n).pos)]
  rw [Nat.mul_comm,Nat.div_add_mod]

structure Guard (K : Type) [Ring K] (n : Nat) where
  step : Wide → Wide
  scale : Wide → K
  stays : ∀ z, Valid n z → Valid n (step z)
  inv : ∀ z, Valid n z → step (step z) = z
  fixed : ∀ z, Valid n z → scale (step z) = scale z
  sq : ∀ z, Valid n z → scale z * scale z = 1

def jump (q : Axis) (z : Wide) (i j : Nat) : Wide := (z.1,q.lane z.2 i j)

theorem jump_ok {z : Wide} (hz : Valid n z) (q : Axis) {i j : Nat}
    (hi : i<m n) (hj : j<q.stride n) : Valid n (jump q z i j) := by
  refine ⟨hz.1,?_⟩
  change (chart n).ok (q.lane z.2 i j)
  rw [← q.identify n z.2 hz.2 i j hj]
  have u := q.valid n _ (divided n _ hz.2).1
  have v : pack (q.stride n) j i < q.width n := by
    rw [q.height,Nat.mul_comm];exact pack_lt hj hi
  let r := q.roll (splitAt n z.2)
  let t : Grid := (r.1,Parity.toggle r.2 (pack (q.stride n) j i))
  exact (reunited n _ (q.back n t ⟨u.1,Codec.flip_ok u.2 v⟩)).1

namespace Guard
variable (g : Guard K n)
def endpt : Endpoint K (6*(chart n).size) where
  atRank i := rank n (g.step (read n i))
  sign i := g.scale (read n i)
  valid _ hi := rank_ok (g.stays _ (inRange hi))
  inv i hi := by
    rw [read_rank (g.stays _ (inRange hi)),g.inv _ (inRange hi),rank_read]
  fixed _ hi := by rw [read_rank (g.stays _ (inRange hi)),g.fixed _ (inRange hi)]
  square _ hi := g.sq _ (inRange hi)

theorem view {z : Wide} (hz : Valid n z) (x : Port.Bank K) (p d : Nat) :
    g.endpt.view x p d (rank n z) = g.scale z * x p d (rank n (g.step z)) := by
  simp only [Endpoint.view,endpt,read_rank hz,read_rank (g.stays z hz),g.fixed _ hz]

variable (u : Supply n c k D) (q : Axis)
def emit := g.endpt.apply (u.six q)
theorem fee : (g.emit u q).fee = (u.six q).fee := g.endpt.fee _

theorem evaluate {z : Wide} (hz : Valid n z) (x : Port.Bank K) (p d : Nat) (hd : d < 2^k) :
    (g.emit u q).eval c x p d (rank n z) =
      sum (fun i => sum (fun j =>
        let y := jump q (g.step z) i j
        g.scale z * (g.scale y * x p d (rank n (g.step y)))) (q.stride n)) (m n) := by
  have he := g.stays z hz
  rw [emit,Endpoint.eval _ _ _ _ _ _ _ hd (rank_ok hz),g.view hz,rank,
    u.six_eval q _ _ _ ⟨_,he.1⟩ _ hd ((chart n).rank _).isLt,
    (chart n).read_rank _ he.2,← sum_left]
  apply sum_congr
  intro i hi
  rw [← sum_left]
  apply sum_congr
  intro j hj
  exact congrArg (g.scale z * ·) (g.view (jump_ok he q hi hj) x p d)
#print axioms evaluate
end Guard
end OccupiedCube.Dense.Arms
end


section
namespace OccupiedCube.Dense.Arms
open Graph.Signed Price Spectators Lean.Grind Lean.Grind.Semiring Collector Triangle
variable {K : Type} [Ring K] {n k D : Nat} {c : K}

def status (n : Nat) (z : Wide) := decode n z.1 z.2.1.rank
def outer (n : Nat) (z : Wide) : Outer.State := (status n z,z.2.1.aux)
def adjust (n : Nat) (z : Wide) (p : Outer.State) : Wide :=
  (p.1.2,⟨(encode n p.1).val,p.2,z.2.1.banks⟩,z.2.2)
def twist (n : Nat) (z : Wide) := adjust n z (Outer.twist (m n-1) (outer n z))

theorem validStatus {z : Wide} (h : Valid n z) : Within (m n-1) (status n z) :=
  within n h.1 ((slice_ok n _).mp h.2.1).1

theorem validTwist {z : Wide} (h : Valid n z) :
    Within (m n-1) (Outer.twist (m n-1) (outer n z)).1 := by
  have u := validStatus h
  refine ⟨List.length_mapIdx.trans u.1,u.2.1,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  rw [show (Outer.twist _ _).1.1[i] = _ from List.getElem_mapIdx ..]
  have lt : i < (status n z).1.length := by simpa [Outer.twist,outer] using hi
  have w := u.2.2 _ (List.getElem_mem lt)
  refine ⟨?_,w.2⟩
  have va : (status n z).1[i].1 < m n := by have := mpos n;omega
  have vb : m n-1 < m n := by have := mpos n;omega
  have e := Nat.xor_lt_two_pow (Nat.lt_of_lt_of_eq va (dyadic n))
    (mask_fits z.2.1.aux i (m n-1) _ (Nat.lt_of_lt_of_eq vb (dyadic n)))
  exact Nat.le_pred_of_lt (Nat.lt_of_lt_of_eq e (dyadic n).symm)

theorem out_twist {z : Wide} (h : Valid n z) :
    outer n (twist n z) = Outer.twist (m n-1) (outer n z) :=
  Prod.ext (back n (validTwist h)) rfl

theorem double (l : Nat) (p : Outer.State) :
    Outer.twist l (Outer.twist l p) = p := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  apply List.ext_getElem
  · simp [Outer.twist]
  intro i _ _
  simp [Outer.twist,Nat.xor_assoc]

def control (K : Type) [Ring K] (n : Nat) : Guard K n where
  step := twist n
  scale _ := 1
  stays z h :=
    ⟨h.1,(slice_ok n _).mpr ⟨(encode n _).isLt,((slice_ok n _).mp h.2.1).2⟩,h.2.2⟩
  inv z h := by
    change adjust n (twist n z) (Outer.twist (m n-1) (outer n (twist n z))) = _
    rw [out_twist h,double]
    have he := forth n h.1 ((slice_ok n _).mp h.2.1).1
    simp only [adjust,outer,status,he];rfl
  fixed _ _ := rfl
  sq _ _ := one_mul _

theorem tagged {z : Wide} (hz : Valid n z) {i j : Nat} (_hi : i<m n) (hj : j<m n-1) :
    twist n (jump .control (twist n z) i j) =
      adjust n z (Collector.pulse (status n z) i (j+1),Collector.flip z.2.1.aux i (j+1)) := by
  let p := outer n z
  let y := jump .control (twist n z) i j
  have w : outer n y = Outer.update i (j+1) (Outer.twist (m n-1) p) :=
    congrArg (Outer.update i (j+1)) (out_twist hz)
  change adjust n y (Outer.twist _ (outer n y)) = _
  rw [w,Outer.twist_update _ _ _ (by omega) (by omega)];rfl

def ctrl (u : Supply n c k D) := (control K n).emit u .control

theorem ctrl_eval (u : Supply n c k D) {z : Wide} (hz : Valid n z)
    (x : Port.Bank K) (p d : Nat) (hd : d < 2^k) :
    (ctrl u).eval c x p d (rank n z) = sum (fun i => sum (fun j =>
      x p d (rank n (adjust n z (Collector.pulse (status n z) i (j+1),
        Collector.flip z.2.1.aux i (j+1))))) (m n-1)) (m n) := by
  rw [ctrl,Guard.evaluate _ _ _ hz _ _ _ hd]
  apply sum_congr
  intro i hi
  apply sum_congr
  intro j hj
  simp only [control,one_mul,tagged hz hi hj]

#print axioms ctrl_eval
end OccupiedCube.Dense.Arms

namespace OccupiedCube.Dense.Arms
open Parity Copies Graph Lean.Grind Lean.Grind.Semiring
variable {K : Type} [Ring K] (Q : Nat) (p : Chart)
abbrev Cells := Nat → Local
def setting (i : Nat) := settings Q (Collector.atCell p i).1

def mask (bs : Cells) (i j : Nat) :=
  let t := Rows.home Q j
  (setting Q p i).1 t && (bs i).2 t && Geometry.parity (bs i).1 (Rows.label Q j)
def flag (bs : Cells) (i : Nat) :=
  Rows.signMask (setting Q p i).2 (blank,bs i) (Q^7)

def shifts (bs : Cells) : Nat → Word
  | 0 => blank
  | n+1 => fun j => xor (shifts bs n j) (mask Q p bs n j)
def flags (bs : Cells) : Nat → Bool
  | 0 => false
  | n+1 => xor (flags bs n) (flag Q p bs n)

def sign (K : Type) [Ring K] (b : Bool) : K := if b then -1 else 1
theorem mul_sign (b a : Bool) : sign K b * sign K a = sign K (xor b a) := by
  cases b <;> cases a <;> simp [sign,Ring.neg_mul,Ring.mul_neg,one_mul];grind

def add (w : Word) (s : State) : State := (fun i => xor (s.1 i) (w i),s.2)
def each (i : Nat) (s : State) := add (mask Q p s.2 i) s
def all (n : Nat) (s : State) := add (shifts Q p s.2 n) s

theorem local_state (i : Nat) (s : State) :
    Copies.put i s (Rows.xorRows Q (setting Q p i).1 (view i s)) = each Q p i s := by
  refine Prod.ext rfl ?_
  funext j
  change (if j=i then s.2 i else s.2 j) = _
  split
  · next h => subst j;rfl
  · rfl

theorem local_action (i : Nat) (x : State → K) (s : State) :
    (switch Q p i).app x s = sign K (flag Q p s.2 i) * x (each Q p i s) := by
  rw [switch,pin_swap]
  simp only [lift,Op.mul_apply,Rows.phase,Rows.pull]
  have z := mask_eq (setting Q p i).2 (view i s) (blank,s.2 i) rfl (Q^7)
  unfold setting at z
  have w := local_state Q p i s
  unfold setting at w
  rw [z,w]
  unfold flag sign setting
  split <;> grind

theorem hitL (n : Nat) (s : State) :
    all Q p n (each Q p n s) = all Q p (n+1) s := by
  refine Prod.ext ?_ rfl
  funext j
  simp only [all,each,add,shifts,Bool.xor_assoc]
  rw [Bool.xor_comm (mask _ _ _ _ _)]

theorem hitR (n : Nat) (s : State) :
    each Q p n (all Q p n s) = all Q p (n+1) s := by
  refine Prod.ext ?_ rfl
  funext j
  simp only [all,each,add,shifts,Bool.xor_assoc]

theorem both (n : Nat) (x : State → K) (s : State) :
    (forward (switch Q p) n).app x s = sign K (flags Q p s.2 n) * x (all Q p n s) ∧
    (reverse (switch Q p) n).app x s = sign K (flags Q p s.2 n) * x (all Q p n s) := by
  induction n generalizing x s with
  | zero =>
    have e : all Q p 0 s = s := by
      refine Prod.ext ?_ rfl;funext j;simp [all,add,shifts,blank]
    rw [forward,reverse,Op.one_apply,flags,e,sign,ite_eq_right (by decide),one_mul];exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [forward,reverse,Op.mul_apply,Op.mul_apply,local_action,(ih x _).1,(ih _ s).2,
      local_action,hitL,hitR,← mul_assoc,← mul_assoc,mul_sign,mul_sign]
    simp only [each,all,add,flags,Bool.xor_comm,and_self]

#print axioms both
end OccupiedCube.Dense.Arms

namespace OccupiedCube.Dense.Arms
open Graph Graph.Signed Price Spectators Lean.Grind Lean.Grind.Semiring Triangle Copies Parity
variable {K : Type} [Ring K] {n k D : Nat} {c : K}

def object (z : Wide) : State := (z.2.2,z.2.1.banks)
def combine (n : Nat) (z : Wide) (s : State) : Wide :=
  (z.1,⟨z.2.1.rank,z.2.1.aux,s.2⟩,fun j => if j<n then s.1 j else false)
def delta (n : Nat) (z : Wide) (j : Nat) :=
  if j<n then shifts (Q n) (status n z) z.2.1.banks (m n) j else false
def swapData (n : Nat) (z : Wide) : Wide :=
  (z.1,z.2.1,fun j => xor (z.2.2 j) (delta n z j))
def rowGuard (K : Type) [Ring K] (n : Nat) : Guard K n where
  step := swapData n
  scale z := sign K (flags (Q n) (status n z) z.2.1.banks (m n))
  stays z h := by
    refine ⟨h.1,h.2.1,(Codec.word_ok n _).mpr ?_⟩
    intro j hj
    simp [swapData,delta,Nat.not_lt.mpr hj,(Codec.word_ok n _).mp h.2.2 j hj]
  inv z _ := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j
    change xor (xor _ (delta n z j)) (delta n z j) = _
    simp
  fixed _ _ := rfl
  sq _ _ := by rw [mul_sign];simp [sign]

def toggleState (i j : Nat) (s : State) : State :=
  (s.1,fun t => ((s.2 t).1, Collector.flip (fun a => (s.2 a).2) i j t))
theorem toggle_eq (i j : Nat) (s : State) :
    Copies.put i s (Rows.pureFlip j (view i s)) = toggleState i j s := by
  refine Prod.ext rfl ?_
  funext t
  by_cases ht : t=i
  · subst t;simp [Copies.put,Rows.pureFlip,Copies.view,toggleState];funext b;simp [toggle,Collector.flip,eq_comm]
  · simp [Copies.put,toggleState,ht];refine Prod.ext rfl ?_;funext b;simp [Collector.flip,Ne.symm ht]

theorem rowBank_eval (Q H : Nat) (y : State → K) (s : State) :
    (Copies.rowBank Q H).app y s =
      sum (fun i => sum (fun j => y (toggleState i j s)) (Q^7)) H := by
  rw [rowBank,Copies.eval_sum]
  apply sum_congr;intro i _
  rw [Rows.pureCube,lift_sum,eval_sum]
  simp only [Copies.lift,Rows.pull,toggle_eq]

theorem expand (n : Nat) (p : Chart) (x : State → K) (s : State) :
    (firstPass (Q n) p).app x s = sum (fun i => sum (fun j =>
      let t := toggleState i j (all (Q n) p (m n) s)
      sign K (flags (Q n) p s.2 (m n)) *
        (sign K (flags (Q n) p t.2 (m n)) * x (all (Q n) p (m n) t))) (Q n^7)) (m n) := by
  have hm : Rows.slots (Q n)+1=m n := Nat.sub_add_cancel (mpos n)
  simp only [firstPass,hm,Op.mul_apply]
  rw [(both _ _ _ _ _).1,rowBank_eval,← sum_left]
  apply sum_congr;intro i _
  rw [← sum_left]
  apply sum_congr;intro j _
  rw [(both _ _ _ _ _).2]

theorem realStep {z : Wide} (hz : Valid n z) (i j : Nat) :
    swapData n (jump .rows (swapData n z) i j) =
      combine n z (all (Q n) (status n z) (m n) (toggleState i j
        (all (Q n) (status n z) (m n) (object z)))) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext b
  by_cases h : b<n
  · simp only [combine,swapData,jump,Axis.lane,delta,ite_eq_left h];rfl
  · simp [combine,swapData,jump,Axis.lane,delta,h,(Codec.word_ok n _).mp hz.2.2 b
      (Nat.le_of_not_lt h)]

def row (u : Supply n c k D) := (rowGuard K n).emit u .rows
theorem row_eval (u : Supply n c k D) {z : Wide} (hz : Valid n z)
    (x : Port.Bank K) (p d : Nat) (hd : d < 2^k) :
    (row u).eval c x p d (rank n z) =
      (firstPass (Q n) (status n z)).app (fun s => x p d (rank n (combine n z s))) (object z) := by
  rw [row,Guard.evaluate _ _ _ hz _ _ _ hd,expand]
  apply sum_congr;intro i _
  apply sum_congr;intro j _
  simp only [rowGuard,realStep hz];rfl
#print axioms row_eval
end OccupiedCube.Dense.Arms

namespace OccupiedCube.Dense.Arms
open Graph.Signed Price Spectators Lean.Grind
variable {K : Type} [Ring K] {n k D : Nat} {c : K}
variable (u : Supply n c k D)
theorem control_moves {z : Wide} (hz : Valid n z)
    (x : Port.Bank K) (p d : Nat) (hd : d < 2^k) :
    (ctrl u).eval c x p d (rank n z) =
      (Outer.moves (m n-1)).app (fun y => x p d (rank n (adjust n z y))) (outer n z) := by
  rw [ctrl_eval _ hz _ _ _ hd,Outer.moves,Nat.sub_add_cancel (mpos n)]
  simp only [Outer.runSum];rfl

#print axioms control_moves
end OccupiedCube.Dense.Arms

namespace Port.Box.Tri
open Lean.Grind OccupiedCube OccupiedCube.Parity OccupiedCube.Physical
  OccupiedCube.Dense Graph.Signed
variable {A : Type}
variable (a : Codec A) (n : Nat)
def trim (z : Word) : Word := fun i => if i<n then z i else false
def lineRank (s : A) (z : Word) := ((Dense.flat a n).rank (s,trim n z)).val
def unpack (i : Nat) := ((Dense.flat a n).read i).2

theorem bound (s : A) (z : Word) : lineRank a n s z < (Dense.flat a n).size := ((Dense.flat a n).rank _).isLt

theorem trim_read {s : A} (hs : a.ok s) (z : Word) :
    (Dense.flat a n).read (lineRank a n s z) = (s,trim n z) := by
  apply (Dense.flat a n).read_rank
  refine ⟨hs,(Codec.word_ok _ _).mpr ?_⟩
  intro i hi
  simp [trim,Nat.not_lt.mpr hi]

theorem trim_aligned {s : A} (hs : a.ok s) : Aligned n (unpack a n) (lineRank a n s) := by
  intro z i hi
  rw [unpack,trim_read a n hs]
  exact ite_eq_left hi

theorem source_eq {s : A} (hs : a.ok s) (z : Word) (i : Nat) (hi : i<n) :
    source a n (lineRank a n s z) i = lineRank a n s (toggle z i) := by
  have e : toggle (trim n z) i = trim n (toggle z i) := by
    funext j;by_cases u : j=i
    · subst j; simp [toggle,trim,hi]
    · simp [toggle,trim,u]
  rw [source,trim_read a n hs];dsimp only;rw [e];rfl

#print axioms source_eq
end Port.Box.Tri

namespace OccupiedCube.Dense.Axis
open Graph.Signed Parity Geometry Price Substitute Copies Triangle Lean.Grind Port.Box.Tri
variable (n : Nat) (q : Axis) (s : Nat × Word × Word × Word)
def loc (z : Word) := (q.toFull n (lineRank (q.outer n) (q.width n) s z)).val
def data (i : Nat) := (q.low n).read (q.toLow n i).val

theorem exact_data (hs : (q.outer n).ok s) (z : Word) :
    q.data n (q.loc n s z) = (s,trim (q.width n) z) := by
  rw [data,loc,right _ _ _ (bound _ _ _ _)]
  exact trim_read _ _ hs _

theorem loc_ok (z : Word) : q.loc n s z < (chart n).size := (q.toFull n _).isLt

theorem loc_step (hs : (q.outer n).ok s) (z : Word) (j : Nat) (hj : j < q.width n) :
    (q.seek n (q.loc n s z) j).val = q.loc n s (toggle z j) := by
  unfold seek
  rw [← q.at_source n _ j (q.loc_ok _ s z) hj]
  unfold loc
  rw [q.right n _ (bound _ _ _ _),source_eq _ _ hs z j hj]

variable {K : Type} [Ring K] {c : K} {k D : Nat} (u : Supply n c k D)

theorem low_sum (x : Port.Bank K) (p d i : Nat) (hd : d<2^k) (hi : i<(chart n).size) :
    (u.slot q).eval c x p d i = sum (fun j => x p d (q.seek n i j).val) (q.width n) := by
  rw [u.sound q _ _ _ _ hd hi,height,Copies.rect]
  apply sum_congr
  intro t _
  apply sum_congr
  intro j hj
  rw [seek,q.identify n _ ((chart n).valid _ hi) t j hj]

def laneRank (a : Nat) (z : Word) := a*(chart n).size+q.loc n s z

theorem acts {L : Nat} (hl : 0<L) (a : Fin L) (hs : (q.outer n).ok s)
    (p d : Nat) (hd : d<2^k) :
    Acts c p d (q.laneRank n s a.val) (Physical.C (q.width n)) ((u.slot q).tiled hl) := by
  intro x
  funext z
  rw [line,laneRank,Port.Box.tiled_eval _ _ _ _ _ _ _ (q.loc_ok _ s z),
    q.low_sum _ u _ _ _ _ hd (q.loc_ok _ s z),Physical.C,Physical.applySum]
  apply sum_congr
  intro j hj
  rw [loc_step n q s hs _ _ hj]
  rfl

#print axioms acts
end OccupiedCube.Dense.Axis

namespace OccupiedCube.Dense.Axis
open Graph.Signed Parity Geometry Price Substitute Copies Triangle Lean.Grind Port.Box.Tri
attribute [local instance] Lean.Grind.Ring.intCast
variable {K : Type} [Ring K] {c : K} {k D : Nat} (n : Nat) (q : Axis)
  (u : Supply n c k D)

def copies (wide : Bool) := if wide then 6 else 1
def layer (wide : Bool) : Port.Box K k (copies wide*(chart n).size) :=
  match wide with
  | true => u.six q
  | false => (show (chart n).size= copies false*(chart n).size by
      rw [copies,ite_eq_right (by decide),Nat.one_mul]) ▸ u.slot q

def view (i : Nat) := q.data n (i%(chart n).size)

theorem at_line (wide : Bool) (a : Fin (copies wide)) (s : Nat × Word × Word × Word)
    (hs : (q.outer n).ok s) (p d : Nat) (hd : d<2^k) :
    Acts c p d (q.laneRank n s a.val) (Physical.C (q.width n)) (q.layer n u wide) := by
  cases wide with
  | true => exact q.acts n s u (L:=6) (by decide) a hs p d hd
  | false =>
    have he : a.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt)
    rw [he]
    intro x
    funext z
    have cast_eval (t : Nat) (e : (chart n).size=t) (b : Port.Box K k (chart n).size) :
        (e ▸ b : Port.Box K k t).eval c x = b.eval c x := by cases e; rfl
    simp only [line,laneRank,Nat.zero_mul,Nat.zero_add,layer,cast_eval]
    rw [q.low_sum _ u _ _ _ _ hd (q.loc_ok _ s z),Physical.C,Physical.applySum]
    apply sum_congr
    intro j hj
    rw [loc_step n q s hs _ _ hj]
    simp only [Physical.X,line,laneRank,Nat.zero_mul,Nat.zero_add]

abbrev Fixed := Nat × Word × Word × Word

def index (i : Nat) := (i/(chart n).size,(q.view n i).1)

theorem constant (s : Fixed) (hs : (q.outer n).ok s) (a : Nat) (z : Word) :
    q.index n (q.laneRank n s a z) = (a,s) ∧
    (q.view n (q.laneRank n s a z)).2 = trim (q.width n) z := by
  simp only [index,view,laneRank,Port.div_at _ (q.loc_ok n s z),Port.mod_at _ (q.loc_ok n s z),
    q.exact_data n s hs z,and_self]

variable {wide : Bool} (t : Port.Box.Body K k (copies wide*(chart n).size))
    (tags : Nat × Fixed → Nat → List Nat) (wt : Nat × Fixed → Nat → K) (r : Nat)
def emitted : Port.Box K k (copies wide*(chart n).size) :=
  selector t (q.width n) (fun i => (q.view n i).2)
    (fun i => tags (q.index n i)) (fun i => wt (q.index n i)) r

theorem selected (eq : t.box = q.layer n u wide) (hc : c+c=1)
    (a : Fin (copies wide)) (s : Fixed) (hs : (q.outer n).ok s)
    (width : ∀ j, j<r → (tags (a.val,s) j).length=35)
    (short : ∀ j, j<r → ∀ i ∈ tags (a.val,s) j, i<q.width n)
    (p d : Nat) (hd : d<2^k) (x : Port.Bank K) (z : Word) :
    (q.emitted n t tags wt r).eval c x p d (q.laneRank n s a.val z) =
    Int.cast factor * sum (fun j => wt (a.val,s) j *
      x p d (q.laneRank n s a.val (Geometry.change z (tags (a.val,s) j)))) r := by
  have bare := q.at_line n u wide a s hs p d hd
  rw [← eq] at bare
  refine Port.Box.Tri.occupied t (q.width n) (fun i => (q.view n i).2)
    (fun i => tags (q.index n i)) (fun i => wt (q.index n i)) r
    (tags (a.val,s)) (wt (a.val,s)) ?_ short ?_ width ?_ hc hd bare x z
  · intro z i hi
    dsimp only
    rw [(q.constant n s hs _ z).2,trim,ite_eq_left hi]
  · intro z _ _
    rw [(q.constant n s hs _ z).1];exact ⟨rfl,rfl⟩
  · intro z;exact Port.below a.isLt (q.loc_ok n s z)

#print axioms selected
end OccupiedCube.Dense.Axis

namespace OccupiedCube.Dense.Helper
open Parity Geometry Price Substitute Copies Triangle Lean.Grind Lean.Grind.Semiring Port.Box.Tri
attribute [local instance] Lean.Grind.Ring.intCast
variable {K : Type} [CommRing K] (s : Scalars K) (n : Nat) {k D : Nat}
    (u : Supply n s.c k D) {wide : Bool}
    (t : Port.Box.Body K k (Axis.copies wide*(chart n).size))
    (w : Nat × Axis.Fixed → Nat → Nat → K)

def namesAt (j : Nat) := names (Q n) (quot (Q n) (capacity n) n j)
  (Rows.home (Q n) (j%n))

theorem below (hn : 0<n) (j : Nat) (hj : j < m n*n) :
    quot (Q n) (capacity n) n j < capacity n * m n :=
  pack_lt (named n _ (Nat.mod_lt _ hn)) ((Nat.div_lt_iff_lt_mul hn).mpr hj)

theorem fits (hn : 0<n) (j : Nat) (hj : j < m n*n) (i : Nat) (hi : i ∈ namesAt n j) :
    i < Axis.width n .helpers := by
  have h := names_lt (qpos n) (below n hn j hj) hi
  rw [Axis.width,helperSize,helpers]
  exact Nat.lt_of_lt_of_eq h (by ac_rfl)

def scaledAt (v : Nat × Axis.Fixed) (j : Nat) := s.u * w v (j/n) (j%n)
def action := Axis.emitted n .helpers t (fun _ => namesAt n) (scaledAt s n w) (m n*n)

theorem charge : (action s n t w).fee = 70*t.box.fee + (Axis.copies wide*(chart n).size)*413 :=
  exact_fee ..

theorem read (hn : 0<n) (eq : t.box = Axis.layer n .helpers u wide)
    (a : Fin (Axis.copies wide)) (v : Axis.Fixed) (hv : (Axis.outer n .helpers).ok v)
    (p d : Nat) (hd : d<2^k) (x : Port.Bank K) (z : Word) :
    let rank := Axis.laneRank n .helpers v a.val
    (action s n t w).eval s.c x p d (rank z) =
      sum (fun j => w (a.val,v) (j/n) (j%n) * x p d (rank (Geometry.change z (namesAt n j)))) (m n*n) := by
  dsimp only [action]
  rw [Axis.selected n .helpers u _ _ _ _ eq s.hc a v hv
    (fun _ _ => names_length ..) (fits n hn) p d hd]
  rw [← sum_left]
  apply sum_congr
  intro j _
  have h : Int.cast factor * s.u = 1 := (CommRing.mul_comm _ _).trans s.hu
  rw [scaledAt,← mul_assoc,← mul_assoc,h,one_mul]

theorem kernel (hn : 0<n) (eq : t.box = Axis.layer n .helpers u wide)
    (a : Fin (Axis.copies wide)) (v : Axis.Fixed) (hv : (Axis.outer n .helpers).ok v)
    (p d : Nat) (hd : d<2^k) (x : Port.Bank K) (z : Word) :
    let rank := Axis.laneRank n .helpers v a.val
    (action s n t w).eval s.c x p d (rank z) =
      (Physical.eval35 (35*(capacity n*m n)*Q n^3) s.u
        (Rotation.bank Physical.Z (fun j => Graph.Op.scalar (w (a.val,v) (j/n) (j%n)))
          (Physical.support (Q n) (quot (Q n) (capacity n) n)
            (fun j => Rows.home (Q n) (j%n))) (m n*n))).app (fun y => x p d (rank y)) z := by
  dsimp only
  rw [read s n u t w hn eq a v hv p d hd x z,Physical.realized _ _ _ _ _ _ (qpos n)
    (below n hn) s.c s.u s.hc s.hu]
  rfl

#print axioms kernel
end OccupiedCube.Dense.Helper

namespace OccupiedCube.Dense.Helper
open Parity Geometry Price Substitute Copies Triangle Lean.Grind Lean.Grind.Semiring Port.Box.Tri Graph.Signed

theorem same_bank {X : Type} (a : Codec X) (z : X) (m : Nat) (v w : Nat → X)
    (h : ∀ i, i<m → v i=w i) :
    (Codec.bank a z m).rank v = (Codec.bank a z m).rank w := by
  induction m generalizing v w with
  | zero => rfl
  | succ m ih =>
    have e := ih (Codec.tail v) (Codec.tail w) (fun i hi => h _ (by omega))
    simp only [Codec.bank,Codec.more,Codec.pair,h 0 (by omega),e]

def state (z : Full) : State := (z.2,z.1.banks)
def replace (z : Full) (p : State) : Full := (⟨z.1.rank,z.1.aux,p.2⟩,p.1)
variable (n : Nat)
def fixed (z : Full) := (Axis.roll .helpers (splitAt n z)).1

theorem fixed_ok (z : Full) (hz : (chart n).ok z) : (Axis.outer n .helpers).ok (fixed n z) :=
  (Axis.valid _ .helpers _ (divided _ _ hz).1).1

theorem finite_fill (z : Full) (hz : (chart n).ok z) (y : Word) :
    joinAt n (Axis.unroll .helpers (fixed n z,trim (helperSize n) y)) =
    replace z (fill (helpers n) (state z) (trim (helperSize n) y)) := by
  obtain ⟨_,b,c⟩ := (slice_ok n _).mp hz.1
  obtain ⟨v,w⟩ := (cells_rect n _).mp c
  have e := (aux_rect n _).mp b
  have step (i : Nat) :
      unfoldBits (helpers n) 0 (trim (helperSize n) y) i =
      ((fill (helpers n) (state z) (trim (helperSize n) y)).2 i).1 := by
    funext j
    simp only [fill,state,unfoldBits,Lenses.inject,Nat.zero_le,Nat.sub_zero,true_and]
    split
    · rfl
    · next h => exact (v i j (by omega)).symm
  simp only [joinAt,Axis.unroll,fixed,Axis.roll,splitAt,readback e,readback w,
    replace,step]
  rfl

theorem loc_fill (z : Full) (hz : (chart n).ok z) (y : Word) :
    Axis.loc n .helpers (fixed n z) y =
    ((chart n).rank (replace z (fill (helpers n) (state z) y))).val := by
  rw [Axis.loc,Axis.toFull]
  have h := trim_read _ (Axis.width n .helpers) (fixed_ok n z hz) y
  change (Axis.low n .helpers).read _ = (fixed n z,trim (helperSize n) y) at h
  rw [h,finite_fill _ _ hz]
  have e : (banks n).rank (fill (helpers n) (state z) (trim (helperSize n) y)).2 =
      (banks n).rank (fill (helpers n) (state z) y).2 := by
    apply same_bank
    intro i hi
    refine Prod.ext ?_ rfl
    funext j
    simp only [fill,trim]
    split
    · next hj =>
      have b : pack (helpers n) j i < helperSize n := by
        rw [helperSize,Nat.mul_comm]; exact pack_lt hj hi
      rw [ite_eq_left b]
    · rfl
  simp only [chart,slice,via,Codec.pair,replace,e]
  rfl

theorem loc_self (z : Full) (hz : (chart n).ok z) :
    Axis.loc n .helpers (fixed n z) (Copies.flat (helpers n) (state z)) =
    ((chart n).rank z).val := by
  rw [loc_fill n _ hz,filled]
  rfl

variable {K : Type} [CommRing K] (s : Scalars K) {k D : Nat}
    (u : Supply n s.c k D) {wide : Bool}
    (t : Port.Box.Body K k (Axis.copies wide*(chart n).size))
    (w : Nat × Axis.Fixed → Nat → Nat → K)

theorem physical (hn : 0<n) (eq : t.box = Axis.layer n .helpers u wide)
    (a : Fin (Axis.copies wide)) (z : Full) (hz : (chart n).ok z)
    (p d : Nat) (hd : d<2^k) (x : Port.Bank K) :
    let atState := fun y => x p d (a.val*(chart n).size + ((chart n).rank (replace z y)).val)
    (action s n t w).eval s.c x p d (a.val*(chart n).size+((chart n).rank z).val) =
    (evaluate (Q n) (capacity n) n (m n) s.u (w (a.val,fixed n z))).app atState (state z) := by
  have e := kernel s n u t w hn eq a (fixed n z) (fixed_ok n z hz) p d hd x
    (Copies.flat (helpers n) (state z))
  simp only [Axis.laneRank,loc_self n _ hz] at e
  rw [e]
  simp only [loc_fill n _ hz,evaluate,liftFlat,helpers,Copies.width]

#print axioms physical
end OccupiedCube.Dense.Helper

namespace OccupiedCube.Dense.Axis
open Parity Price Substitute Copies Triangle Lean.Grind Port.Box.Tri Graph.Signed
variable {K : Type} [Ring K] {k D n : Nat} {c : K} (u : Supply n c k D) (q : Axis)

theorem layer_live (wide : Bool) : (q.layer n u wide).rows ≠ [] := by
  cases wide with
  | true =>
    apply List.length_pos_iff.mp
    rw [layer,Supply.six,Port.Box.tiled,Port.Box.splice_length]
    exact List.length_pos_iff.mpr (u.live q)
  | false =>
    have e (V : Nat) (eq : (chart n).size=V) :
        (eq ▸ u.slot q : Port.Box K k V).rows = (u.slot q).rows := by cases eq;rfl
    rw [layer,e]
    exact u.live q

def body (wide : Bool) :=
  Arms.Endpoint.body (q.layer n u wide) (q.layer_live u wide)

theorem body_eq (wide : Bool) :
    (q.body u wide).box = q.layer n u wide := Arms.Endpoint.equal ..

#print axioms body_eq
end OccupiedCube.Dense.Axis

namespace OccupiedCube.Dense.Helper
open Parity Price Substitute Copies Triangle Lean.Grind Graph.Signed
variable {K : Type} [CommRing K] (s : Scalars K) (n : Nat) {k D : Nat}
    (u : Supply n s.c k D)

def branchWeight (v : Nat × Axis.Fixed) : Nat → Nat → K :=
  weights (Q n) (Arms.decode n v.1 v.2.1)

def plainWeight (v : Nat × Axis.Fixed) : Nat → Nat → K :=
  unique (Collector.hole (m n-1) v.2.1)

def branch : Port.Box K k (6*(chart n).size) :=
  action s n (Axis.body u .helpers true) (branchWeight n)

def plain : Port.Box K k (chart n).size :=
  let e : Axis.copies false * (chart n).size = (chart n).size := Nat.one_mul _
  e ▸ action s n (Axis.body u .helpers false) (plainWeight n)

theorem branch_fee :
    (branch s n u).fee = 70*(u.six .helpers).fee + 6*(chart n).size*413 := by
  have e := charge s n (Axis.body u .helpers true) (branchWeight n)
  rw [Axis.body_eq] at e;exact e

theorem plain_fee :
    (plain s n u).fee = 70*(u.slot .helpers).fee + (chart n).size*413 := by
  have cast {T U : Nat} (e : T=U) (b : Port.Box K k T) :
      (e ▸ b : Port.Box K k U).fee = b.fee := by cases e;rfl
  refine (cast (show Axis.copies false * (chart n).size = (chart n).size from Nat.one_mul _) (action s n (Axis.body u .helpers false) (plainWeight n))).trans ?_
  rw [charge,Axis.body_eq,Axis.layer]
  have eq : Axis.copies false * (chart n).size = (chart n).size := Nat.one_mul _
  rw [cast,eq]

def line (a : Nat) (x : Nat → K) (z : Full) (v : State) :=
  x (a*(chart n).size+((chart n).rank (replace z v)).val)

theorem branch_eval (hn : 0<n) (a : Fin 6) (z : Full) (hz : (chart n).ok z)
    (p d : Nat) (hd : d<2^k) (x : Port.Bank K) :
    (branch s n u).eval s.c x p d (a.val*(chart n).size+((chart n).rank z).val) =
    (evaluate (Q n) (capacity n) n (m n) s.u
      (weights (Q n) (Arms.decode n a.val z.1.rank))).app (line n a.val (x p d) z) (state z) :=
  by
  have e := physical n s u (Axis.body u .helpers true) (branchWeight n) hn (Axis.body_eq ..) a z hz p d hd x
  refine e.trans ?_
  unfold line
  simp only [branchWeight,show (fixed n z).1 = z.1.rank from rfl]

theorem plain_eval (hn : 0<n) (z : Full) (hz : (chart n).ok z)
    (p d : Nat) (hd : d<2^k) (x : Port.Bank K) :
    (plain s n u).eval s.c x p d ((chart n).rank z).val =
    (evaluate (Q n) (capacity n) n (m n) s.u
      (unique (Collector.hole (m n-1) z.1.rank))).app (line n 0 (x p d) z) (state z) := by
  have e := physical n s u (Axis.body u .helpers false) (plainWeight n) hn
    (Axis.body_eq ..) ⟨0,by decide⟩ z hz p d hd x
  have cast {T U : Nat} (e : T=U) (b : Port.Box K k T) :
      (e ▸ b : Port.Box K k U).eval s.c x = b.eval s.c x := by cases e;rfl
  refine (congrFun (congrFun (congrFun (cast (show Axis.copies false * (chart n).size = (chart n).size from Nat.one_mul _) (action s n (Axis.body u .helpers false) (plainWeight n))) p) d) _).trans ?_
  simp only [Nat.zero_mul,Nat.zero_add] at e
  refine e.trans ?_
  unfold line
  simp only [plainWeight,show (fixed n z).1 = z.1.rank from rfl,Nat.zero_mul,Nat.zero_add]

#print axioms branch_eval
#print axioms plain_eval
end OccupiedCube.Dense.Helper
end


section
namespace OccupiedCube.Dense.Shell
open Graph.Signed Arms Geometry Price Spectators Collector Lean.Grind Lean.Grind.Semiring
variable (n : Nat)
def key (z : Full) := hole (m n-1) z.1.rank

def J (z : Full) := Helper.replace z (Copies.put (key n z) (Helper.state z)
  (Rows.shear (Q n) n (Copies.view (key n z) (Helper.state z))))

theorem twice (z : Full) : J n (J n z) = z := by
  have a (y : Copies.State) : key n (Helper.replace z y) = key n z := rfl
  have b (y : Copies.State) : Helper.state (Helper.replace z y) = y := rfl
  have c (x y : Copies.State) : Helper.replace (Helper.replace z x) y = Helper.replace z y := rfl
  have r (s : Rows.State) : Rows.shear (Q n) n (Rows.shear (Q n) n s) = s := by
    simp only [Rows.shear,Rows.mask_inv]
  rw [J,J,a,b,c,Copies.view_put,r,Copies.put_put,Copies.put_view]
  rfl

theorem mask_tail (z : Full) (w : Parity.Word) (i : Nat) (hi : helpers n ≤ i) (b : Nat) (hb : b≤n) :
    Rows.mask (Q n) z.2 w b i = w i := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Rows.mask]
    split
    · rw [changed_other,ih (by omega)]
      intro bad
      exact Nat.not_lt.mpr hi (names_lt (qpos n) (named n b hb) bad)
    · exact ih (by omega)

theorem valid_J {z : Full} (hz : (chart n).ok z) : (chart n).ok (J n z) := by
  obtain ⟨a,b,c⟩ := (slice_ok n _).mp hz.1
  refine ⟨(slice_ok n _).mpr ⟨a,b,?_⟩,hz.2⟩
  have l : key n z < m n := by
    rw [key,hole,Nat.sub_add_cancel (mpos n)]
    exact Nat.mod_lt _ (mpos n)
  rw [banks,Codec.bank_ok] at c ⊢
  refine ⟨?_,?_⟩
  · intro j hj
    have e := c.1 j hj
    simp only [J,Helper.replace,Helper.state,Copies.put]
    split
    · next he =>
      subst j
      refine ⟨(Codec.word_ok _ _).mpr ?_,e.2⟩
      intro i hi
      exact (mask_tail n z _ i hi n (Nat.le_refl _)).trans ((Codec.word_ok _ _).mp e.1 i hi)
    · exact e
  · intro j hj
    simp only [J,Helper.replace,Helper.state,Copies.put,ite_eq_right (show j ≠ key n z by omega)]
    exact c.2 _ hj

def retag (z : Full) (r : Nat) : Full := (⟨r,z.1.aux,z.1.banks⟩,z.2)
def insert (z : Full) (e : Nat) : Wide :=
  let p := OccupiedCube.encode (m n-1) z.1.rank e
  (p.2,retag z (Arms.encode n p).val)

def inverse (y : Wide) : Option (Full × Nat) :=
  (OccupiedCube.decode (m n-1) (status n y)).map fun t => (retag y.2 t.1,t.2)

theorem pos : 0 < m n-1 := by
  have h : 0 < Q n^2 := Nat.pow_pos (qpos n)
  unfold m;omega

theorem admitted {z : Full} (hz : (chart n).ok z) {e : Nat} (he : e<2) :
    Valid n (insert n z e) ∧ inverse n (insert n z e) = some (z,e) := by
  obtain ⟨a,b⟩ := (slice_ok n _).mp hz.1
  obtain ⟨wp,dec⟩ := encode_spec _ (pos n) _ _ a he
  refine ⟨⟨wp.2.1, (slice_ok n _).mpr ⟨(Arms.encode n _).isLt,b⟩, hz.2⟩,?_⟩
  have w : status n (insert n z e) = _ := Arms.back n wp
  rw [inverse,w,dec]
  rfl

#print axioms admitted
end OccupiedCube.Dense.Shell

namespace OccupiedCube.Dense.Shell
open Arms Geometry Price Collector Lean.Grind Lean.Grind.Semiring
variable {K : Type} [Ring K] (n : Nat)

theorem accepted {y : Wide} (hy : Valid n y) {z : Full} {e : Nat}
    (h : inverse n y = some (z,e)) :
    (chart n).ok z ∧ e<2 ∧ insert n z e = y := by
  unfold inverse at h
  obtain ⟨⟨r,t⟩,a,b⟩ := Option.map_eq_some_iff.mp h
  cases b
  obtain ⟨hr,ht,he⟩ := (decode_iff _ (pos n) _ _ _).mp a
  have orig := (slice_ok n _).mp hy.2.1
  refine ⟨⟨(slice_ok n _).mpr ⟨hr,orig.2⟩,hy.2.2⟩,ht,?_⟩
  simp only [insert,retag,he,status,Arms.forth n hy.1 orig.1]
  rfl

def entrance (i : Nat) : List (Port.Edge K) :=
  match inverse n (Arms.read n i) with
  | none => []
  | some (z,e) => [⟨0,((chart n).rank (J n z)).val,signed e 1,0⟩]

def enter : Port.Row K where
  width := 0
  size := 6*(chart n).size
  edges := entrance n
  positive := Nat.mul_pos (by decide) (chart n).pos
  aligned := Nat.one_dvd _

theorem enter_ok (k l : Nat) (s : Port.Shape) (hs : s 0 = (chart n).size) :
    (enter (K:=K) n).Valid l s 0 (2^k) := by
  refine ⟨.inl rfl,?_⟩
  intro i _ a ha
  change a ∈ entrance n i at ha
  unfold entrance at ha
  split at ha
  · cases ha
  · obtain rfl := List.mem_singleton.mp ha
    exact ⟨Nat.zero_le _,by rw [show (Port.Edge.mk 0 _ _ _).src=0 from rfl,hs]
                            exact ((chart n).rank _).isLt,Nat.pow_pos (by decide)⟩

def image (x : Nat → K) (y : Wide) :=
  match inverse n y with
  | none => 0
  | some (z,e) => signed e (x ((chart n).rank (J n z)).val)

theorem enter_eval (c : K) (x : Port.Store K) (p d : Nat) (y : Wide) (hy : Valid n y) :
    (enter n).eval (Window.arithmetic c) x p d (rank n y) = image n (x 0 p d) y := by
  change Port.sumEdges (Window.arithmetic c) x p d (entrance n (rank n y)) = _
  rw [entrance,read_rank hy,image]
  split
  · rfl
  · next z e =>
    simp only [Port.sumEdges,Window.arithmetic,Nat.xor_zero,add_zero,signed]
    split <;> simp [one_mul,Ring.neg_mul]

theorem unit_read (x : Nat → K) (z : Full) (hz : (chart n).ok z) (e : Nat) (he : e<2) :
    image n x (insert n (J n z) e) = signed e (x ((chart n).rank z).val) := by
  rw [image,(admitted n (valid_J n hz) he).2]
  simp only [twice]

theorem enter_fee : Port.scans 1 (enter (K:=K) n) ≤ 12*(chart n).size := by
  have cap (r : Nat) : Port.total r (fun i => (entrance (K:=K) n i).length) ≤ r := by
    induction r with
    | zero => exact Nat.le_refl _
    | succ r ih =>
      rw [Port.total]
      exact Nat.add_le_add ih (by unfold entrance;split <;> simp)
  have h := cap (6*(chart n).size)
  simp only [enter,Port.scans,Port.Row.count,Nat.one_mul];omega

#print axioms unit_read
end OccupiedCube.Dense.Shell

namespace OccupiedCube.Dense.Arms
open Graph Graph.Signed Price Spectators Lean.Grind Lean.Grind.Semiring
open Triangle Copies Parity Substitute Selectors
variable {K : Type} [CommRing K] (s : Scalars K) (n : Nat) {k D : Nat}
    (u : Supply n s.c k D)

theorem positive (n : Nat) : 0 < 6*(chart n).size :=
  Nat.mul_pos (by decide) (chart n).pos

def wide := (ctrl u).shared ((row u).shared (Helper.branch s n u) (positive n)) (positive n)
theorem wide_fee : (wide s n u).fee + (Helper.plain s n u).fee =
    22859*(chart n).size + Price.node (u.slot .control).fee
        (u.slot .rows).fee (u.slot .helpers).fee (u.slot .helpers).fee := by
  simp only [wide,ctrl,row,Guard.fee,Port.Box.shared_fee,Helper.branch_fee,Helper.plain_fee,
    Supply.six_fee,Price.node,Price.square]
  omega

def Good (t : Outer.State) := Within (m n-1) t.1 ∧ (aux n).ok t.2
def place (t : Outer.State) (v : State) : Wide :=
  (t.1.2,⟨(encode n t.1).val,t.2,v.2⟩,fun i => if i<n then v.1 i else false)

theorem ready {t : Outer.State} (ht : Good n t) {v : State} (hv : (banks n).ok v.2) :
    Valid n (place n t v) :=
  ⟨ht.1.2.1,(slice_ok n _).mpr ⟨(encode n _).isLt,ht.2,hv⟩,
    (Codec.word_ok _ _).mpr fun _ hi => ite_eq_right (Nat.not_lt.mpr hi)⟩

theorem placed {t : Outer.State} (ht : Good n t) (v : State) :
    outer n (place n t v) = t := Prod.ext (back n ht.1) rfl

theorem found {z : Wide} (hz : Valid n z) :
    place n (outer n z) (object z) = z := by
  have e := forth n hz.1 ((slice_ok n _).mp hz.2.1).1
  simp only [place,outer,object,status,e]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  change (if i<n then z.2.2 i else false) = _
  split
  · rfl
  · next h => exact ((Codec.word_ok _ _).mp hz.2.2 i (by omega)).symm

abbrev Page (K : Type) [Ring K] := Outer.State → Copies.Bank K
def Link (x : Nat → K) (y : Page K) := ∀ t, Good n t → ∀ v : State, (banks n).ok v.2 →
  x (rank n (place n t v)) = (y t).app (fun _ => 1) v

def Acts (p d : Nat) (b : Port.Box K k (6*(chart n).size)) (a : Outer.A (Copies.Bank K)) :=
  ∀ x y, Link n (x p d) y → Link n (b.eval s.c x p d) (a.app y)

#print axioms wide_fee
end OccupiedCube.Dense.Arms

namespace OccupiedCube.Dense.Arms
open Graph Graph.Op Graph.Signed Price Spectators Lean.Grind Lean.Grind.Semiring
open Triangle Copies Parity Substitute Selectors Geometry
variable {K : Type} [CommRing K] (s : Scalars K) (n : Nat) {k D : Nat}
    (u : Supply n s.c k D) (p d : Nat) (hd : d<2^k)

include hd
theorem controlActs : Acts s n p d (ctrl u) (Outer.controlPass (m n-1)) := by
  intro x y hxy t ht v hv
  have hz := ready n ht hv
  rw [ctrl_eval _ hz _ _ _ hd,Outer.control_eq,Outer.moves,Nat.sub_add_cancel (mpos n),Outer.runSum,Copies.eval_sum]
  apply sum_congr;intro i hi
  rw [Outer.runSum,Copies.eval_sum]
  apply sum_congr;intro j hj
  let z := place n t v
  let a := jump .control (twist n z) i j
  have ha : Valid n a := jump_ok ((control K n).stays _ hz) _ hi hj
  have hb := validStatus ((control K n).stays _ ha)
  change Within _ (status n (twist n a)) at hb
  have eq : status n z = t.1 := congrArg Prod.fst (placed n ht v)
  unfold a at hb
  rw [tagged hz hi hj] at hb
  have he : Within (m n-1) (Collector.pulse (status n z) i (j+1)) := by
    have g := out_twist ha
    unfold a at g
    rw [show outer n (jump .control (twist n z) i j) =
        Outer.update i (j+1) (Outer.twist (m n-1) (outer n z)) from
        congrArg (Outer.update i (j+1)) (out_twist hz),
      Outer.twist_update _ _ _ (by omega) (by omega), tagged hz hi hj] at g
    exact (congrArg (fun r : Outer.State => Within (m n-1) r.1) g).mp hb
  unfold z at eq;rw [eq] at he
  rw [eq]
  exact hxy _ ⟨he,((slice_ok n _).mp ha.2.1).2.1⟩ v hv

theorem shareActs {A B : Port.Box K k (6*(chart n).size)} {a b : Outer.A (Copies.Bank K)}
    (ha : Acts s n p d A a) (hb : Acts s n p d B b) :
    Acts s n p d (A.shared B (positive n)) (shared a b 1) := by
  intro x y hxy
  have hx := ha _ _ hxy
  have h1 := ha _ _ (hb _ _ hxy)
  have h2 := hb _ _ hx
  have hh : Link n (A.combine B s.c x p d)
      (fun t => (a.app (b.app y) t) - (b.app (a.app y) t + b.app (a.app y) t)) := by
    intro t ht v hv
    rw [Port.Box.combine,sub_apply,add_apply,h1 t ht v hv,h2 t ht v hv];grind
  have hu := ha _ _ hh
  have hw := hb _ _ (ha _ _ hx)
  intro t ht v hv
  have eq : shared a b 1 = a*(a*b-(b*a+b*a))+b*(a*a) := by rw [shared_eq];rw [mul_one];unfold Selectors.sq Triangle.ad;grind
  rw [Port.Box.shared_eval _ _ _ _ _ _ _ _ hd (rank_ok (ready n ht hv)),eq]
  simp only [mul_apply,add_apply]
  rw [hu t ht v hv,hw t ht v hv];rfl
#print axioms shareActs
end OccupiedCube.Dense.Arms

namespace OccupiedCube.Dense.Arms
open Graph Graph.Op Graph.Signed Price Spectators Lean.Grind Lean.Grind.Semiring
open Triangle Copies Parity Substitute Selectors Geometry
variable {K : Type} [CommRing K] (s : Scalars K) (n : Nat) {k D : Nat}
    (u : Supply n s.c k D) (p d : Nat) (hd : d<2^k)

def diagonal (f : Chart → Copies.Bank K) : Outer.A (Copies.Bank K) :=
  ⟨fun x t => f t.1 * x t,fun _ _ _ => left_distrib ..⟩

def next (n : Nat) (t : Outer.State) (v : State) (i j : Nat) :=
  all (Q n) t.1 (m n) (toggleState i j (all (Q n) t.1 (m n) v))
theorem eq_next (t : Outer.State) (v : State) (i j : Nat) :
    combine n (place n t v) (next n t (object (place n t v)) i j) =
      place n t (next n t v i j) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext b
  by_cases hb : b<n <;> simp [combine,next,all,add,toggleState,object,place,hb]

include hd
theorem rowActs : Acts s n p d (row u) (diagonal (firstPass (Q n))) := by
  intro x y hxy t ht v hv
  have hz := ready n ht hv
  have he : status n (place n t v) = t.1 := congrArg Prod.fst (placed n ht v)
  rw [row_eval _ hz _ _ _ hd,he]
  simp only [diagonal,mul_apply,expand]
  apply sum_congr;intro i hi
  apply sum_congr;intro j hj
  have val : (banks n).ok (next n t v i j).2 :=
    ((slice_ok n _).mp (jump_ok hz .rows hi hj).2.1).2.2
  have e := hxy t ht (next n t v i j) val
  rw [← eq_next] at e
  exact congrArg (fun r => sign K (flags (Q n) t.1 v.2 (m n)) *
    (sign K (flags (Q n) t.1 (next n t v i j).2 (m n)) * r)) e

#print axioms rowActs
end OccupiedCube.Dense.Arms

namespace OccupiedCube.Dense.Arms
open Graph Graph.Op Graph.Signed Price Spectators Lean.Grind Lean.Grind.Semiring
open Triangle Copies Parity Substitute Selectors Geometry
variable {K : Type} [CommRing K] (s : Scalars K) (n : Nat) {k D : Nat}
    (u : Supply n s.c k D) (p d : Nat) (hd : d<2^k)

def shift (v : State) (i j : Nat) := Copies.put i v
    (v.1, Geometry.change (v.2 i).1 (Rows.label (Q n) j), (v.2 i).2)

theorem valid_shift {v : State} (hv : (banks n).ok v.2)
    {i j : Nat} (hi : i<m n) (hj : j<n) : (banks n).ok (shift n v i j).2 := by
  rw [banks,Codec.bank_ok] at hv ⊢
  refine ⟨?_,?_⟩
  · intro a ha
    simp only [shift,Copies.put]
    split
    · next he =>
      subst a
      have e := hv.1 i hi
      refine ⟨(Codec.word_ok _ _).mpr ?_,e.2⟩
      intro b hb
      exact (changed_other _ (Rows.label (Q n) j) b (fun bad => Nat.not_lt.mpr hb (names_lt (qpos n) (named n j hj) bad))).trans ((Codec.word_ok _ _).mp e.1 b hb)
    · exact hv.1 a ha
  · intro a ha
    simp only [shift,Copies.put,ite_eq_right (show a ≠ i by omega)]
    exact hv.2 a ha

def helperOp (t : Chart) : Copies.Bank K :=
  evaluate (Q n) (capacity n) n (m n) s.u (weights (Q n) t)

include hd
theorem branchActs (hn : 0<n) :
    Acts s n p d (Helper.branch s n u) (diagonal (helperOp s n)) := by
  intro x y hxy t ht v hv
  let z := place n t v
  have hz := ready n ht hv
  have he : decode n z.1 z.2.1.rank = t.1 := back n ht.1
  have ans := Helper.branch_eval s n u hn ⟨z.1,hz.1⟩ z.2 hz.2 p d hd x
  refine ans.trans ?_
  simp only [he,diagonal,mul_apply,helperOp,
    all_helpers _ _ _ _ (qpos n) hn (named n) _ _ s.hc s.hu,Copies.eval_sum]
  apply sum_congr;intro i hi
  apply sum_congr;intro j hj
  simp only [Copies.lift,mul_apply,scalar_apply,Rows.T,Rows.pull]
  exact congrArg (fun r => weights (Q n) t.1 i j * r)
    (hxy t ht (shift n v i j) (valid_shift n hv hi hj))

#print axioms branchActs
end OccupiedCube.Dense.Arms

namespace OccupiedCube.Dense.Arms
open Graph Graph.Op Graph.Signed Price Spectators Lean.Grind Lean.Grind.Semiring
open Triangle Copies Parity Substitute Selectors Geometry
variable {K : Type} [CommRing K] (s : Scalars K) (n : Nat) {k D : Nat}
    (u : Supply n s.c k D) (p d : Nat) (hd : d<2^k)

def idealWide : Outer.A (Copies.Bank K) :=
  shared (Outer.controlPass (m n-1)) (slotsOp (Q n) (capacity n) n s.u) 1

theorem merge :
    shared (diagonal (firstPass (Q n))) (diagonal (helperOp s n)) 1 =
      slotsOp (Q n) (capacity n) n s.u := by
  apply point
  intro y t
  have hm : Rows.slots (Q n)+1 = m n := Nat.sub_add_cancel (mpos n)
  simp only [slotsOp,slotSquare,shared_eq,mul_one,Selectors.sq,Triangle.ad,diagonal,
    mul_apply,sub_apply,helperOp,hm]
  simp only [Ring.sub_eq_add_neg,right_distrib,Ring.neg_mul,mul_assoc]

include hd
theorem wideActs (hn : 0<n) : Acts s n p d (wide s n u) (idealWide s n) := by
  unfold wide idealWide
  apply shareActs s n _ _ hd (controlActs s n u p d hd)
  rw [← merge]
  exact shareActs s n _ _ hd (rowActs s n u p d hd) (branchActs s n u p d hd hn)
#print axioms wideActs
end OccupiedCube.Dense.Arms

namespace OccupiedCube.Dense.Shell
open Arms Price Collector Lean.Grind Lean.Grind.Semiring
variable {K : Type} [Ring K] (n : Nat) (w : K) (p b : Nat)

def need (i e : Nat) := rank n (insert n (J n ((chart n).read i)) e)

theorem inside {i e : Nat} (hi : i<(chart n).size) (he : e<2) :
    need n i e < 6*(chart n).size :=
  rank_ok (admitted n (valid_J n ((chart n).valid i hi)) he).1

def exit : Port.Row K where
  width := 0
  size := (chart n).size
  edges i := [⟨p,i,1,0⟩,⟨b,need n i 0,w,0⟩,⟨b,need n i 1,w,0⟩]
  positive := (chart n).pos
  aligned := Nat.one_dvd _

theorem exit_ok (k : Nat) (s : Port.Shape) (h : p≤b) (hp : s p = (chart n).size)
    (hb : s b = 6*(chart n).size) :
    (exit n w p b).Valid b s 0 (2^k) := by
  refine ⟨.inl rfl,?_⟩
  intro i hi a ha
  change i < (chart n).size at hi
  rcases List.mem_cons.mp ha with rfl|ha
  · exact ⟨h,show i<s p by rwa [hp],Nat.pow_pos (by decide)⟩
  rcases List.mem_cons.mp ha with rfl|ha
  · exact ⟨Nat.le_refl _,show need n i 0<s b by rw [hb];exact inside _ hi (by decide),
      Nat.pow_pos (by decide)⟩
  · obtain rfl := List.mem_singleton.mp ha
    exact ⟨Nat.le_refl _,show need n i 1<s b by rw [hb];exact inside _ hi (by decide),
      Nat.pow_pos (by decide)⟩

theorem exit_eval (c : K) (x : Port.Store K) (l d i : Nat) :
    (exit n w p b).eval (Window.arithmetic c) x l d i =
      x p l d i + w*(x b l d (need n i 0) + x b l d (need n i 1)) := by
  change 1*x p l (d ^^^ 0) i + (w*x b l (d ^^^ 0) _ + (w*x b l (d ^^^ 0) _ + 0)) = _
  rw [Nat.xor_zero,one_mul,add_zero,left_distrib]

theorem exit_fee : Port.scans 1 (exit n w p b) = 4*(chart n).size := by
  simp only [exit,Port.scans,Port.Row.count,List.length_nil,List.length_cons,
    Port.total_const,Nat.one_mul];omega

#print axioms exit_eval
end OccupiedCube.Dense.Shell

namespace OccupiedCube.Dense.Shell
open Lean.Grind Lean.Grind.Semiring
variable {K : Type} [Ring K] {k : Nat} (n : Nat) (w : K)
   (P : Port.Box K k (chart n).size) (W : Port.Box K k (6*(chart n).size))

def init := P.rows ++ (enter n :: W.place (P.rows.length+1) (P.rows.length+1))

theorem length : (init n P W).length = P.rows.length+1+W.rows.length := by
  simp only [init,List.length_append,List.length_cons,Port.Box.place_length];omega

def body : Port.Box.Body K k (chart n).size where
  init := init n P W
  last := exit n w P.rows.length (init n P W).length
  size := rfl
  good := by
    rw [init,List.append_assoc]
    apply Port.Box.append_good P.good
    rw [Nat.zero_add,List.cons_append]
    let s := Port.finalSize P.rows 0 (fun _ => (chart n).size)
    have hs : s 0 = (chart n).size := Port.Box.earlier _ _ _ (Nat.le_refl _)
    refine ⟨enter_ok n _ _ s hs,?_⟩
    let p := P.rows.length+1
    let t := Port.put s p (6*(chart n).size)
    have ht : t p = 6*(chart n).size := by simp [t,Port.put]
    have a := W.place_ok (Nat.le_refl _) ht
    apply Port.Box.append_good a.1
    rw [List.length_append,List.length_cons,
      show P.rows.length + ((W.place p p).length+1) = p + (W.place p p).length by
        unfold p;omega]
    refine ⟨exit_ok _ _ _ _ _ _ (by unfold p;omega) ?_ ?_,trivial⟩
    · rw [Port.Box.earlier _ _ _ (by unfold p; omega)]
      change Port.put s p _ P.rows.length = _
      rw [Port.put,ite_eq_right (show P.rows.length≠p by unfold p;omega)]
      exact P.square
    · rw [← W.atTail]
      exact a.2

theorem cost : (body n w P W).box.fee ≤ P.fee+W.fee+16*(chart n).size := by
  simp only [Port.Box.fee,Port.Box.Body.box,body,init,Port.Box.append_fee,
    Port.bill,exit_fee,Port.Box.place_fee]
  have := enter_fee (K:=K) n
  unfold Port.Box.fee at *
  omega

#print axioms cost
end OccupiedCube.Dense.Shell

namespace OccupiedCube.Dense.Shell
open Lean.Grind Lean.Grind.Semiring
variable {K : Type} [Ring K] {k : Nat} (n : Nat) (w : K)
   (P : Port.Box K k (chart n).size) (W : Port.Box K k (6*(chart n).size))
   (c : K) (x : Port.Bank K)
def wideInput : Port.Bank K := fun p d i => image n (x p d) (Arms.read n i)
def lifted := Port.put (P.atStep c x) (P.rows.length+1)
  ((enter n).eval (Window.arithmetic c) (P.atStep c x))

def stage := Port.run (Window.arithmetic c) (init n P W) 0 (fun _ => x)
theorem start : Port.Box.Same k (6*(chart n).size)
    (lifted n P c x (P.rows.length+1)) (wideInput n x) := by
  intro p d i _ hi
  have root : P.atStep c x 0 = x := Port.old _ _ _ _ _ (Nat.le_refl _)
  have e := enter_eval n c (P.atStep c x) p d _ (Arms.inRange hi)
  rw [root,Arms.rank_read] at e
  rw [lifted,Port.put,ite_eq_left rfl];exact e

theorem left : stage n P W c x P.rows.length = P.eval c x := by
  rw [stage,init,Port.run_append,Nat.zero_add,Port.old _ _ _ _ _ (Nat.le_refl _)]
  rfl

theorem right : Port.Box.Same k (6*(chart n).size)
    (stage n P W c x (init n P W).length) (W.eval c (wideInput n x)) := by
  intro p d i hd hi
  apply Eq.trans _ (W.respect c (start n P c x) _ _ _ hd hi)
  let t := P.rows.length+1
  have e : (init n P W).length = W.dest t t := by
    rw [length,W.atTail,Port.Box.place_length]
  rw [e,stage,init,Port.run_append,Nat.zero_add,Port.run]
  exact W.place_eval c (Nat.le_refl _) (lifted n P c x) p d i hi

theorem shell_eval (p d i : Nat) (hd : d<2^k) (hi : i<(chart n).size) :
    (body n w P W).box.eval c x p d i = P.eval c x p d i +
      w*(W.eval c (wideInput n x) p d (need n i 0) +
        W.eval c (wideInput n x) p d (need n i 1)) := by
  simp only [Port.Box.eval,Port.Box.Body.box,body,List.length_append,List.length_singleton,
    Port.run_append,Nat.zero_add]
  rw [Port.newest]
  change (exit n w _ _).eval _ (stage n P W c x) p d i = _
  rw [exit_eval,left,right _ _ _ _ _ _ _ _ hd (inside n hi (by decide : 0 < 2)),
    right _ _ _ _ _ _ _ _ hd (inside n hi (by decide : 1 < 2))]
  rfl

#print axioms shell_eval
end OccupiedCube.Dense.Shell

namespace OccupiedCube.Dense.Shell
open Price Substitute Arms Lean.Grind Lean.Grind.Semiring Graph Graph.Signed
variable {K : Type} [CommRing K] (n : Nat)

def arity := Rows.slots (Q n)
theorem dimension : arity n+1 = m n := hsize n
theorem taps : arity n = m n-1 := by have := dimension n;omega

def warp (r : Nat) (p : Copies.State) :=
  let f := Collector.hole (arity n) r
  Copies.put f p (Rows.shear (Q n) n (Copies.view f p))

def line (x : Nat → K) (r : Nat) (a : Collector.XBank) (p : Copies.State) :=
  x ((chart n).rank (⟨r,a,p.2⟩,p.1)).val

def prep (x : Nat → K) (r : Nat) (a : Collector.XBank) :=
  Copies.adjust (Q n) n r * Copies.signal (line n x r a)

theorem adjust_read (r : Nat) (x : Copies.State → K) (v : Copies.State) :
    (Copies.adjust (Q n) n r).app x v = x (warp n r v) := rfl

theorem prepared (x : Nat → K) (r : Nat) (a : Collector.XBank) (v : Copies.State) :
    (prep n x r a).app (fun _ => 1) v = line n x r a (warp n r v) := by
  rw [prep,Op.mul_apply,adjust_read]
  exact mul_one _

def cut (v : Copies.State) : Copies.State :=
  (fun i => if i<n then v.1 i else false,v.2)

theorem trim_warp (r : Nat) (v : Copies.State) : warp n r (cut n v) = cut n (warp n r v) := by
  have e (y : Parity.Word) (j : Nat) (hj : j≤n) :
      Rows.mask (Q n) (cut n v).1 y j = Rows.mask (Q n) v.1 y j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Rows.mask,Rows.mask,ih (by omega),
        show (cut n v).1 j = v.1 j from ite_eq_left hj]
  refine Prod.ext rfl ?_
  funext i
  simp only [warp,Copies.put,Rows.shear,Copies.view,e _ _ (Nat.le_refl _)]
  rfl

omit [CommRing K] in
theorem cut_line (x : Nat → K) (r : Nat) (a : Collector.XBank) (v : Copies.State) :
    line n x r a (cut n v) = line n x r a v := by
  have e : (Codec.word n).rank (cut n v).1 = (Codec.word n).rank v.1 :=
    Helper.same_bank _ _ n _ _ (fun _ hi => ite_eq_left hi)
  simp only [line,chart,Codec.pair,e]
  rfl

theorem in_chart (x : Nat → K) (r : Nat) (a : Collector.XBank) (v : Copies.State) :
    x ((chart n).rank (J n (⟨r,a,v.2⟩,(cut n v).1))).val =
    (prep n x r a).app (fun _ => 1) v := by
  rw [prepared,← cut_line,← trim_warp]
  unfold line warp
  rw [taps]
  rfl

theorem linked (x : Port.Bank K) (p d : Nat) :
    Link n (wideInput n x p d) (Outer.expand (arity n) (prep n (x p d))) := by
  intro t ht v hv
  have ok := ready n ht hv
  have stem : status n (place n t v) = t.1 := congrArg Prod.fst (placed n ht v)
  rw [wideInput,Arms.read_rank ok,image,inverse,stem,Outer.expand,taps]
  cases h : OccupiedCube.decode (m n-1) t.1 with
  | none => exact (Op.zero_apply _ _).symm
  | some e =>
    obtain ⟨r,a⟩ := e
    simp only [Option.map_some,Collector.signed]
    split
    · exact in_chart n _ _ _ _
    · rw [Op.neg_apply];exact congrArg Neg.neg (in_chart n _ _ _ _)

theorem projected (x : Nat → K) (y : Page K) (l : Link n x y) (i : Nat)
    (hi : i<(chart n).size) (e : Nat) (he : e<2) :
    let z := (chart n).read i
    x (need n i e) = (y (OccupiedCube.encode (arity n) z.1.rank e,z.1.aux)).app
      (fun _ => 1) (warp n z.1.rank (Helper.state z)) := by
  let z := (chart n).read i
  let f := insert n (J n z) e
  have hz := valid_J n ((chart n).valid _ hi)
  have hy : Valid n f := (admitted n hz he).1
  have ready' := (slice_ok n _).mp hy.2.1
  have eq := l (outer n f) ⟨validStatus hy,ready'.2.1⟩ (object f) ready'.2.2
  rw [found n hy] at eq
  have k := ((slice_ok n z.1).mp ((chart n).valid _ hi).1).1
  have ht : outer n f = (OccupiedCube.encode (m n-1) z.1.rank e,z.1.aux) :=
    Prod.ext (Arms.back n (encode_spec _ (pos n) _ _ k he).1) rfl
  rw [ht] at eq
  dsimp only;unfold warp;rw [taps];exact eq

#print axioms linked
#print axioms projected
end OccupiedCube.Dense.Shell
end


section
namespace OccupiedCube.Dense.Shell
open Price Substitute Arms Lean.Grind Lean.Grind.Semiring Graph Graph.Signed Copies
variable {K : Type} [CommRing K] (s : Scalars K) (n : Nat)

theorem local_plain (q : Nat) : Rows.pull (Rows.shear q n) * (Rows.plain q n : Rows.A K) *
    Rows.pull (Rows.shear q n) = Rows.plain q n := by
  rw [Rows.plain,← Triangle.sum_left,← Triangle.sum_right]
  apply Triangle.sum_congr
  intro j _
  apply Op.point
  intro x z
  simp only [Op.mul_apply,Rows.pull,Rows.T,Rows.helper,Rows.shear,Rows.mask_comm,Rows.mask_inv]

def single (r : Nat) : Copies.Bank K :=
  evaluate (Q n) (capacity n) n (m n) s.u (unique (Collector.hole (arity n) r))

theorem unchanged (hn : 0<n) (r : Nat) :
    Copies.adjust (Q n) n r * single s n r * Copies.adjust (Q n) n r = single s n r := by
  let f := Collector.hole (arity n) r
  have hf : f < m n := by rw [← dimension];exact Nat.mod_lt _ (by omega)
  have h : single s n r = lift f (Rows.plain (Q n) n) :=
    globalPlain _ _ _ _ _ (qpos n) hn hf (named n) s.c s.u s.hc s.hu
  rw [h]
  change lift f _ * lift f _ * lift f _ = _
  rw [← lift_mul,← lift_mul,local_plain]

variable {k D : Nat} (u : Supply n s.c k D)

theorem plain_on (hn : 0<n) (x : Port.Bank K) (p d i : Nat) (hd : d<2^k) (hi : i<(chart n).size) :
    let z := (chart n).read i
    (Helper.plain s n u).eval s.c x p d i =
      (single s n z.1.rank * prep n (x p d) z.1.rank z.1.aux).app
        (fun _ => 1) (warp n z.1.rank (Helper.state z)) := by
  let z := (chart n).read i
  let r := z.1.rank
  let a := z.1.aux
  let sig := signal (line n (x p d) r a)
  have e := Helper.plain_eval s n u hn _ ((chart n).valid i hi) p d hd x
  rw [(chart n).rank_read i hi] at e
  refine e.trans ?_
  have l : Helper.line n 0 (x p d) z = sig.app (fun _ => 1) := by
    funext w
    simp only [Helper.line,Nat.zero_mul,Nat.zero_add,sig,signal,mul_one,line,Helper.replace,r,a]
  have op : evaluate (Q n) (capacity n) n (m n) s.u
      (unique (Collector.hole (m n-1) z.1.rank)) = single s n r := by rw [single,taps]
  rw [l,op]
  have v (r : Nat) (g : Copies.Bank K) (t : Copies.State) :
      (single s n r).app (g.app (fun _ => 1)) t =
      (single s n r * (Copies.adjust (Q n) n r * g)).app (fun _ => 1) (warp n r t) := by
    rw [← Op.mul_apply]
    conv => lhs; rw [← unchanged s n hn r,mul_assoc,mul_assoc,Op.mul_apply,adjust_read]
  have proof := v r sig (Helper.state z)
  simpa only [prep,sig,r,a,z] using proof
#print axioms plain_on
end OccupiedCube.Dense.Shell

namespace OccupiedCube.Dense.Shell
open Price Substitute Arms Lean.Grind Lean.Grind.Semiring Graph Graph.Signed Copies
variable {K : Type} [CommRing K] (s : Scalars K) (n : Nat)

def gain := s.v*(s.c*s.c)

def wideLine (x : Nat → K) :=
  (idealWide s n).app (Outer.expand (arity n) (prep n x))
def sample (x : Nat → K) (z : Full) (e : Nat) :=
  (wideLine s n x (OccupiedCube.encode (arity n) z.1.rank e,z.1.aux)).app
    (fun _ => 1) (warp n z.1.rank (Helper.state z))

theorem scalar (f : Nat) (y : Copies.State → K) (v : Copies.State) :
    (Copies.lift f (Op.scalar s.v)).app y v = s.v*y v := by
  simp only [Copies.lift,Op.scalar_apply,put_view]

theorem combine (f : Nat) (w : Copies.State) (A B C : Copies.Bank K) :
    (A - Copies.lift f (Op.scalar s.v) *
      (Op.scalar s.c * (Op.scalar s.c * (-B + -C)))).app (fun _ => 1) w =
    A.app (fun _ => 1) w + gain s * (B.app (fun _ => 1) w + C.app (fun _ => 1) w) := by
  simp only [Op.sub_apply,Op.mul_apply,scalar,Op.scalar_apply,Op.add_apply,Op.neg_apply,gain]
  grind

theorem formula (x : Nat → K) (z : Full) :
    (Copies.frame (Q n) (capacity n) n z.1.rank z.1.aux s.c s.u s.v
      (fun j a => signal (line n x j a))).app (fun _ => 1) (Helper.state z) =
    (single s n z.1.rank * prep n x z.1.rank z.1.aux).app (fun _ => 1)
      (warp n z.1.rank (Helper.state z)) +
    gain s * (sample s n x z 0 + sample s n x z 1) := by
  have r := combine s (Collector.hole (arity n) z.1.rank) (warp n z.1.rank (Helper.state z))
    (single s n z.1.rank * prep n x z.1.rank z.1.aux)
    (wideLine s n x (OccupiedCube.encode (arity n) z.1.rank 0,z.1.aux))
    (wideLine s n x (OccupiedCube.encode (arity n) z.1.rank 1,z.1.aux))
  rw [Copies.frame]
  simp only [Op.mul_apply,adjust_read,Outer.back,Op.neg_apply]
  have te : m n-1 = Rows.slots (Q n) := (taps n).symm
  have pe : prep n x = fun s a => Copies.adjust (Q n) n s * signal (line n x s a) := rfl
  simp only [sample,wideLine,idealWide,single,arity,hsize,te,pe,Op.mul_apply] at r ⊢
  rw [← r]
#print axioms formula
end OccupiedCube.Dense.Shell

namespace OccupiedCube.Dense.Shell
open Price Substitute Arms Lean.Grind Lean.Grind.Semiring Graph Graph.Signed
variable {K : Type} [CommRing K] (s : Scalars K) (n : Nat) {k D : Nat}
    (u : Supply n s.c k D)

def node := body n (gain s) (Helper.plain s n u) (wide s n u)
theorem billed :
    (node s n u).box.fee ≤ 22875*(chart n).size +
    Price.node (u.slot .control).fee (u.slot .rows).fee
      (u.slot .helpers).fee (u.slot .helpers).fee := by
  apply Nat.le_trans (cost _ _ _ _)
  have := wide_fee s n u
  omega

theorem wide_read (hn : 0<n) (x : Port.Bank K) (p d i : Nat) (hd : d<2^k)
    (hi : i<(chart n).size) (e : Nat) (he : e<2) :
    (wide s n u).eval s.c (wideInput n x) p d (need n i e) =
      sample s n (x p d) ((chart n).read i) e :=
  by
  have z := projected n _ _ (wideActs s n u p d hd hn _ _ (linked n x p d)) i hi e he
  rw [z];unfold sample wideLine;dsimp only

theorem output (hn : 0<n) (x : Port.Bank K) (p d i : Nat) (hd : d<2^k)
    (hi : i<(chart n).size) :
    (node s n u).box.eval s.c x p d i = Dense.frame s n (x p d) i := by
  rw [node,shell_eval _ _ _ _ _ _ _ _ _ hd hi,
    wide_read s n u hn _ _ _ _ hd hi _ (by decide : 0<2),
    wide_read s n u hn _ _ _ _ hd hi _ (by decide : 1<2),
    plain_on s n u hn _ _ _ _ hd hi]
  rw [← formula s n (x p d) ((chart n).read i)]
  rw [Dense.frame,Copies.execute]
  unfold line Dense.pull Helper.state
  dsimp only

def selector (k D : Nat) : Selector s k D :=
  fun n large u =>
    ⟨node s n u,output s n u (by have := decrease n large;omega),billed s n u⟩

#print axioms selector
end OccupiedCube.Dense.Shell

namespace Graph.Signed.Codec
variable {H m R w i : Nat}

def uncons (x : Control) : Control × Nat :=
  ((x.1,x.2.1,tail x.2.2),x.2.2 0)

def rebuild (p : Control × Nat) : Control :=
  (p.1.1,p.1.2.1,cons p.2 p.1.2.2)

theorem undo (p : Control × Nat) : uncons (rebuild p) = p := rfl
theorem redo (x : Control) : rebuild (uncons x) = x := by
  refine Prod.ext rfl (Prod.ext rfl ?_); funext j; cases j <;> rfl

def base (H m R w : Nat) : Codec Control :=
  let c := pair (all H m R w) (key w)
  { size := c.size, pos := c.pos
    ok := (all H m (R+1) w).ok
    read := fun j => rebuild (c.read j)
    rank := fun x => c.rank (uncons x)
    valid := fun j hj => by
      obtain ⟨⟨h,a,b⟩,k⟩ := c.valid j hj
      exact ⟨h,a,b,k⟩
    read_rank := fun x hx => by
      obtain ⟨h,a,b,k⟩ := hx
      rw [c.read_rank (uncons x) ⟨⟨h,a,b⟩,k⟩,redo]
    rank_read := fun j hj => c.rank_read j hj }

def swap (i j : Nat) := if j = i then 0 else if j = 0 then i else j
def rotate (i : Nat) (x : Control) : Control := (x.1,x.2.1,fun j => x.2.2 (swap i j))

theorem reverse (i : Nat) (x : Control) : rotate i (rotate i x) = x := by
  refine Prod.ext rfl (Prod.ext rfl ?_); funext j
  change x.2.2 (swap i (swap i j)) = _
  have h : swap i (swap i j) = j := by unfold swap; split <;> grind
  rw [h]

theorem complete (hi : i < R+1) {x : Control} (hx : (base H m R w).ok x) :
    (base H m R w).ok (rotate i x) := by
  obtain ⟨a,b,u⟩ := hx
  refine ⟨a,b,?_⟩
  change (regs (R+1) w).ok (fun j => x.2.2 (swap i j))
  change (regs (R+1) w).ok x.2.2 at u
  rw [regs,bank_ok] at u ⊢
  constructor
  · intro j hj
    apply u.1
    unfold swap
    grind
  · intro j hj
    have e : swap i j = j := by unfold swap; split <;> grind
    simp only [e,u.2 _ hj]

def rotated (C : Codec Control) (i : Nat) : Layout where
  size := C.size
  positive := C.pos
  read j := rotate i (C.read j)
  rank x := C.rank (rotate i x)

def perm (C : Codec Control) (i : Nat) (hc : ∀ x, C.ok x → C.ok (rotate i x)) :
    Key.Perm C.layout (rotated C i) where
  same := rfl
  into j := C.rank (rotate i (C.read j))
  back j := C.rank (rotate i (C.read j))
  forward j hj := C.read_rank _ (hc _ (C.valid j hj))
  reverse j hj := by
    change rotate i (C.read (C.rank (rotate i (C.read j))).val) = C.read j
    rw [C.read_rank _ (hc _ (C.valid j hj)),reverse]

theorem rotate_key (i u : Nat) (x : Control) :
    rotate i (Key.xorKey 0 u x) = Key.xorKey i u (rotate i x) := by
  refine Prod.ext rfl (Prod.ext rfl ?_); funext j
  by_cases h : j = i
  · subst j; simp [rotate,Key.xorKey,put,swap]
  · have h0 : swap i j ≠ 0 := by unfold swap; grind
    simp [rotate,Key.xorKey,put,h,h0]

theorem low (p : Control × Nat) (u : Nat) :
    rebuild (p.1,p.2 ^^^ u) = Key.xorKey 0 u (rebuild p) := by
  refine Prod.ext rfl (Prod.ext rfl ?_); funext j
  cases j <;> rfl

theorem aligned (H m R w i : Nat) : Key.Aligned (rotated (base H m R w) i) i w := by
  constructor
  · exact Nat.dvd_mul_left _ _
  · intro j _ u hu
    let b := 2^(4*w)
    have hb : 0 < b := Nat.pow_pos (by decide)
    have h : j%b ^^^ u < b := Nat.xor_lt_two_pow (Nat.mod_lt _ hb)
      (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*w ≤ 4*w)))
    change rotate i (rebuild ((all H m R w).read ((j/b*b + (j%b ^^^ u))/b),
      (j/b*b + (j%b ^^^ u))%b)) = Key.xorKey i u
      (rotate i (rebuild ((all H m R w).read (j/b),j%b)))
    rw [Port.div_at _ h,Port.mod_at _ h,← rotate_key,← low]

def selected (R i : Nat) := if i < R+1 then i else 0

def keys (H m R w : Nat) : Keys (base H m R w).layout w where
  bank i := rotated (base H m R w) (selected R i)
  perm i := perm (base H m R w) (selected R i) (fun _ hx =>
    complete (by unfold selected; split <;> omega) hx)

theorem keys_ready {K : Type} [Lean.Grind.CommRing K] {g : Nat} (hi : i < R+1)
    (hg : w < g) (hw : ∃ j : Nat, w = 2^j) (H m k : Nat) (b : Bool) :
    (keys H m R w).Ready g k (Expr.key (K:=K) i b) := by
  refine ⟨?_,hg,hw⟩
  change Key.Aligned (rotated (base H m R w) (selected R i)) i w
  rw [selected,ite_eq_left hi]
  exact aligned ..

#print axioms keys_ready
end Graph.Signed.Codec

namespace Graph.Signed.Codec
open Lean.Grind Lean.Grind.Semiring
variable {K : Type} [CommRing K] {H m R w k g₀ : Nat}

def Safe (C : Codec Control) (k : Nat) (t : Table K) : Prop :=
  ∀ x, C.ok x → ∀ e ∈ t, C.ok (e.src x) ∧ e.mask x < 2^k
def Allowed (R w k : Nat) (t : Payload K) : Prop :=
  ∀ x, (regs (R+1) w).ok x → ∀ e ∈ t, (regs (R+1) w).ok (e.src x) ∧ e.mask x < 2^k

omit [CommRing K] in
theorem Safe.fits {C : Codec Control} {t : Table K} (h : Safe C k t) : C.layout.Fits k t := by
  intro i hi e he
  obtain ⟨a,b⟩ := h _ (C.valid i hi) e he
  exact ⟨C.read_rank _ a,b⟩

theorem Safe.times {C : Codec Control} {t u : Table K} (h : Safe C k t) (j : Safe C k u) :
    Safe C k (Signed.times t u) := by
  intro x hx e he
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  obtain ⟨a,b⟩ := h _ hx p hp
  obtain ⟨c,d⟩ := j _ a q hq
  exact ⟨c,Nat.xor_lt_two_pow b d⟩

omit [CommRing K] in
theorem Safe.each {C : Codec Control} {I : Type} {is : List I} {f : I → Table K}
    (h : ∀ i ∈ is, Safe C k (f i)) : Safe C k (is.flatMap f) := by
  intro x hx e he
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp he
  exact h i hi x hx e he

omit [CommRing K] in
theorem Allowed.safe {t : Payload K} (h : Allowed R w k t) (H m : Nat) :
    Safe (base H m R w) k (t.map lift) := by
  intro x hx e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨a,b⟩ := h _ hx.2.2 p hp
  exact ⟨⟨hx.1,hx.2.1,a⟩,b⟩

theorem marker (v : V m) (hv : v.1 < H) : Safe (base H m R w) k (pure (G (K:=K) v)) := by
  intro x hx e he
  rw [pure,List.mem_singleton] at he; subst e
  exact ⟨⟨mark_ok v hv hx.1,hx.2⟩,Nat.pow_pos (by decide)⟩

theorem start (s : Mode) (v : V m) : Safe (base H m R w) k (pure (S (K:=K) s v)) := by
  intro x hx e he
  rw [pure,List.mem_singleton] at he; subst e
  exact ⟨hx,Nat.pow_pos (by decide)⟩

theorem finish (s : Mode) (v : V m) (hv : v.1 < H) :
    Safe (base H m R w) k (pure (B (K:=K) s v)) := by
  intro x hx e he
  rw [pure,List.mem_singleton] at he; subst e
  cases s with
  | forward => exact ⟨⟨hx.1,flip_ok hx.2.1 hv,hx.2.2⟩,Nat.pow_pos (by decide)⟩
  | decoder => exact ⟨hx,Nat.pow_pos (by decide)⟩

def Ends (H R w k : Nat) (us : List (Pin K m)) : Prop :=
  ∀ u ∈ us, u.1.1 < H ∧ Allowed R w k u.2

theorem Ends.init {us : List (Pin K m)} (h : Ends H R w k us) (s : Mode) :
    (base H m R w).layout.Fits k (us.flatMap (beginTable s)) := by
  apply Safe.fits; apply Safe.each
  intro u hu
  obtain ⟨v,p⟩ := h _ hu
  exact ((marker u.1 v).times (start s u.1)).times (p.safe H m)

theorem Ends.exit {us : List (Pin K m)} (h : Ends H R w k us) (s : Mode) :
    (base H m R w).layout.Fits k (us.flatMap (endTable s)) := by
  apply Safe.fits; apply Safe.each
  intro u hu
  obtain ⟨v,p⟩ := h _ hu
  exact ((finish s u.1 v).times (marker u.1 v)).times (p.safe H m)

def Legal (H R w k : Nat) : Family K m → Prop
  | .raw es => ∀ e ∈ es, e.src.1 < H ∧ e.dst.1 < H ∧ Allowed R w k e.weight
  | .join l r => Legal H R w k l ∧ Legal H R w k r
  | .prep i _ e => i < R+1 ∧ Legal H R w k e

theorem ready {e : Family K m} (h : Legal H R w k e)
    (hg : w < g₀) (hw : ∃ j : Nat, w = 2^j) :
    (keys H m R w).Ready g₀ k e.code := by
  induction e with
  | raw es =>
    rw [Family.code,Keys.Ready]
    apply Safe.fits; apply Safe.each
    intro e he
    obtain ⟨u,v,p⟩ := h e he
    exact ((marker e.dst v).times (marker e.src u)).times (p.safe H m)
  | join l r ih jh => exact ⟨ih h.1,jh h.2⟩
  | prep i c e ih =>
    have p := keys_ready (K:=K) h.1 hg hw H m k c
    exact ⟨p,ih h.2,p⟩

omit [CommRing K] in
theorem local_ok (i : Nat) (hi : i < R+1) (p u : Nat → Nat) (a : Nat → K)
    (hp : ∀ n, n < 2^(4*w) → p n < 2^(4*w)) (hu : ∀ n, n < 2^(4*w) → u n < 2^k) :
    Allowed R w k [localEdit i p a u] := by
  intro x hx e he
  rw [List.mem_singleton] at he; subst e
  rw [regs,bank_ok] at hx
  refine ⟨?_,hu _ (hx.1 _ hi)⟩
  rw [regs,bank_ok]
  constructor
  · intro j hj
    by_cases h : j = i
    · subst j
      simpa only [localEdit,put,ite_true] using (show (key w).ok (p (x i)) from hp _ (hx.1 _ hi))
    · simpa only [localEdit,put,ite_eq_right h] using hx.1 j hj
  · intro j hj
    simp [localEdit,put,show j ≠ i by omega,hx.2 _ hj]

#print axioms ready
#print axioms local_ok
end Graph.Signed.Codec

namespace Graph.Signed
open Lean.Grind Lean.Grind.Semiring
variable {K : Type} [CommRing K] {m : Nat}

structure Scope where
  sites : Nat → Prop
  guard : Option Nat

namespace Scope
variable {s r : Scope} {p q : Atom K} {S T : Nat → Prop}

def Fits (s : Scope) (p : Atom K) : Prop :=
  Uses p s.sites ∧ ∀ j, s.guard = some j → Guard p j

def Apart (s r : Scope) : Prop :=
  (∀ i, s.sites i → ¬ r.sites i) ∨ ∃ j, s.guard = some j ∧ r.guard = some j

def Covers (s : Scope) (t : Payload K) := ∀ p ∈ t, s.Fits p

theorem separate {t u : Payload K} (a : s.Covers t) (b : r.Covers u) (h : s.Apart r) :
    Separated t u := by
  intro p hp q hq
  rcases h with c | ⟨i,hi,hj⟩
  · exact .inl ⟨_,_,(a p hp).1,(b q hq).1,c⟩
  · exact .inr ⟨i,(a p hp).2 _ hi,(b q hq).2 _ hj⟩

omit [CommRing K] in
theorem wider (a : Uses p S) (h : ∀ j, S j → T j) : Uses p T := by
  constructor
  · exact fun x i hi => a.1 x i (fun u => hi (h i u))
  · intro x y hh
    obtain ⟨u,v,t⟩ := a.2 x y (fun i hi => hh i (h i hi))
    refine ⟨u,v,?_⟩
    intro i hi; by_cases g : S i
    · exact t i g
    · rw [a.1 _ _ g,a.1 _ _ g,hh _ hi]

def product (p q : Atom K) : Atom K :=
  ⟨fun x => q.src (p.src x),fun x => p.c x * q.c (p.src x),
    fun x => p.mask x ^^^ q.mask (p.src x)⟩

theorem used (a : Uses p S) (b : Uses q S) : Uses (product p q) S := by
  constructor
  · intro x i hi
    simp only [product,b.1 _ _ hi,a.1 _ _ hi]
  · intro x y h
    obtain ⟨u,v,t⟩ := a.2 x y h
    obtain ⟨j,k,l⟩ := b.2 _ _ t
    exact ⟨by simp only [product,u,j],by simp only [product,v,k],l⟩

theorem left {i : Nat} (a : Uses p (· = i)) (hi : s.sites i)
    (hn : s.guard ≠ some i) (b : s.Fits q) : s.Fits (product p q) := by
  refine ⟨used (wider a (by intro j hj; subst j; exact hi)) b.1,?_⟩
  intro j hj x hx
  have eq : p.src x j = x j := a.1 x j (fun u => hn (hj.trans (congrArg some u)))
  have ne : q.c (p.src x) ≠ 0 := by intro e; apply hx; simp [product,e,mul_zero]
  obtain ⟨u,v⟩ := b.2 j hj _ ne
  exact ⟨eq.symm.trans u,v⟩

theorem right {i : Nat} (a : Uses q (· = i)) (hi : s.sites i)
    (hn : s.guard ≠ some i) (b : s.Fits p) : s.Fits (product p q) := by
  refine ⟨used b.1 (wider a (by intro j hj; subst j; exact hi)),?_⟩
  intro j hj x hx
  have ne : p.c x ≠ 0 := by intro e; apply hx; simp [product,e,zero_mul]
  obtain ⟨u,v⟩ := b.2 j hj _ ne
  exact ⟨u,(a.1 _ j (fun e => hn (hj.trans (congrArg some e)))).trans v⟩

def On (i : Nat) (t : Table K) : Prop := ∀ e ∈ t, Uses (strip e) (· = i)

theorem on_times {i : Nat} {t u : Table K} (a : On i t) (b : On i u)
    (f : Free t) (g : Free u) : On i (times t u) := by
  intro e he
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  rw [← f _ hp,← g _ hq]
  exact used (a p hp) (b q hq)

theorem on_prep (i w : Nat) (t : K) (c : Bool) : On i (Key.prep w t i c) := by
  have d : Free (pure (Key.diagonal (K:=K) i w c)) := by
    intro e he; rw [pure,List.mem_singleton] at he; subst e; rfl
  have a : On i (pure (Key.diagonal (K:=K) i w c)) := by
    intro e he; rw [pure,List.mem_singleton] at he; subst e
    constructor
    · exact fun _ _ _ => rfl
    · intro x y h
      have eq := h i rfl
      refine ⟨?_,rfl,h⟩
      simp [strip,Key.diagonal,eq]
  have cat {f : Nat → Table K} (h : ∀ j, On i (f j) ∧ Free (f j)) (n : Nat) :
      On i (Key.cat f n) ∧ Free (Key.cat f n) := by
    induction n with
    | zero => constructor <;> intro e he <;> contradiction
    | succ n ih =>
      constructor <;> intro e he <;> rw [Key.cat,List.mem_append] at he
      · exact he.elim (ih.1 e) ((h n).1 e)
      · exact he.elim (ih.2 e) ((h n).2 e)
  have u : On i (Key.kernel i w t) ∧ Free (Key.kernel i w t) := by
    unfold Key.kernel
    apply cat; intro j; apply cat; intro l
    constructor <;> intro e he <;> rw [pure,List.mem_singleton] at he <;> subst e
    · exact oneSite i (fun x => x ^^^ (l*2^w+j)) (fun _ => t^w * Window.sign w j l)
        (fun _ => 0)
    · rfl
  exact on_times a (on_times u.1 a u.2 d) d (free_times u.2 d)

theorem dress_ok {i : Nat} (hi : s.sites i) (hn : s.guard ≠ some i)
    (w : Nat) (t : K) (c : Bool) {e : Move K m} (v : s.Covers e.weight) :
    s.Covers (dress (Key.prep w t i c) e).weight := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
  obtain ⟨z,hz,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
  rw [← free_prep i w t c _ ha,← free_prep i w t c _ hd]
  exact left (on_prep i w t c _ ha) hi hn
    (right (on_prep i w t c _ hd) hi hn (v u hu))

#print axioms dress_ok
end Scope
end Graph.Signed


namespace PaperCutoff
open Lean.Grind
universe u
variable {R : Type u} [Ring R]

def delta (D x : R) : R := x*D - D*x
def stepU (D H x : R) : R := x*D - H*x
def stepV (D H x : R) : R := D*x - x*H

def run (s : R → R) : Nat → R
  | 0 => 1
  | k+1 => s (run s k)


inductive Words (F C : R) : Nat → R → Prop where
  | unit : Words F C 0 1
  | zero {n} : Words F C n 0
  | diff {n x y} : Words F C n x → Words F C n y → Words F C n (x-y)
  | f {n x} : Words F C n x → Words F C (n+1) (F*x)
  | c {n x} : Words F C n x → Words F C (n+2) (C*x)

variable {D F C x : R} {n : Nat}

theorem Words.rightF (h : Words F C n x) : Words F C (n+1) (x*F) := by
  induction h with
  | unit => exact (show F*1 = 1*F by grind) ▸ (Words.f Words.unit)
  | zero => rw [Semiring.zero_mul]; exact .zero
  | @diff n x y _ _ ih jh =>
    rw [show (x-y)*F = x*F-y*F by grind]
    exact .diff ih jh
  | f _ ih => rw [Semiring.mul_assoc]; exact .f ih
  | c _ ih => rw [Semiring.mul_assoc]; exact .c ih

theorem Words.deriv (h : Words F C n x) (hF : delta D F = C) (hC : delta D C = 0) :
    Words F C (n+1) (delta D x) := by
  induction h with
  | unit => rw [show delta D 1 = 0 by unfold delta; grind]; exact .zero
  | zero => rw [show delta D 0 = 0 by unfold delta; grind]; exact .zero
  | @diff n x y _ _ ih jh =>
    rw [show delta D (x-y) = delta D x - delta D y by unfold delta; grind]
    exact .diff ih jh
  | @f n x _ ih =>
    rw [show delta D (F*x) = delta D F*x - (0-F*delta D x) by unfold delta; grind, hF]
    exact .diff (.c ‹_›) (.diff .zero (.f ih))
  | @c n x _ ih =>
    rw [show delta D (C*x) = delta D C*x + C*delta D x by unfold delta; grind, hC, Semiring.zero_mul, AddCommMonoid.zero_add]
    exact .c ih

theorem both_words (hC : delta D (delta D F) = 0) (k : Nat) :
    Words F (delta D F) k (run (stepU D (D+F)) k) ∧
    Words F (delta D F) k (run (stepV D (D+F)) k) := by
  induction k with
  | zero => exact ⟨.unit, .unit⟩
  | succ k ih =>
    rw [run, run]
    constructor
    · rw [show ∀ y, stepU D (D+F) y = delta D y - F*y by intro y; unfold stepU delta; grind]
      exact .diff (ih.1.deriv rfl hC) (.f ih.1)
    · rw [show ∀ y, stepV D (D+F) y = (0-delta D y) - y*F by intro y; unfold stepV delta; grind]
      exact .diff (.diff .zero (ih.2.deriv rfl hC)) ih.2.rightF


theorem Words.kill (h : Words F C n x) (Gap : Nat → R → Prop) (ell : Nat)
    (gF : ∀ j z, Gap j z → Gap (j+1) (z*F))
    (gC : ∀ j z, Gap j z → Gap (j+1) (z*C))
    (dead : ∀ j z, ell ≤ j → Gap j z → z = 0)
    (j : Nat) (z : R) (hz : Gap j z) (hn : 2*ell ≤ n+2*j+1) : z*x = 0 := by
  induction h generalizing j z with
  | unit => rw [Semiring.mul_one]; exact dead j z (by omega) hz
  | zero => exact Semiring.mul_zero z
  | @diff n x y _ _ ih jh =>
    have a := ih j z hz hn
    have b := jh j z hz hn
    rw [show z*(x-y) = z*x-z*y by grind (ematch := 0), a, b, AddCommGroup.sub_self]
  | f _ ih => rw [← Semiring.mul_assoc]; exact ih _ _ (gF j z hz) (by omega)
  | c _ ih => rw [← Semiring.mul_assoc]; exact ih _ _ (gC j z hz) (by omega)

theorem filtered (D F : R) (ell : Nat) (Gap : Nat → R → Prop)
    (one : Gap 0 1)
    (sub : ∀ j z w, Gap j z → Gap j w → Gap j (z-w))
    (gD : ∀ j z, Gap j z → Gap j (z*D))
    (gF : ∀ j z, Gap j z → Gap (j+1) (z*F))
    (dead : ∀ j z, ell ≤ j → Gap j z → z = 0)
    (hC : delta D (delta D F) = 0) (k : Nat) (hk : 2*ell ≤ k+1) :
    run (stepU D (D+F)) k = 0 ∧ run (stepV D (D+F)) k = 0 := by
  have gC : ∀ j z, Gap j z → Gap (j+1) (z*delta D F) := by
    intro j z hz
    rw [show z*delta D F = z*F*D - z*D*F by unfold delta; grind (ematch := 0)]
    exact sub _ _ _ (gD _ _ (gF j z hz)) (gF _ _ (gD j z hz))
  have kill : ∀ y, Words F (delta D F) k y → y = 0 := by
    intro y hy
    rw [← Semiring.one_mul y]
    exact hy.kill Gap ell gF gC dead 0 1 one (by omega)
  have w := both_words hC k
  exact ⟨kill _ w.1, kill _ w.2⟩

#print axioms filtered


def scale (m : Nat) (x : R) := @Nat.cast R Semiring.natCast m * x
def fac : Nat → Nat
  | 0 => 1
  | n+1 => fac n * (n+1)

theorem scale_succ (m : Nat) (z : R) : scale (m+1) z = scale m z + z := by
  unfold scale
  rw [Semiring.natCast_succ, Semiring.right_distrib, Semiring.one_mul]

theorem scale_mul (m n : Nat) (z : R) : scale (m*n) z = scale m (scale n z) := by
  unfold scale
  rw [Semiring.natCast_mul, Semiring.mul_assoc]

theorem run_scaled (s : R → R) (S : Nat → R)
    (s0 : s 0 = 0) (sa : ∀ y z, s (y+z) = s y + s z)
    (init : S 0 = 1) (recS : ∀ m, scale (m+1) (S (m+1)) = s (S m)) (k : Nat) :
    scale (fac k) (S k) = run s k := by
  have lin : ∀ m y, scale m (s y) = s (scale m y) := by
    intro m y
    induction m with
    | zero =>
      unfold scale
      rw [Semiring.natCast_zero,
          Semiring.zero_mul, Semiring.zero_mul, s0]
    | succ m ih => rw [scale_succ, scale_succ, sa, ih]
  induction k with
  | zero =>
    rw [fac, init, run]
    unfold scale
    rw [Semiring.natCast_one, Semiring.one_mul]
  | succ k ih => rw [fac, scale_mul, recS, lin, ih, run]


theorem coefficients (D H : R) (ell : Nat) (Gap : Nat → R → Prop)
    (one : Gap 0 1)
    (sub : ∀ j z w, Gap j z → Gap j w → Gap j (z-w))
    (gD : ∀ j z, Gap j z → Gap j (z*D))
    (gF : ∀ j z, Gap j z → Gap (j+1) (z*(H-D)))
    (dead : ∀ j z, ell ≤ j → Gap j z → z = 0)
    (hC : delta D (delta D H) = 0)
    (U V : Nat → R) (u0 : U 0 = 1) (v0 : V 0 = 1)
    (u : ∀ j, scale (j+1) (U (j+1)) = stepU D H (U j))
    (v : ∀ j, scale (j+1) (V (j+1)) = stepV D H (V j))
    (k : Nat) (hk : 2*(ell-1) < k) (cancel : ∀ z : R, scale (fac k) z = 0 → z = 0) :
    U k = 0 ∧ V k = 0 := by
  have hh : delta D (H-D) = delta D H := by unfold delta; grind (ematch := 0)
  have h := filtered D (H-D) ell Gap one sub gD gF dead (by rw [hh, hC]) k (by omega)
  rw [show D+(H-D) = H by grind (ematch := 0)] at h
  constructor
  · apply cancel
    rw [run_scaled _ _ _ _ u0 u k]
    · exact h.1
    · unfold stepU; grind (ematch := 0)
    · intro y z; unfold stepU; grind (ematch := 0)
  · apply cancel
    rw [run_scaled _ _ _ _ v0 v k]
    · exact h.2
    · unfold stepV; grind (ematch := 0)
    · intro y z; unfold stepV; grind (ematch := 0)

#print axioms coefficients
end PaperCutoff



namespace PaperCompact
open Lean.Grind Lean.Grind.Semiring PaperCutoff Graph.Slices
variable {R : Type} [Ring R]

theorem zeroScale (z : R) : scale 0 z = 0 := by
  unfold scale
  rw [natCast_zero, zero_mul]

theorem scaleAdd (j k : Nat) (z : R) : scale (j+k) z = scale j z + scale k z := by
  induction k with
  | zero => rw [Nat.add_zero,zeroScale,add_zero]
  | succ k ih => rw [← Nat.add_assoc,scale_succ,ih,scale_succ,add_assoc]

theorem scalePlus (i : Nat) (a b : R) : scale i (a+b) = scale i a + scale i b := by
  unfold scale
  rw [left_distrib]

theorem scaleLeft (i : Nat) (a b : R) : scale i (a*b) = scale i a * b := by
  unfold scale
  rw [mul_assoc]

theorem scaleRight (i : Nat) (a b : R) : scale i (a*b) = a * scale i b := by
  induction i with
  | zero => rw [zeroScale,zeroScale,mul_zero]
  | succ k ih => rw [scale_succ,scale_succ,ih,left_distrib]


structure Division (R : Type) [Ring R] where
  inv : Nat → R
  ok : ∀ k, scale (k+1) (inv k) = 1

variable (q : Division R)

theorem Division.out (i : Nat) (z : R) : scale (i+1) (q.inv i * z) = z := by
  rw [scaleLeft,q.ok,one_mul]

theorem Division.into (i : Nat) (z : R) : q.inv i * scale (i+1) z = z := by
  rw [← scaleRight,q.out]

include q in
theorem Division.cancel (i : Nat) (a b : R) (h : scale (i+1) a = scale (i+1) b) : a = b := by
  rw [← q.into i a,h,q.into]

theorem Division.central (i : Nat) (z : R) : q.inv i * z = z * q.inv i := by
  apply q.cancel i
  rw [q.out,scaleRight,q.ok,mul_one]

include q in
theorem Division.factorial (k : Nat) (z : R) (h : scale (fac k) z = 0) : z = 0 := by
  induction k generalizing z with
  | zero =>
    unfold scale at h
    rw [fac,natCast_one,one_mul] at h
    exact h
  | succ k ih =>
    rw [fac,scale_mul] at h
    rw [← q.into k z,ih _ h,mul_zero]


def Link (X Y : R) (s : Nat) (f : Nat → R) :=
  ∀ k, scale (s+k+1) (f (k+1)) = X * f k - f k * Y

theorem Link.drop {Y Z : R} {s : Nat} {g : Nat → R} (h : Link Y Z s g) :
    Link Y Z (s+1) (tail g) := by
  intro k
  rw [show s+1+k = s+(k+1) by omega]
  exact h (k+1)

variable {X Y Z : R} {f g : Nat → R}


theorem carry (hf : Link X Y 0 f) (s : Nat) (hg : Link Y Z s g) (k : Nat) :
    scale (s+k+1) (dot f g (k+1)) =
    X * dot f g k - dot f g k * Z + f (k+1) * scale s (g 0) := by
  have left (s k : Nat) (g : Nat → R) : scale (s+k+1) (f (k+1)*g 0) =
      f (k+1) * scale s (g 0) + (X * f k - f k * Y) * g 0 := by
    have h := hf k
    rw [Nat.zero_add] at h
    rw [Nat.add_assoc,scaleAdd,scaleRight,scaleLeft,h]
  induction k generalizing s g with
  | zero =>
    rw [dot.eq_2 f g 0,scalePlus,left s 0 g,dot,dot,scaleRight]
    change _ + f 0 * scale (s+0+1) (g (0+1)) = _
    rw [hg 0]
    grind (ematch := 0)
  | succ k ih =>
    rw [dot,scalePlus,left,show s+(k+1)+1 = (s+1)+k+1 by omega,
        ih (s+1) hg.drop,dot]
    have h : scale (s+1) (tail g 0) = Y * g 0 - g 0 * Z := hg 0
    rw [h]
    grind (ematch := 0)

theorem Link.join (hf : Link X Y 0 f) (hg : Link Y Z 0 g) : Link X Z 0 (dot f g) := by
  intro k
  rw [carry hf 0 hg,zeroScale,mul_zero,add_zero]

def exp (A : R) : Nat → R
  | 0 => 1
  | k+1 => q.inv k * (A * exp A k)

theorem expLeft (A : R) : Link A 0 0 (exp q A) := by
  intro k
  rw [Nat.zero_add,exp,q.out,mul_zero]
  grind (ematch := 0)

theorem commutes (A : R) (k : Nat) : exp q A k * A = A * exp q A k := by
  induction k with
  | zero => rw [exp,one_mul,mul_one]
  | succ k ih =>
    rw [exp,mul_assoc,mul_assoc,ih,← mul_assoc A (q.inv k),← q.central,mul_assoc]

theorem expRight (A : R) : Link 0 (-A) 0 (exp q A) := by
  intro k
  rw [Nat.zero_add,exp,q.out]
  rw [← commutes q A k]
  grind (ematch := 0)

include q in
theorem unique (hf : Link X Y 0 f) (hg : Link X Y 0 g) (h : f 0 = g 0) : f = g := by
  funext k
  induction k with
  | zero => exact h
  | succ k ih =>
    apply q.cancel k
    have a := hf k
    have b := hg k
    rw [Nat.zero_add,ih] at a
    rw [Nat.zero_add] at b
    exact a.trans b.symm


def triangle (A B : R) := dot (exp q A) (exp q B)

theorem triangleLink (A B : R) : Link A (-B) 0 (triangle q A B) :=
  (expLeft q A).join (expRight q B)

theorem triangleStart (A B : R) : triangle q A B 0 = 1 := by
  rw [triangle,dot,exp,exp,one_mul]

theorem contract (H D : R) :
    dot (exp q H) (triangle q (-H) D) = exp q D ∧
    dot (triangle q D (-H)) (exp q H) = exp q D := by
  have h : Link D H 0 (triangle q D (-H)) := by
    have a := triangleLink q D (-H)
    rw [show - -H = H by grind] at a
    exact a
  constructor
  · apply unique q ((expRight q H).join (triangleLink q (-H) D)) (expRight q D)
    rw [dot,triangleStart,exp,exp,one_mul]
  · apply unique q (h.join (expLeft q H)) (expLeft q D)
    rw [dot,triangleStart,exp,exp,one_mul]

#print axioms contract
end PaperCompact

namespace PaperCompact
open Lean.Grind Lean.Grind.Semiring PaperCutoff Graph.Slices
variable {R : Type} [Ring R] (q : Division R)


def total (f : Nat → R) : Nat → R
  | 0 => f 0
  | k+1 => total f k + f (k+1)

def Through (f : Nat → R) (n : Nat) := ∀ k, n < k → f k = 0

theorem totalStep (f g : Nat → R) (k : Nat) :
    total (dot f g) (k+1) = total f (k+1) * g 0 + total (dot f (tail g)) k := by
  induction k with
  | zero =>
    simp only [total,dot,right_distrib,add_assoc]
  | succ k ih =>
    rw [total,ih,dot.eq_2 f g (k+1),total.eq_2 f (k+1),total.eq_2 (dot f (tail g)) k]
    grind (ematch := 0)

theorem totalZeros (f g : Nat → R) (h : ∀ i, g i = 0) (n : Nat) :
    total (dot f g) n = 0 ∧ dot f g n = 0 := by
  induction n generalizing g with
  | zero => simp only [total,dot,h,mul_zero,and_self]
  | succ k ih =>
    rw [totalStep,dot.eq_2 f g k,h,mul_zero,mul_zero]
    have a := ih (tail g) (fun i => h _)
    rw [a.1,a.2,add_zero]
    exact ⟨rfl,rfl⟩

theorem totalTail (f : Nat → R) (k : Nat) :
    total f (k+1) = f 0 + total (tail f) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [total,ih,total.eq_2 (tail f) k,add_assoc]
    rfl

variable {f g : Nat → R} {n m : Nat}

theorem Through.fixed (hf : Through f n) (k : Nat) (hk : n ≤ k) :
    total f k = total f n := by
  induction k with
  | zero => rw [show n = 0 by omega]
  | succ k ih =>
    by_cases h : n = k+1
    · rw [h]
    rw [total,hf _ (by omega),add_zero,ih (by omega)]


theorem Through.product (hf : Through f n) (hg : Through g m) :
    Through (dot f g) (n+m) ∧ total (dot f g) (n+m) = total f n * total g m := by
  induction m generalizing g with
  | zero =>
    have z := totalZeros f (tail g) (fun i => hg _ (by omega))
    constructor
    · intro k hk
      cases k with
      | zero => omega
      | succ k => rw [dot.eq_2 f g k,hf _ (by omega),zero_mul,(z k).2,add_zero]
    · cases n with
      | zero => rfl
      | succ n =>
        rw [Nat.add_zero,totalStep,(z n).1,add_zero,total.eq_1 g]
  | succ m ih =>
    have h : Through (tail g) m := fun k hk => hg _ (by omega)
    obtain ⟨b,e⟩ := ih h
    constructor
    · intro k hk
      cases k with
      | zero => omega
      | succ k => rw [dot.eq_2 f g k,hf _ (by omega),zero_mul,b _ (by omega),add_zero]
    · rw [← Nat.add_assoc,totalStep,hf.fixed _ (by omega),e,totalTail g,left_distrib]


theorem shorten (D H : R) (ell : Nat) (Gap : Nat → R → Prop)
    (one : Gap 0 1)
    (sub : ∀ j z w, Gap j z → Gap j w → Gap j (z-w))
    (gD : ∀ j z, Gap j z → Gap j (z*D))
    (gF : ∀ j z, Gap j z → Gap (j+1) (z*(H-D)))
    (dead : ∀ j z, ell ≤ j → Gap j z → z = 0)
    (hC : delta D (delta D H) = 0) :
    Through (triangle q (-H) D) (2*(ell-1)) ∧
    Through (triangle q D (-H)) (2*(ell-1)) := by
  have all (k : Nat) (hk : 2*(ell-1) < k) :=
    coefficients D H ell Gap one sub gD gF dead hC _ _ (triangleStart q (-H) D)
      (triangleStart q D (-H)) (by
        intro j
        have a := triangleLink q (-H) D j
        rw [Nat.zero_add] at a
        rw [a]
        unfold stepU
        grind (ematch := 0)) (by
        intro j
        have a := triangleLink q D (-H) j
        rw [Nat.zero_add] at a
        rw [a]
        unfold stepV
        grind (ematch := 0)) k hk (q.factorial k)
  exact ⟨fun k hk => (all k hk).1,fun k hk => (all k hk).2⟩

theorem corrected {H D : R} (h : Through (exp q H) n) (d : Through (exp q D) n)
    (u : Through (triangle q (-H) D) m) (v : Through (triangle q D (-H)) m) :
    total (exp q H) n * total (triangle q (-H) D) m = total (exp q D) n ∧
    total (triangle q D (-H)) m * total (exp q H) n = total (exp q D) n := by
  obtain ⟨a,b⟩ := contract q H D
  rw [← (h.product u).2,← (v.product h).2,a,b,d.fixed (n+m) (by omega),
    d.fixed (m+n) (by omega)]
  exact ⟨rfl,rfl⟩

#print axioms corrected
#print axioms shorten
end PaperCompact


namespace PaperCompact
open Lean.Grind Lean.Grind.Semiring PaperCutoff Graph.Slices
variable {R : Type} [Ring R] (q : Division R)

theorem dotPlus (f g h : Nat → R) (k : Nat) :
    dot f (fun i => g i + h i) k = dot f g k + dot f h k := by
  induction k generalizing g h with
  | zero => simp only [dot,left_distrib]
  | succ k ih =>
    have e : tail (fun i => g i + h i) = fun i => tail g i + tail h i := rfl
    rw [dot,e,ih,dot.eq_2 f g k,dot.eq_2 f h k]
    grind (ematch := 0)

theorem dotTotal (f g : Nat → R) (k : Nat) :
    dot f (total g) k = total (dot f g) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : tail (total g) = fun i => total g i + tail g i := rfl
    rw [dot.eq_2 f (total g) k,e,dotPlus,ih,total.eq_2 (dot f g) k,
        dot.eq_2 f g k,total.eq_1 g]
    grind (ematch := 0)

theorem dotLast (f g : Nat → R) (k : Nat) :
    dot f g (k+1) = dot (tail f) g k + f 0 * g (k+1) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [dot.eq_2 f g (k+1),ih,dot.eq_2 (tail f) g k,Semiring.add_assoc (tail f (k+1) * g 0)]
    rfl



structure State (R : Type) where
  b : R
  p : R
  y : R

def loop (A B x : R) (r : Nat) : Nat → State R
  | 0 => ⟨x,x,x⟩
  | j+1 =>
    let t := loop A B x r j
    let b := q.inv j * (B*t.b)
    let p := t.p + b
    ⟨b,p,p + q.inv (r-(j+1)) * (A*t.y)⟩

def applyTriangle (A B x : R) (r : Nat) := (loop q A B x r r).y

def shift (f : Nat → R) (s : Nat) := fun k => f (s+k)

theorem loopInvariant (A B x : R) (r j s : Nat) (sum : s+j=r) :
    let t := loop q A B x r j
    t.b = exp q B j * x ∧ t.p = total (exp q B) j * x ∧
    exp q A s * t.y = dot (shift (exp q A) s) (total (exp q B)) j * x := by
  induction j generalizing s with
  | zero =>
    have e : shift (exp q A) s 0 = exp q A s := rfl
    simp only [loop,dot,total,e,exp.eq_1,one_mul,mul_one,and_self]
  | succ j ih =>
    obtain ⟨a,b,c⟩ := ih (s+1) (by omega)
    let t := loop q A B x r j
    have h : q.inv j * (B*t.b) = exp q B (j+1)*x := by
      rw [show t.b = _ from a,exp]
      simp only [mul_assoc]
    have p : t.p + q.inv j * (B*t.b) = total (exp q B) (j+1)*x := by
      rw [show t.p = _ from b,h,total,right_distrib]
    have y : exp q A s * (q.inv s * (A*t.y)) =
        dot (shift (exp q A) (s+1)) (total (exp q B)) j * x := by
      rw [← c,exp.eq_2 q A s,← mul_assoc,← q.central, mul_assoc,
        ← mul_assoc (exp q A s),commutes,mul_assoc]
      simp only [t,mul_assoc]
    have e : tail (shift (exp q A) s) = shift (exp q A) (s+1) := by
      funext i
      unfold tail shift
      rw [show s+(i+1) = s+1+i by omega]
    refine ⟨h,p,?_⟩
    change exp q A s * ((t.p + q.inv j * (B*t.b)) + q.inv (r-(j+1)) * (A*t.y)) = _
    rw [p,show r-(j+1)=s by omega,left_distrib,y,dotLast,e,right_distrib,add_comm]
    rw [show shift (exp q A) s 0 = exp q A s from rfl,mul_assoc]

theorem executable (A B x : R) (r : Nat) :
    applyTriangle q A B x r = total (triangle q A B) r * x := by
  have h := (loopInvariant q A B x r r 0 (by omega)).2.2
  have e : shift (exp q A) 0 = exp q A := by funext k; simp [shift]
  rw [e,exp.eq_1,one_mul,dotTotal] at h
  exact h

#print axioms executable
end PaperCompact


namespace PaperSupport
open Lean.Grind
universe u v w
variable {R : Type u} [Ring R] {I : Type v} {K : Type w} [Ring K]

def High (label : I → Nat) (a : Nat) (x : I → K) : Prop :=
  ∀ i, label i < a → x i = 0

def Gap (label : I → Nat) (act : R → (I → K) → I → K) (j : Nat) (A : R) : Prop :=
  ∀ a x, High label a x → High label (a+j) (act A x)


theorem laws (label : I → Nat) (act : R → (I → K) → I → K)
    (unit : ∀ x, act 1 x = x)
    (diff : ∀ A B x i, act (A-B) x i = act A x i - act B x i)
    (comp : ∀ A B x, act (A*B) x = act A (act B x))
    (point : ∀ A, (∀ x i, act A x i = 0) → A = 0)
    (ell : Nat) (bound : ∀ i, label i < ell)
    (D F : R) (d : Gap label act 0 D) (f : Gap label act 1 F) :
    Gap label act 0 1 ∧
    (∀ j z w, Gap label act j z → Gap label act j w → Gap label act j (z-w)) ∧
    (∀ j z, Gap label act j z → Gap label act j (z*D)) ∧
    (∀ j z, Gap label act j z → Gap label act (j+1) (z*F)) ∧
    (∀ j z, ell ≤ j → Gap label act j z → z = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a x hx
    rw [unit]
    exact hx
  · intro j z w hz hw a x hx i hi
    rw [diff, hz a x hx i hi, hw a x hx i hi, AddCommGroup.sub_self]
  · intro j z hz a x hx
    rw [comp]
    exact hz a _ (d a x hx)
  · intro j z hz a x hx
    rw [comp, show a + (j+1) = a+1+j by omega]
    exact hz (a+1) _ (f a x hx)
  · intro j z hj hz
    apply point
    intro x i
    exact hz 0 x (by intro t ht; omega) i (by have := bound i; omega)

#print axioms laws
end PaperSupport


namespace PaperCompact
open Lean.Grind Lean.Grind.Semiring PaperSupport PaperCutoff Graph.Slices
variable {R : Type} [Ring R] (q : Division R)

def pageSum : List R → R
  | [] => 0
  | u::us => u + pageSum us

def pageProduct : List R → R
  | [] => 1
  | u::us => (1+u) * pageProduct us


def Pages : List R → Prop
  | [] => True
  | u::us => u*u=0 ∧ u * pageSum us = pageSum us * u ∧ Pages us

theorem expComm {A B : R} (h : A*B = B*A) (k : Nat) :
    A * exp q B k = exp q B k * A := by
  induction k with
  | zero => rw [exp,one_mul,mul_one]
  | succ k ih =>
    rw [exp,← mul_assoc,← q.central,mul_assoc,← mul_assoc A B,h]
    simp only [mul_assoc,ih]

theorem expSplit {A B : R} (h : A*B = B*A) :
    exp q (A+B) = dot (exp q A) (exp q B) := by
  have a : Link (-A) (-(A+B)) 0 (exp q B) := by
    intro k
    rw [Nat.zero_add,exp,q.out]
    rw [show (-A) * exp q B k - exp q B k * -(A+B) =
        (exp q B k*A - A*exp q B k) + exp q B k*B by grind (ematch := 0),
      expComm q h,commutes]
    grind (ematch := 0)
  apply unique q (expRight q (A+B)) ((expRight q A).join a)
  rw [dot,exp,exp,exp,one_mul]

theorem expVanish (A : R) (k : Nat) (h : exp q A (k+1) = 0) : Through (exp q A) k := by
  intro i hi
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i=k
    · rw [e,h]
    rw [exp,ih (by omega),mul_zero,mul_zero]

theorem pages (us : List R) (ok : Pages us) :
    Through (exp q (pageSum us)) us.length ∧
    total (exp q (pageSum us)) us.length = pageProduct us := by
  induction us with
  | nil =>
    refine ⟨expVanish q 0 0 ?_,rfl⟩
    rw [exp.eq_2,zero_mul,mul_zero]
  | cons u us ih =>
    obtain ⟨s,c,p⟩ := ok
    obtain ⟨a,b⟩ := ih p
    have unit : q.inv 0 = 1 := by
      have h := q.ok 0
      rw [scale_succ,zeroScale,AddCommMonoid.zero_add] at h
      exact h
    have e : exp q u 1 = u := by
      rw [exp.eq_2,exp,unit,one_mul,mul_one]
    have kill : Through (exp q u) 1 := expVanish q u 1 (by rw [exp,e,s,mul_zero])
    rw [pageSum,expSplit q c,List.length_cons,show us.length+1=1+us.length by omega]
    exact ⟨(kill.product a).1,by rw [(kill.product a).2,b,total,e, total,exp,pageProduct]⟩

theorem pageLimit (H : R) (n : Nat) (Gap : Nat → R → Prop)
    (one : Gap 0 1) (step : ∀ i x, Gap i x → Gap (i+1) (x*H))
    (dead : ∀ i x, n+1 ≤ i → Gap i x → x=0) :
    Through (exp q H) n := by
  let s := fun x => x*H
  have scaled : ∀ i, scale (i+1) (exp q H (i+1)) = s (exp q H i) := by
    intro i
    rw [exp,q.out,← commutes]
  have runs : ∀ i, Gap i (run s i) := by
    intro i
    induction i with
    | zero => exact one
    | succ i ih => exact step _ _ ih
  intro k hk
  apply q.factorial k
  rw [run_scaled s _ (zero_mul _) (fun _ _ => right_distrib _ _ _) rfl scaled k]
  exact dead _ _ hk (runs k)


structure Action (R I K : Type) [Ring R] [Ring K] where
  act : R → (I → K) → I → K
  unit : ∀ x, act 1 x = x
  diff : ∀ A B x i, act (A-B) x i = act A x i - act B x i
  comp : ∀ A B x, act (A*B) x = act A (act B x)
  point : ∀ A, (∀ x i, act A x i = 0) → A = 0

variable {I K : Type} [Ring K]



structure Supplier (a : Action R I K) (us : List R) (H : R) (ell : Nat) where
  label : I → Nat
  count : I → Nat
  labels : ∀ i, label i < ell
  counts : ∀ i, count i ≤ us.length
  diagonal : Gap label a.act 0 (pageSum us)
  strict : Gap label a.act 1 (H-pageSum us)
  page : Gap count a.act 1 H
  second : delta (pageSum us) (delta (pageSum us) H) = 0

variable {a : Action R I K} {us : List R} {H : R} {ell : Nat}

theorem product (ok : Pages us) (s : Supplier a us H ell) :
    let E := total (exp q H) us.length
    let r := 2*(ell-1)
    E * total (triangle q (-H) (pageSum us)) r = pageProduct us ∧
    total (triangle q (pageSum us) (-H)) r * E = pageProduct us := by
  obtain ⟨p,_,_,step,die⟩ := laws s.count a.act a.unit a.diff a.comp a.point
    (us.length+1) (fun i => Nat.lt_succ_of_le (s.counts i)) 1 H (by intro l x hx; rw [a.unit]; exact hx) s.page
  have h := pageLimit q H us.length _ p step die
  obtain ⟨one,sub,gD,gF,dead⟩ := laws s.label a.act a.unit a.diff a.comp a.point
    ell s.labels _ _ s.diagonal s.strict
  obtain ⟨u,v⟩ := shorten q _ H ell _ one sub gD gF dead s.second
  obtain ⟨d,e⟩ := pages q us ok
  rw [← e]
  exact corrected q h d u v

theorem both (ok : Pages us) (s : Supplier a us H ell) (x : R) :
    let n := us.length
    let r := 2*(ell-1)
    let u := applyTriangle q (-H) (pageSum us) x r
    let v := (loop q 0 H x n n).p
    (loop q 0 H u n n).p = pageProduct us * x ∧
    applyTriangle q (pageSum us) (-H) v r = pageProduct us * x := by
  dsimp only
  have pref (z : R) : (loop q 0 H z us.length us.length).p =
      total (exp q H) us.length * z :=
    (loopInvariant q 0 H z us.length us.length 0 (by omega)).2.1
  rw [pref,pref,executable,executable,← mul_assoc,← mul_assoc,(product q ok s).1,(product q ok s).2]
  exact ⟨rfl,rfl⟩

#print axioms pages
#print axioms product
#print axioms both
end PaperCompact
end
