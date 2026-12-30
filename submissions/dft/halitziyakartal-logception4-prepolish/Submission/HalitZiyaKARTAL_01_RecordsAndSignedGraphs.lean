



section






namespace Port

abbrev Bank (A : Type) := Nat → Nat → Nat → A
abbrev Store (A : Type) := Nat → Bank A
abbrev Shape := Nat → Nat

structure Edge (A : Type) where
  src : Nat
  rank : Nat
  coeff : A
  mask : Nat

structure Row (A : Type) where
  width : Nat
  size : Nat
  edges : Nat → List (Edge A)
  positive : 0 < size
  aligned : 2^(4*width) ∣ size

def Row.block {A : Type} (r : Row A) : Nat := 2^(4*r.width)
theorem Row.block_pos {A : Type} (r : Row A) : 0 < r.block :=
  Nat.pow_pos (by decide : 0 < 2)

def Row.Valid {A : Type} (r : Row A) (p : Nat) (s : Shape) (g D : Nat) :=
  (r.width = 0 ∨ (r.width < g ∧ ∃ j : Nat, r.width = 2^j)) ∧
  ∀ β, β < r.size → ∀ e ∈ r.edges β, e.src ≤ p ∧ e.rank < s e.src ∧ e.mask < D

structure Ops (A : Type) where
  zero : A
  add : A → A → A
  scale : A → A → A
  child : (w : Nat) → (Fin (2^(4*w)) → A) → Fin (2^(4*w)) → A

variable {A : Type}

def sumEdges (op : Ops A) (x : Store A) (h d : Nat) : List (Edge A) → A
  | [] => op.zero
  | e :: es => op.add (op.scale e.coeff (x e.src h (d ^^^ e.mask) e.rank))
      (sumEdges op x h d es)

def Row.eval (r : Row A) (op : Ops A) (x : Store A) : Bank A := fun h d β =>
  let y := fun i => sumEdges op x h d (r.edges i)
  if r.width = 0 then y β
  else op.child r.width (fun j => y (β / r.block * r.block + j.val))
    ⟨β % r.block, Nat.mod_lt _ r.block_pos⟩

def put {T : Type} (x : Nat → T) (i : Nat) (y : T) : Nat → T :=
  fun j => if j = i then y else x j

def run (op : Ops A) : List (Row A) → Nat → Store A → Store A
  | [], _, x => x
  | r :: rs, p, x => run op rs (p+1) (put x (p+1) (r.eval op x))

theorem old (op : Ops A) (rs : List (Row A)) (p : Nat) (x : Store A)
    (a : Nat) (ha : a ≤ p) : run op rs p x a = x a := by
  induction rs generalizing x p with
  | nil => rfl
  | cons r rs ih =>
    rw [run, ih _ _ (by omega)]
    simp [put, show a ≠ p+1 by omega]

theorem newest (op : Ops A) (r : Row A) (rs : List (Row A)) (p : Nat) (x : Store A) :
    run op (r :: rs) p x (p+1) = r.eval op x := by
  rw [run, old _ _ _ _ _ (by omega)]
  simp [put]

theorem run_append (op : Ops A) (rs ts : List (Row A)) (p : Nat) (x : Store A) :
    run op (rs ++ ts) p x = run op ts (p + rs.length) (run op rs p x) := by
  induction rs generalizing x p with
  | nil => simp [run]
  | cons r rs ih =>
    simp only [List.cons_append, run, List.length_cons]
    rw [ih, show p + 1 + rs.length = p + (rs.length + 1) by omega]

theorem prefix_read (op : Ops A) (rs ts : List (Row A)) (p : Nat) (x : Store A)
    (a : Nat) (ha : a ≤ p + rs.length) :
    run op (rs ++ ts) p x a = run op rs p x a := by
  rw [run_append, old _ _ _ _ _ ha]


def flat (D B h d β : Nat) := (h*D + d)*B + β

theorem below {a b c k : Nat} (ha : a < k) (hc : c < b) : a*b + c < k*b := by
  apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _)
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ ha

theorem flat_lt {D B H h d β : Nat} (hh : h < H) (hd : d < D) (hβ : β < B) :
    flat D B h d β < H * D * B :=
  below (below hh hd) hβ

theorem div_at (a : Nat) {b c : Nat} (hc : c < b) : (a*b+c)/b = a := by
  rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hc, Nat.zero_add]

theorem mod_at (a : Nat) {b c : Nat} (hc : c < b) : (a*b+c)%b = c := by
  rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

theorem decode {D B h d β : Nat} (hd : d < D) (hβ : β < B) :
    let t := flat D B h d β
    t % B = β ∧ (t/B) % D = d ∧ t/(B*D) = h := by
  dsimp [flat]
  rw [← Nat.div_div_eq_div_mul, div_at _ hβ, div_at _ hd, mod_at _ hd, mod_at _ hβ]
  exact ⟨rfl, rfl, rfl⟩

theorem div_shift {B v : Nat} (hv : 0 < v) (hb : v ∣ B) (u β : Nat) :
    (u*B+β)/v = u*(B/v)+β/v := by
  obtain ⟨k, rfl⟩ := hb
  rw [Nat.mul_div_cancel_left _ hv, Nat.mul_left_comm u v k,
      Nat.add_comm, Nat.add_mul_div_left _ _ hv, Nat.add_comm]

theorem mod_shift {B v : Nat} (hb : v ∣ B) (u β : Nat) :
    (u*B+β)%v = β%v := by
  obtain ⟨k, rfl⟩ := hb
  rw [Nat.mul_left_comm u v k, Nat.add_comm, Nat.add_mul_mod_self_left]

theorem block_shift {B v : Nat} (hv : 0 < v) (hb : v ∣ B) (u β j : Nat) :
    (u*B+β)/v*v+j = u*B+(β/v*v+j) := by
  rw [div_shift hv hb, Nat.add_mul, Nat.mul_assoc,
      Nat.div_mul_cancel hb, Nat.add_assoc]

theorem block_inside {B v β j : Nat} (hv : 0 < v) (hb : v ∣ B)
    (hβ : β < B) (hj : j < v) : β/v*v+j < B := by
  have h : β/v < B/v := (Nat.div_lt_iff_lt_mul hv).mpr (by
    rw [Nat.div_mul_cancel hb]
    exact hβ)
  have hh := below h hj
  rwa [Nat.div_mul_cancel hb] at hh

def tau (p a₀ a : Nat) := if a = 0 then a₀ else p + a

def Edge.copy (e : Edge A) (p a₀ u : Nat) (s : Shape) : Edge A :=
  ⟨tau p a₀ e.src, u * s e.src + e.rank, e.coeff, e.mask⟩

def Row.copy (r : Row A) (p a₀ L : Nat) (s : Shape) (hL : 0 < L) : Row A where
  width := r.width
  size := L * r.size
  edges := fun i => (r.edges (i % r.size)).map (fun e => e.copy p a₀ (i/r.size) s)
  positive := Nat.mul_pos hL r.positive
  aligned := Nat.dvd_mul_left_of_dvd r.aligned _

def Correspond (p a₀ n u : Nat) (s : Shape) (x y : Store A) :=
  ∀ a, a ≤ n → ∀ h d β, β < s a →
    y (tau p a₀ a) h d (u*s a+β) = x a h d β

def Fits (p a₀ n L : Nat) (s t : Shape) :=
  ∀ a, a ≤ n → t (tau p a₀ a) = L*s a

theorem copy_valid {r : Row A} {p n a₀ L g D : Nat} {s t : Shape}
    (hL : 0 < L) (ha : a₀ ≤ p) (hv : r.Valid n s g D) (hf : Fits p a₀ n L s t) :
    (r.copy p a₀ L s hL).Valid (p+n) t g D := by
  refine ⟨hv.1, ?_⟩
  intro i hi e he
  change i < L*r.size at hi
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp he
  obtain ⟨hzs, hzr, hzm⟩ := hv.2 _ (Nat.mod_lt i r.positive) z hz
  refine ⟨?_, ?_, hzm⟩
  · dsimp [Edge.copy, tau]
    split <;> omega
  · dsimp [Edge.copy]
    rw [hf _ hzs]
    exact below ((Nat.div_lt_iff_lt_mul r.positive).mpr hi) hzr

theorem copy_sum {p a₀ n u : Nat} {s : Shape} {x y : Store A}
    (hx : Correspond p a₀ n u s x y) (op : Ops A) (h d : Nat) (es : List (Edge A))
    (hv : ∀ e ∈ es, e.src ≤ n ∧ e.rank < s e.src) :
    sumEdges op y h d (es.map (fun e => e.copy p a₀ u s)) = sumEdges op x h d es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hs, hr⟩ := hv e (by simp)
    simp only [List.map_cons, sumEdges, Edge.copy]
    rw [hx _ hs _ _ _ hr]
    exact congrArg _ (ih (fun z hz => hv z (List.mem_cons_of_mem _ hz)))

theorem copy_eval {r : Row A} {p a₀ n u L g D : Nat} {s : Shape} {x y : Store A}
    (hx : Correspond p a₀ n u s x y) (hv : r.Valid n s g D)
    (op : Ops A) (hL : 0 < L) (h d β : Nat) (hb : β < r.size) :
    (r.copy p a₀ L s hL).eval op y h d (u*r.size+β) = r.eval op x h d β := by
  have hr : ∀ i, i < r.size →
      sumEdges op y h d ((r.copy p a₀ L s hL).edges (u*r.size+i)) =
      sumEdges op x h d (r.edges i) := by
    intro i hi
    dsimp [Row.copy]
    rw [div_at _ hi, mod_at _ hi]
    exact copy_sum hx op h d _ (fun e he =>
      ⟨(hv.2 i hi e he).1, (hv.2 i hi e he).2.1⟩)
  unfold Row.eval
  dsimp only
  have w : (r.copy p a₀ L s hL).width = r.width := rfl
  have b : (r.copy p a₀ L s hL).block = r.block := rfl
  simp only [w, b]
  split
  · exact hr β hb
  · congr 1
    · funext j
      rw [block_shift r.block_pos r.aligned]
      exact hr _ (block_inside r.block_pos r.aligned hb j.isLt)
    · exact Fin.ext (mod_shift r.aligned _ _)

def Good (g D : Nat) : List (Row A) → Nat → Shape → Prop
  | [], _, _ => True
  | r::rs, n, s => r.Valid n s g D ∧ Good g D rs (n+1) (put s (n+1) r.size)

def splice (p a₀ L : Nat) (hL : 0 < L) :
    List (Row A) → Nat → Shape → List (Row A)
  | [], _, _ => []
  | r::rs, n, s => r.copy p a₀ L s hL :: splice p a₀ L hL rs (n+1) (put s (n+1) r.size)

theorem tau_next (p a₀ n : Nat) : tau p a₀ (n+1) = p+n+1 := by
  simp [tau, Nat.add_assoc]

theorem tau_old {p a₀ a n : Nat} (ha : a ≤ n) (ha₀ : a₀ ≤ p) :
    tau p a₀ a ≠ p+n+1 := by
  unfold tau
  split <;> omega

def finalSize : List (Row A) → Nat → Shape → Shape
  | [], _, s => s
  | r::rs, n, s => finalSize rs (n+1) (put s (n+1) r.size)

theorem fits_next {p a₀ n L B : Nat} {s t : Shape} (ha₀ : a₀ ≤ p)
    (hf : Fits p a₀ n L s t) :
    Fits p a₀ (n+1) L (put s (n+1) B) (put t (p+(n+1)) (L*B)) := by
    intro a ha
    by_cases hh : a = n+1
    · subst a
      simp [put, tau_next, Nat.add_assoc]
    · have hle : a ≤ n := by omega
      simp only [put, ← Nat.add_assoc, ite_eq_right (tau_old hle ha₀), ite_eq_right hh]
      exact hf _ hle

theorem splice_good {g D p a₀ L n : Nat} {s t : Shape} (hL : 0 < L) (ha₀ : a₀ ≤ p)
    (rs : List (Row A)) (hs : Good g D rs n s) (hf : Fits p a₀ n L s t) :
    Good g D (splice p a₀ L hL rs n s) (p+n) t := by
  induction rs generalizing n s t with
  | nil => trivial
  | cons r rs ih =>
    rw [Good] at hs
    rw [splice, Good]
    refine ⟨copy_valid hL ha₀ hs.1 hf, ?_⟩
    rw [Nat.add_assoc p n 1]
    apply ih hs.2
    exact fits_next ha₀ hf

theorem splice_read {g D p a₀ L n u : Nat} {s : Shape} {x y : Store A}
    (hL : 0 < L) (ha₀ : a₀ ≤ p) (op : Ops A) (rs : List (Row A))
    (hs : Good g D rs n s) (hx : Correspond p a₀ n u s x y) :
    ∀ a, a ≤ n + rs.length → ∀ h d β, β < finalSize rs n s a →
    run op (splice p a₀ L hL rs n s) (p+n) y (tau p a₀ a) h d
      (u * finalSize rs n s a + β) = run op rs n x a h d β := by
  induction rs generalizing n s x y with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, finalSize, splice, run]
    exact hx
  | cons r rs ih =>
    rw [Good] at hs
    simp only [List.length_cons, finalSize, splice, run]
    rw [show n + (rs.length + 1) = n+1+rs.length by omega, Nat.add_assoc p n 1]
    apply ih hs.2
    intro a ha h d β hb
    by_cases hh : a = n+1
    · subst a
      simp only [put, tau_next, ← Nat.add_assoc] at hb ⊢
      exact copy_eval hx hs.1 op hL h d β hb
    · have hle : a ≤ n := by omega
      simp only [put, ← Nat.add_assoc, ite_eq_right (tau_old hle ha₀), ite_eq_right hh] at hb ⊢
      exact hx a hle h d β hb



def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem total_append (a b : Nat) (f : Nat → Nat) :
    total (a+b) f = total a f + total b (fun i => f (a+i)) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, total, ih, total, Nat.add_assoc]

theorem split_total (a b : Nat) (f : Nat → Nat) :
    total (a*b) f = total a (fun j => total b (fun i => f (j*b+i))) := by
  induction a with
  | zero => simp [total]
  | succ a ih => rw [Nat.succ_mul, total_append, ih, total]

theorem total_const (a b : Nat) : total a (fun _ => b) = a*b := by
  induction a with
  | zero => simp [total]
  | succ a ih => rw [total, ih, Nat.succ_mul]

def Row.count (r : Row A) := total r.size (fun i => (r.edges i).length)

theorem edge_visits (r : Row A) (J : Nat) :
    total (J*r.size/r.block) (fun b => total r.block (fun i =>
      (r.edges ((b*r.block+i)%r.size)).length)) = J*r.count := by
  have hd : r.block ∣ J*r.size := Nat.dvd_mul_left_of_dvd r.aligned _
  rw [← split_total _ _ (fun t => (r.edges (t%r.size)).length),
      Nat.div_mul_cancel hd, split_total, ← total_const]
  apply total_congr
  intro j _
  apply total_congr
  intro i hi
  rw [mod_at j hi]

theorem copy_count (r : Row A) (p a₀ L : Nat) (s : Shape) (hL : 0 < L) :
    (r.copy p a₀ L s hL).count = L*r.count := by
  unfold Row.count
  simp only [Row.copy, List.length_map]
  rw [split_total, ← total_const]
  apply total_congr
  intro j _
  apply total_congr
  intro i hi
  rw [mod_at j hi]

def scans (J : Nat) (r : Row A) := J * (r.size + r.count)
def price (J : Nat) (rate : Nat → Nat) (r : Row A) :=
  if r.width = 0 then 0 else (J*r.size / r.block) * (r.block * rate r.width)

theorem exact_price (J : Nat) (rate : Nat → Nat) (r : Row A) :
    price J rate r = if r.width = 0 then 0 else J*r.size * rate r.width := by
  have hd : r.block ∣ J*r.size := Nat.dvd_mul_left_of_dvd r.aligned _
  unfold price
  rw [← Nat.mul_assoc, Nat.div_mul_cancel hd]

def bill (f : Row A → Nat) : List (Row A) → Nat
  | [] => 0
  | r :: rs => f r + bill f rs

theorem copy_bill (p a₀ L : Nat) (hL : 0 < L) (J : Nat) (rate : Nat → Nat)
    (rs : List (Row A)) (n : Nat) (s : Shape) :
    bill (scans J) (splice p a₀ L hL rs n s) = L * bill (scans J) rs ∧
    bill (price J rate) (splice p a₀ L hL rs n s) = L * bill (price J rate) rs := by
  induction rs generalizing n s with
  | nil => simp [splice, bill]
  | cons r rs ih =>
    obtain ⟨h1, h2⟩ := ih (n+1) (put s (n+1) r.size)
    simp only [splice, bill, h1, h2, Nat.mul_add, scans, copy_count, exact_price]
    simp only [Row.copy, Nat.mul_left_comm J L]
    split <;> simp [Nat.mul_assoc]

#print axioms prefix_read
#print axioms decode
#print axioms block_inside
#print axioms splice_good
#print axioms splice_read
#print axioms edge_visits
#print axioms exact_price
#print axioms copy_bill


abbrev Packed (A : Type) := Nat → Nat → A

def pack (D B v : Nat) (x : Bank A) : Packed A := fun b j =>
  let t := b*v+j
  x (t/(B*D)) ((t/B)%D) (t%B)

def read (D B v : Nat) (y : Packed A) : Bank A := fun h d β =>
  let t := flat D B h d β
  y (t/v) (t%v)

theorem read_pack {D B h d β : Nat} (hd : d < D) (hβ : β < B) (v : Nat) (x : Bank A) :
    read D B v (pack D B v x) h d β = x h d β := by
  obtain ⟨he₁, he₂, he₃⟩ := decode (h := h) hd hβ
  unfold read pack
  dsimp only
  rw [Nat.div_add_mod', he₁, he₂, he₃]

theorem read_in_range {D B H h d β v : Nat} (hh : h < H) (hd : d < D) (hβ : β < B)
    (hv : 0 < v) (hb : v ∣ B) :
    let t := flat D B h d β
    t/v < H*D*B/v ∧ t%v < v := by
  refine ⟨(Nat.div_lt_iff_lt_mul hv).mpr ?_, Nat.mod_lt _ hv⟩
  rw [Nat.div_mul_cancel (Nat.dvd_mul_left_of_dvd hb _)]
  exact flat_lt hh hd hβ

def handle (r : Row A) (op : Ops A) (D : Nat) (x : Store A) : Packed A :=
  let z := pack D r.size r.block (fun h d i => sumEdges op x h d (r.edges i))
  fun b u => if r.width = 0 then z b u
     else if hu : u < r.block then op.child r.width (fun j => z b j.val) ⟨u,hu⟩
     else op.zero

theorem read_handle (r : Row A) (op : Ops A) {D d β : Nat} (h : Nat)
    (hd : d < D) (hβ : β < r.size) (x : Store A) :
    read D r.size r.block (handle r op D x) h d β = r.eval op x h d β := by
  unfold read handle Row.eval
  dsimp only
  split
  · exact read_pack hd hβ r.block (fun h d i => sumEdges op x h d (r.edges i))
  · rw [dite_eq_left (Nat.mod_lt _ r.block_pos)]
    congr 1
    · funext j
      unfold pack
      dsimp only [flat]
      rw [block_shift r.block_pos r.aligned]
      have hi := block_inside r.block_pos r.aligned hβ j.isLt
      obtain ⟨he₁, he₂, he₃⟩ := decode (h := h) hd hi
      unfold flat at he₁ he₂ he₃
      rw [he₁, he₂, he₃]
    · exact Fin.ext (mod_shift r.aligned _ _)

#print axioms read_in_range
#print axioms read_pack
#print axioms read_handle

abbrev Tapes (A : Type) := Nat → Packed A

def access (D : Nat) (s v : Shape) (y : Tapes A) : Store A :=
  fun a => read D (s a) (v a) (y a)

def Match (D n : Nat) (s v : Shape) (x : Store A) (y : Tapes A) :=
  ∀ a, a ≤ n → ∀ h d β, d < D → β < s a → access D s v y a h d β = x a h d β

theorem eval_congr {g k n : Nat} {r : Row A} (op : Ops A)
    {s v : Shape} {x : Store A} {y : Tapes A} (hv : r.Valid n s g (2^k))
    (hx : Match (2^k) n s v x y) {d β : Nat} (h : Nat) (hd : d < 2^k) (hβ : β < r.size) :
    r.eval op (access (2^k) s v y) h d β = r.eval op x h d β := by
  have hs : ∀ i, i < r.size →
      sumEdges op (access (2^k) s v y) h d (r.edges i) = sumEdges op x h d (r.edges i) := by
    intro i hi
    have he := hv.2 i hi
    generalize r.edges i = es at *
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨ha, hb, hc⟩ := he e (by simp)
      rw [sumEdges, sumEdges, hx _ ha _ _ _ (Nat.xor_lt_two_pow hd hc) hb]
      exact congrArg _ (ih (fun z hz => he z (List.mem_cons_of_mem _ hz)))
  unfold Row.eval
  dsimp only
  split
  · exact hs _ hβ
  · congr 1
    funext j
    exact hs _ (block_inside r.block_pos r.aligned hβ j.isLt)

def physical (op : Ops A) (D : Nat) :
    List (Row A) → Nat → Shape → Shape → Tapes A → Tapes A
  | [], _, _, _, y => y
  | r::rs, n, s, v, y => physical op D rs (n+1)
      (put s (n+1) r.size) (put v (n+1) r.block)
      (put y (n+1) (handle r op D (access D s v y)))

def finalBlock : List (Row A) → Nat → Shape → Shape
  | [], _, v => v
  | r::rs, n, v => finalBlock rs (n+1) (put v (n+1) r.block)

theorem packed_prefix {g k n : Nat} (op : Ops A) (rs : List (Row A))
    {s v : Shape} {x : Store A} {y : Tapes A} (hv : Good g (2^k) rs n s)
    (hx : Match (2^k) n s v x y) :
    Match (2^k) (n+rs.length) (finalSize rs n s) (finalBlock rs n v)
      (run op rs n x) (physical op (2^k) rs n s v y) := by
  induction rs generalizing n s v x y with
  | nil => exact hx
  | cons r rs ih =>
    rw [Good] at hv
    rw [List.length_cons, show n + (rs.length + 1) = n+1+rs.length by omega,
        finalSize, finalBlock, run, physical]
    apply ih hv.2
    intro a ha h d β hd hβ
    by_cases hh : a = n+1
    · subst a
      simp [put, access] at hβ ⊢
      rw [read_handle r op h hd hβ, eval_congr op hv.1 hx h hd hβ]
    · simp [put, access, hh] at hβ ⊢
      exact hx _ (by omega) _ _ _ hd hβ

theorem initial {D : Nat} (s v : Shape) (x : Store A) :
    Match D 0 s v x (fun a => pack D (s a) (v a) (x a)) := by
  intro a _ h d β hd hβ
  exact read_pack hd hβ _ _

#print axioms initial
#print axioms packed_prefix


def copies (p a₀ L : Nat) (rs : List (Row A)) (s : Shape) : List (Row A) :=
  if h : 0 < L then splice p a₀ L h rs 0 s else []

def result (p a₀ L a : Nat) := if L = 0 then 0 else tau p a₀ a

theorem no_copies (p a₀ a : Nat) (rs : List (Row A)) (s : Shape) :
    copies p a₀ 0 rs s = [] ∧ result p a₀ 0 a = 0 := by
  simp [copies, result]

theorem copies_of_input (p a₀ L : Nat) (hL : 0 < L) (s : Shape) :
    copies p a₀ L ([] : List (Row A)) s = [] ∧ result p a₀ L 0 = a₀ := by
  simp [copies, hL, splice, result, Nat.ne_of_gt hL, tau]

theorem splice_shape {p a₀ L n : Nat} {s t : Shape} (hL : 0 < L) (ha₀ : a₀ ≤ p)
    (rs : List (Row A)) (hf : Fits p a₀ n L s t) :
    Fits p a₀ (n + rs.length) L (finalSize rs n s)
      (finalSize (splice p a₀ L hL rs n s) (p+n) t) := by
  induction rs generalizing n s t with
  | nil => exact hf
  | cons r rs ih =>
    simp only [List.length_cons, finalSize, splice]
    rw [show n + (rs.length + 1) = n+1+rs.length by omega, Nat.add_assoc p n 1]
    apply ih
    exact fits_next ha₀ hf

theorem copied_output {g D p a₀ L : Nat} {s t : Shape} {x y : Store A}
    (ha₀ : a₀ ≤ p) (op : Ops A) (rs : List (Row A)) (hs : Good g D rs 0 s)
    (hin : t a₀ = L*s 0) (u : Nat) (hu : u < L)
    (hx : ∀ h d β, β < s 0 → y a₀ h d (u*s 0+β) = x 0 h d β)
    (a : Nat) (ha : a ≤ rs.length) :
    let a' := result p a₀ L a
    let ls := copies p a₀ L rs s
    let B := finalSize rs 0 s a
    Good g D ls p t ∧ finalSize ls p t a' = L * B ∧
    ∀ h d β, β < B → u * B + β < finalSize ls p t a' ∧
      run op ls p y a' h d (u * B + β) = run op rs 0 x a h d β := by
  have hL : 0 < L := by omega
  have hf : Fits p a₀ 0 L s t := by
    intro j hj
    have : j = 0 := by omega
    subst j
    exact hin
  have hr : Correspond p a₀ 0 u s x y := by
    intro j hj
    have : j = 0 := by omega
    subst j
    exact hx
  have hsize := splice_shape hL ha₀ rs hf a (by omega)
  simp only [result, copies, dite_eq_left hL, ite_eq_right (Nat.ne_of_gt hL)]
  refine ⟨splice_good hL ha₀ rs hs hf, hsize, ?_⟩
  intro h d β hb
  refine ⟨?_, splice_read hL ha₀ op rs hs hr a (by omega) h d β hb⟩
  rw [Nat.add_zero] at hsize
  rw [hsize]
  exact below hu hb



example (u β j : Nat) (hu : u < 6) (hb : β < 48) (hj : j < 16) :
    (u*48+β)/16*16+j = u*48+(β/16*16+j) ∧
    (u*48+β)/16*16+j < 6*48 := by
  rw [block_shift (by decide : 0 < 16) (by decide : 16 ∣ 48)]
  exact ⟨rfl, below hu (block_inside (by decide) (by decide) hb hj)⟩

#print axioms no_copies
#print axioms copied_output

end Port

namespace Port.Chart
variable {A : Type}

structure Map where
  rank : Nat → Nat
  mask : Nat → Nat

def Map.view (u : Map) (x : Bank A) : Bank A :=
  fun h d j => x h (d ^^^ u.mask j) (u.rank j)

def Fits (u : Map) (n k : Nat) :=
  ∀ i, i < n → u.rank i < n ∧ u.mask i < 2^k

variable (u : Map)
def pull (x : Store A) : Store A :=
  fun j => if j = 0 then u.view (x j) else x j

def edge (e : Edge A) : Edge A :=
  if e.src = 0 then ⟨e.src,u.rank e.rank,e.coeff,e.mask ^^^ u.mask e.rank⟩ else e

def input (r : Row A) : Row A :=
  {r with edges := fun i => (r.edges i).map (edge u)}

theorem reads (op : Ops A) (x : Store A) (h d : Nat) (es : List (Edge A)) :
    sumEdges op x h d (es.map (edge u)) = sumEdges op (pull u x) h d es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,sumEdges,sumEdges,ih]
    by_cases z : e.src=0 <;> simp [edge,pull,z,Map.view,Nat.xor_assoc]

theorem eval (op : Ops A) (x : Store A) (r : Row A) :
    (input u r).eval op x = r.eval op (pull u x) := by
  funext h d j
  simp only [Row.eval,input,reads]
  rfl

theorem rebase (op : Ops A) (rs : List (Row A)) (x : Store A) (p : Nat) :
    pull u (run op (rs.map (input u)) p x) = run op rs p (pull u x) := by
  induction rs generalizing p x with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,run,run,ih,eval]
    congr 1
    funext i
    unfold pull put
    by_cases e : i=p+1
    · subst i;simp
    · simp [e]


theorem legal {g k p : Nat} {s : Shape} (ok : Fits u (s 0) k) {rs : List (Row A)}
    (good : Good g (2^k) rs p s) : Good g (2^k) (rs.map (input u)) p s := by
  induction rs generalizing p s with
  | nil => trivial
  | cons r rs ih =>
    rw [Good] at good
    refine ⟨⟨good.1.1,?_⟩,ih (by simp [put,ok]) good.2⟩
    intro j hj e he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    obtain ⟨a,t,m⟩ := good.1.2 _ hj b hb
    unfold edge
    split
    · rename_i z
      rw [z] at t ⊢
      exact ⟨Nat.zero_le _,(ok _ t).1,Nat.xor_lt_two_pow m (ok _ t).2⟩
    · exact ⟨a,t,m⟩

theorem paid (rs : List (Row A)) (J : Nat) (rate : Nat → Nat) :
    bill (scans J) (rs.map (input u)) = bill (scans J) rs ∧
    bill (price J rate) (rs.map (input u)) = bill (price J rate) rs := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    rw [List.map_cons,bill,bill,bill,bill,ih.1,ih.2]
    simp only [scans,Row.count,input,List.length_map,true_and]
    rfl
#print axioms rebase
#print axioms legal
#print axioms paid
end Port.Chart

namespace Port.Chart
variable {A : Type} (u : Map) (r : Row A)

def shift (d : Nat) (e : Edge A) : Edge A :=
  {e with mask := d ^^^ e.mask}

def output : Row A :=
  {r with edges := fun i => (r.edges (u.rank i)).map (shift (u.mask i))}

theorem shiftRead (op : Ops A) (x : Store A) (h d m : Nat) (es : List (Edge A)) :
    sumEdges op x h d (es.map (shift m)) = sumEdges op x h (d ^^^ m) es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,sumEdges,ih,shift,Nat.xor_assoc]

theorem exit (z : r.width=0) (op : Ops A) (x : Store A) :
    (output u r).eval op x = u.view (r.eval op x) := by
  funext h d i
  simp only [Row.eval,output,z,ite_true,Map.view,shiftRead]

theorem valid {p g k : Nat} {s : Shape} (h : Fits u r.size k) (e : r.Valid p s g (2^k)) :
    (output u r).Valid p s g (2^k) := by
  refine ⟨e.1,?_⟩
  intro i hi a ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨l,b,m⟩ := e.2 _ (h i hi).1 v hv
  exact ⟨l,b,Nat.xor_lt_two_pow (h i hi).2 m⟩

theorem exactCount
    (flat : ∀ i, i < r.size → (r.edges (u.rank i)).length = (r.edges i).length) :
    (output u r).count = r.count := by
  apply total_congr
  intro i hi
  simp only [output,List.length_map,flat i hi]

#print axioms exit
#print axioms valid
#print axioms exactCount
end Port.Chart

namespace Port.Chart
variable {A : Type} (u : Map) (r : Row A)

theorem sumPlus (f g : Nat → Nat) (n : Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih];omega

theorem swap (f : Nat → Nat → Nat) (n m : Nat) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp [total,total_const]
  | succ n ih => simp only [total,ih,sumPlus]

theorem delta (x k n : Nat) :
    total n (fun j => if j=k then x else 0) = if k<n then x else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih];split <;> split <;> split <;> omega

structure Inverse (u : Map) (n : Nat) where
  back : Nat → Nat
  forward : ∀ i, i<n → u.rank i<n
  reverse : ∀ j, j<n → back j<n
  pair : ∀ i j, i<n → j<n → (j=u.rank i ↔ i=back j)

theorem reindex {n : Nat} (h : Inverse u n) (f : Nat → Nat) :
    total n (fun i => f (u.rank i)) = total n f := by
  let a := fun (i j : Nat) => if j=u.rank i then f j else 0
  calc
    _ = total n (fun i => total n (a i)) := by
      apply total_congr
      intro i hi
      rw [show a i = (fun j => if j=u.rank i then f (u.rank i) else 0) by
        funext j;unfold a;split <;> simp_all only]
      rw [delta,ite_eq_left (h.forward i hi)]
    _ = _ := by
      rw [swap]
      apply total_congr
      intro j hj
      rw [total_congr (g:=fun i => if i=h.back j then f j else 0) (by
        intro i hi; simp only [a,h.pair i j hi hj]),delta,ite_eq_left (h.reverse j hj)]

theorem count (h : Inverse u r.size) : (output u r).count = r.count := by
  simp only [Row.count,output,List.length_map]
  exact reindex u h fun j => (r.edges j).length
#print axioms count
end Port.Chart

namespace Port.Chart
variable {A : Type} (u v : Map) (rs : List (Row A)) (r : Row A)

def wrap (u v : Map) (rs : List (Row A)) (r : Row A) := rs.map (input u) ++ [input u (output v r)]

theorem size (p : Nat) (s : Shape) :
    finalSize (wrap u v rs r) p s = finalSize (rs ++ [r]) p s := by
  induction rs generalizing p s with
  | nil => rfl
  | cons a rs ih => exact ih _ _

theorem correct (op : Ops A) (x : Store A) (p : Nat) (z : r.width=0) :
    run op (wrap u v rs r) p x (p+rs.length+1) =
    v.view (run op (rs++[r]) p (pull u x) (p+rs.length+1)) := by
  rw [wrap,run_append,run_append,List.length_map,newest,newest,eval,exit v r z,rebase]

theorem good {p g k : Nat} {s : Shape} (i : Fits u (s 0) k) (o : Fits v r.size k)
    (h : Good g (2^k) (rs++[r]) p s) : Good g (2^k) (wrap u v rs r) p s := by
  have w : wrap u v rs r = (rs++[output v r]).map (input u) := by simp [wrap]
  rw [w]
  apply legal _ i
  clear i w
  induction rs generalizing p s with
  | nil => exact ⟨valid v r o h.1,trivial⟩
  | cons a rs ih => exact ⟨h.1, ih h.2⟩

theorem add_bill (f : Row A → Nat) (a b : List (Row A)) :
    bill f (a++b) = bill f a + bill f b := by
  induction a with
  | nil => simp [bill]
  | cons t a ih => rw [List.cons_append,bill,bill,ih,Nat.add_assoc]

theorem cost (h : Inverse v r.size) (J : Nat) (rate : Nat → Nat) :
    bill (scans J) (wrap u v rs r) = bill (scans J) (rs++[r]) ∧
    bill (price J rate) (wrap u v rs r) = bill (price J rate) (rs++[r]) := by
  have w : wrap u v rs r = (rs++[output v r]).map (input u) := by simp [wrap]
  rw [w,(paid u _ J rate).1,(paid u _ J rate).2]
  simp only [add_bill,bill,scans,count v r h,Nat.add_zero]
  exact ⟨rfl,rfl⟩

#print axioms correct
#print axioms good
#print axioms cost
end Port.Chart



namespace Window
open Lean.Grind
variable {K : Type} [Ring K]

def sign : Nat → Nat → Nat → K
  | 0, _, _ => 1
  | n+1, u, v =>
    let s : K := sign n (u/2) (v/2)
    if u%2 = 1 ∧ v%2 = 1 then -s else s

def sum (f : Nat → K) : Nat → K
  | 0 => 0
  | n+1 => sum f n + f n

theorem sum_congr {n : Nat} {f g : Nat → K} (h : ∀ i, i < n → f i = g i) :
    sum f n = sum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum, ih (fun j l => h j (by omega)), h n (by omega)]


def kernel (half : K) (w : Nat) (x : Nat → K) (t : Nat) : K :=
  half^w * sum (fun u => sum (fun v =>
    sign w u v * x (t ^^^ (v*2^w+u))) (2^w)) (2^w)

theorem window {w k t : Nat} (half : K) {x y : Nat → K}
    (fit : 2*w ≤ k) (ht : t < 2^k) (agree : ∀ j, j < 2^k → x j = y j) :
    kernel half w x t = kernel half w y t := by
  unfold kernel
  refine congrArg _ (sum_congr fun u hu => sum_congr fun v hv => ?_)
  have bound : v*2^w+u < 2^(2*w) := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Port.below hv hu
  have loc := Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide : 0 < 2) fit)
  rw [agree _ (Nat.xor_lt_two_pow ht loc)]

def child (half : K) (w : Nat) (x : Fin (2^(4*w)) → K) (t : Fin (2^(4*w))) : K :=
  kernel half w (fun i => if h : i < 2^(4*w) then x ⟨i,h⟩ else 0) t.val

def arithmetic (half : K) : Port.Ops K := ⟨0, (· + ·), (· * ·), child half⟩

theorem restrict (half : K) (w : Nat) (x : Nat → K) (t : Fin (2^(4*w))) :
    child half w (fun j => x j.val) t = kernel half w x t.val := by
  apply window half (by omega : 2*w ≤ 4*w) t.isLt
  intro j hj
  simp [hj]

theorem row_kernel (half : K) (r : Port.Row K) (positive : r.width ≠ 0)
    (s : Port.Store K) (h d β : Nat) :
    r.eval (arithmetic half) s h d β =
    kernel half r.width
      (fun j => Port.sumEdges (arithmetic half) s h d (r.edges (β/r.block*r.block+j)))
      (β % r.block) := by
  unfold Port.Row.eval
  simp only [ite_eq_right positive]
  exact restrict half r.width
    (fun j => Port.sumEdges (arithmetic half) s h d (r.edges (β/r.block*r.block+j)))
    ⟨β % r.block, Nat.mod_lt _ r.block_pos⟩

#print axioms window
#print axioms row_kernel
end Window

namespace Port
open Lean.Grind
structure Box (K : Type) (k m : Nat) (g : Nat := 0) where
  rows : List (Row K)
  good : Good g (2^k) rows 0 (fun _ => m)
  square : finalSize rows 0 (fun _ => m) rows.length = m

namespace Box
variable {K : Type} {k m g : Nat} (b : Box K k m g)

def eval [Ring K] (c : K) (x : Bank K) :=
  run (Window.arithmetic c) b.rows 0 (fun _ => x) b.rows.length

def fee := bill (scans 1) b.rows

def skip : Box K k m g := ⟨[],trivial,rfl⟩

theorem scans_eq (H : Nat) : bill (scans H) b.rows = H*b.fee := by
  unfold fee
  induction b.rows with
  | nil => simp [bill]
  | cons r rs ih => rw [bill,bill,ih,Nat.mul_add];simp [scans]

theorem free (b : Box K k m) (H : Nat) (rate : Nat → Nat) : bill (price H rate) b.rows = 0 := by
  suffices ∀ {rs : List (Row K)} {n : Nat} {s : Shape},
      Good 0 (2^k) rs n s → bill (price H rate) rs = 0 from this b.good
  intro rs n s ok
  induction rs generalizing n s with
  | nil => rfl
  | cons r rs ih =>
    have hw : r.width = 0 := ok.1.1.elim id (fun h => by have := h.1;omega)
    simp only [bill,price,hw,ite_true,ih ok.2,Nat.add_zero]

end Box
end Port
#print axioms Port.Box.free

namespace Port.Box
open Lean.Grind
variable {K : Type} [Ring K] {k m g : Nat} (b : Box K k m g) (c : K)



theorem root {x : Store K} {z : Bank K} (eq : x 0 = z)
    (h d i : Nat) (hd : d < 2^k) (hi : i < m) :
    run (Window.arithmetic c) b.rows 0 x b.rows.length h d i =
      b.eval c z h d i := by
  subst z
  let y := fun _ : Nat => pack (2^k) m 1 (x 0)
  have same : Match (2^k) 0 (fun _ => m) (fun _ => 1) x y := by
    intro j hj a v β hv hb
    have z : j=0 := by omega
    subst j
    exact read_pack hv hb _ _
  have a := packed_prefix (Window.arithmetic c) _ b.good same
  have t := packed_prefix (Window.arithmetic c) _ b.good
    (initial (D:=2^k) (fun _ => m) (fun _ => 1) (fun _ => x 0))
  rw [Nat.zero_add] at a t
  have l := a _ (Nat.le_refl _) h d i hd (by rw [b.square];exact hi)
  have r := t _ (Nat.le_refl _) h d i hd (by rw [b.square];exact hi)
  exact l.symm.trans r

#print axioms root
end Port.Box

namespace Port.Box
open Lean.Grind Lean.Grind.Semiring
variable {K : Type} [Ring K] {k m : Nat} (b : Box K k m) (c : K) (w : Nat → K)

def times (x : Bank K) : Bank K := fun h d i => w i * x h d i
def enter (x : Store K) : Store K :=
  fun j => if j=0 then times w (x j) else x j
def scaledEdge (a : Edge K) : Edge K :=
  {a with coeff := if a.src=0 then a.coeff*w a.rank else a.coeff}
def scaled (r : Row K) : Row K :=
  {r with edges := fun i => (r.edges i).map (scaledEdge w)}

theorem sums (x : Store K) (es : List (Edge K)) (h d : Nat) :
    sumEdges (Window.arithmetic c) x h d (es.map (scaledEdge w)) =
    sumEdges (Window.arithmetic c) (enter w x) h d es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,sumEdges,sumEdges,ih]
    by_cases z : e.src=0 <;> simp [scaledEdge,enter,times,z,Window.arithmetic,mul_assoc]

theorem transfer (p : Nat) (x : Store K) (rs : List (Row K)) :
    enter w (run (Window.arithmetic c) (rs.map (scaled w)) p x) =
    run (Window.arithmetic c) rs p (enter w x) := by
  induction rs generalizing p x with
  | nil => rfl
  | cons r rs ih =>
    have hv : (scaled w r).eval (Window.arithmetic c) x =
        r.eval (Window.arithmetic c) (enter w x) := by
      funext h d i
      simp only [Row.eval,scaled,sums]
      rfl
    rw [List.map_cons,run,run,ih,hv]
    congr 1
    funext i
    unfold enter put
    by_cases z : i=p+1
    · subst i;simp
    · simp [z]

theorem scaleGood {rs : List (Row K)} {p : Nat} {s : Shape}
    (h : Good 0 (2^k) rs p s) : Good 0 (2^k) (rs.map (scaled w)) p s := by
  induction rs generalizing p s with
  | nil => trivial
  | cons r rs ih =>
    refine ⟨⟨h.1.1,?_⟩,ih h.2⟩
    intro i hi e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact h.1.2 i hi a ha

theorem scaleSize (rs : List (Row K)) (p : Nat) (s : Shape) :
    finalSize (rs.map (scaled w)) p s = finalSize rs p s := by
  induction rs generalizing p s with
  | nil => rfl
  | cons r rs ih => exact ih _ _

def weigh : Box K k m where
  rows := b.rows.map (scaled w)
  good := scaleGood w b.good
  square := by rw [scaleSize,List.length_map,b.square]

theorem weigh_fee : (b.weigh w).fee = b.fee := by
  simp only [fee,weigh]
  induction b.rows with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons,bill,bill,ih];simp only [scans,Row.count,scaled,List.length_map]

theorem weigh_eval (hne : b.rows.length ≠ 0) (x : Bank K) (h d i : Nat) (hd : d<2^k) (hi : i<m) :
    (b.weigh w).eval c x h d i = b.eval c (times w x) h d i := by
  have a := congrFun (transfer c w 0 (fun _ => x) b.rows) b.rows.length
  have t := b.root c (x:=enter w (fun _ => x)) (z:=times w x) rfl h d i hd hi
  rw [← a] at t
  simp only [enter,ite_eq_right hne] at t
  simpa only [eval,weigh,List.length_map] using t

#print axioms weigh_fee
#print axioms weigh_eval
end Port.Box

namespace Port.Box
open Lean.Grind
variable {K : Type} {k m : Nat}

structure Body (K : Type) (k m : Nat) where
  init : List (Row K)
  last : Row K
  good : Good 0 (2^k) (init++[last]) 0 (fun _ => m)
  size : last.size = m

theorem endSize (rs : List (Row K)) (r : Row K) (p : Nat) (s : Shape) :
    finalSize (rs++[r]) p s (p+rs.length+1) = r.size := by
  induction rs generalizing p s with
  | nil => simp [finalSize,put]
  | cons a rs ih =>
    rw [List.cons_append,List.length_cons,show p+(rs.length+1)=p+1+rs.length by omega]
    exact ih _ _

namespace Body
variable (t : Body K k m)

def box : Box K k m where
  rows := t.init++[t.last]
  good := t.good
  square := by
    have z := endSize t.init t.last 0 (fun _ => m)
    simpa only [Nat.zero_add,List.length_append,List.length_singleton] using z.trans t.size

theorem ordinary : t.last.width=0 := by
  suffices ∀ (rs : List (Row K)) (a : Row K) (p : Nat) (s : Shape),
      Good 0 (2^k) (rs++[a]) p s → a.width=0 from this _ _ _ _ t.good
  intro rs a p s u
  induction rs generalizing p s with
  | nil => exact u.1.1.elim id (fun w => by have := w.1; omega)
  | cons r rs ih => exact ih _ _ u.2

def rechart (u v : Chart.Map) (a : Chart.Fits u m k) (b : Chart.Fits v m k) : Box K k m where
  rows := Chart.wrap u v t.init t.last
  good := Chart.good _ _ _ _ a (by rw [t.size];exact b) t.good
  square := by
    rw [Chart.size]
    have z := t.box.square
    simpa only [box,Chart.wrap,List.length_append,List.length_map,List.length_singleton] using z

variable {u v : Chart.Map} (a : Chart.Fits u m k) (b : Chart.Fits v m k)

theorem fee_eq (perm : Chart.Inverse v m) :
    (t.rechart u v a b).fee = t.box.fee :=
  (Chart.cost u v t.init t.last (t.size.symm ▸ perm) 1 id).1

theorem read [Ring K] (c : K) (x : Bank K) (h d i : Nat) (hd : d<2^k) (hi : i<m) :
    (t.rechart u v a b).eval c x h d i =
    v.view (t.box.eval c (u.view x)) h d i := by
  have e := Chart.correct u v t.init t.last (Window.arithmetic c) (fun _ => x) 0 t.ordinary
  rw [Nat.zero_add] at e
  have z : Chart.pull u (fun _ => x) 0 = u.view x := rfl
  have y := t.box.root c z h (d ^^^ v.mask i) (v.rank i)
    (Nat.xor_lt_two_pow hd (b i hi).2) (b i hi).1
  simp only [box,List.length_append,List.length_singleton] at y
  have c₁ : (t.rechart u v a b).rows.length = t.init.length + 1 := by
    simp [rechart,Chart.wrap]
  rw [eval,c₁]
  change run _ (Chart.wrap _ _ _ _) _ _ _ _ _ _ = _
  rw [e]
  exact y

theorem pos : t.box.rows.length ≠ 0 := by simp [box]
#print axioms read
#print axioms fee_eq
end Body
end Port.Box
end


section

namespace Graph
open Lean.Grind Lean.Grind.Semiring

structure Op (K X : Type) [Ring K] where
  app : (X → K) → X → K
  linear : ∀ x y t, app (fun i => x i + y i) t = app x t + app y t

namespace Op
variable {K X : Type} [Ring K]

theorem point {a b : Op K X} (h : ∀ x t, a.app x t = b.app x t) : a = b := by
  cases a; cases b
  congr
  exact funext fun x => funext (h x)

theorem app_zero (a : Op K X) (t : X) : a.app (fun _ => 0) t = 0 := by
  have h := a.linear (fun _ => 0) (fun _ => 0) t
  simp only [add_zero] at h
  grind

def scalar (c : K) : Op K X := ⟨fun x t => c * x t,fun _ _ _ => left_distrib ..⟩

def plus (a b : Op K X) : Op K X where
  app x t := a.app x t + b.app x t
  linear x y t := by rw [a.linear,b.linear]; grind

def comp (a b : Op K X) : Op K X where
  app x t := a.app (b.app x) t
  linear x y t := by rw [funext (b.linear x y),a.linear]

def power (a : Op K X) : Nat → Op K X
  | 0 => scalar 1
  | k+1 => comp (power a k) a

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
instance : Ring (Op K X) where
  add := plus
  mul := comp
  natCast := ⟨fun n => scalar (Nat.cast n : K)⟩
  ofNat n := ⟨scalar (OfNat.ofNat n : K)⟩
  nsmul := ⟨fun n a => comp (scalar (Nat.cast n : K)) a⟩
  npow := ⟨power⟩
  add_zero a := point fun x t => by change a.app x t + 0*x t = _; rw [zero_mul,add_zero]
  add_comm a b := point fun x t => add_comm (a.app x t) (b.app x t)
  add_assoc a b c := point fun x t => add_assoc (a.app x t) (b.app x t) (c.app x t)
  mul_assoc _ _ _ := rfl
  mul_one a := point fun x t => by change a.app (fun i => 1*x i) t = _; simp only [one_mul]
  one_mul a := point fun x t => one_mul (a.app x t)
  left_distrib a b c := point fun x t => a.linear (b.app x) (c.app x) t
  right_distrib _ _ _ := rfl
  zero_mul a := point fun x t => by change 0*a.app x t = 0*x t; rw [zero_mul,zero_mul]
  mul_zero a := point fun x t => by change a.app (fun i => 0*x i) t = 0*x t; simp only [zero_mul,app_zero]
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := point fun x t => by
    change (OfNat.ofNat (n+1) : K)*x t = (OfNat.ofNat n : K)*x t + 1*x t
    rw [ofNat_succ,right_distrib]
  ofNat_eq_natCast n := by change scalar (OfNat.ofNat n : K) = scalar (Nat.cast n : K); rw [ofNat_eq_natCast]
  neg a := ⟨fun x t => -a.app x t, fun _ _ _ => by rw [a.linear]; grind⟩
  sub a b := ⟨fun x t => a.app x t - b.app x t,fun _ _ _ => by rw [a.linear,b.linear];grind⟩
  intCast := ⟨fun i => scalar (Int.cast i : K)⟩
  zsmul := ⟨fun i a => comp (scalar (Int.cast i : K)) a⟩
  neg_add_cancel a := point fun x t => by change -a.app x t + a.app x t = 0*x t; grind
  sub_eq_add_neg a b := point fun x t => Ring.sub_eq_add_neg (a.app x t) (b.app x t)
  neg_zsmul i a := point fun x t => by
    change (Int.cast (-i) : K)*a.app x t = -((Int.cast i : K)*a.app x t)
    rw [Ring.intCast_neg,Ring.neg_mul]
  zsmul_natCast_eq_nsmul n a := by
    change comp (scalar (Int.cast (OfNat.ofNat n) : K)) a = comp (scalar (Nat.cast n : K)) a
    rw [Ring.intCast_ofNat,ofNat_eq_natCast]
  intCast_ofNat n := by
    change scalar (Int.cast (OfNat.ofNat n) : K) = scalar (OfNat.ofNat n : K)
    rw [Ring.intCast_ofNat]
  intCast_neg i := point fun x t => by
    change (Int.cast (-i) : K)*x t = -((Int.cast i : K)*x t)
    rw [Ring.intCast_neg,Ring.neg_mul]

@[simp] theorem mul_apply (a b : Op K X) (x : X → K) :
    (a*b).app x = a.app (b.app x) := rfl
@[simp] theorem add_apply (a b : Op K X) (x : X → K) (t : X) :
    (a+b).app x t = a.app x t + b.app x t := rfl
@[simp] theorem neg_apply (a : Op K X) (x : X → K) (t : X) :
    (-a).app x t = -a.app x t := rfl
@[simp] theorem sub_apply (a b : Op K X) (x : X → K) (t : X) :
    (a-b).app x t = a.app x t - b.app x t := rfl
@[simp] theorem one_apply (x : X → K) (t : X) : (1 : Op K X).app x t = x t :=
  one_mul _
@[simp] theorem zero_apply (x : X → K) (t : X) : (0 : Op K X).app x t = 0 :=
  zero_mul _
@[simp] theorem scalar_apply (c : K) (x : X → K) (t : X) :
    (scalar c).app x t = c * x t := rfl

theorem half {c : K} (hc : c+c = 1) : scalar c + scalar c = (1 : Op K X) :=
  point fun x t => by rw [add_apply,scalar_apply,← right_distrib,hc,one_mul,one_apply]

#print axioms half
end Op
end Graph


namespace OccupiedCube.Parity

def f (n : Nat) : Int := if n/2%2 = 0 then 1 else -1
def g (n : Nat) : Int := f (n+3)

theorem period_two (n : Nat) : f (n+2) = -f n := by
  unfold f
  split <;> split <;> omega

theorem square_f (n : Nat) : f n * f n = 1 := by
  unfold f
  split <;> decide

theorem rise (n : Nat) : g (n+1) * f n = 1 := by
  change f (n+2+2) * f n = 1
  rw [period_two, period_two, Int.neg_neg, square_f]

theorem fall (n : Nat) : g n * f (n+1) = -1 := by
  change f (n+1+2) * f (n+1) = -1
  rw [period_two, Int.neg_mul, square_f]


def shift (a : Nat → Nat → Int) (l r : Nat) : Int :=
  (if l = 0 then 0 else a (l-1) r) - (if r = 0 then 0 else a l (r-1))

def coeff (d : Nat) : Nat → Nat → Nat → Int
  | 0, l, r => if l = 0 ∧ r = 0 then 1 else 0
  | 1, l, r => shift (coeff d 0) l r
  | j+2, l, r =>
    shift (coeff d (j+1)) l r +
    ((j+1)*(d-(j+1)+1) : Nat) * coeff d j l r

def Supported (j : Nat) (a : Nat → Nat → Int) :=
  ∀ l r, a l r ≠ 0 → l+r ≤ j ∧ (l+r)%2 = j%2

theorem shift_support (j : Nat) (a : Nat → Nat → Int) (h : Supported j a) :
    Supported (j+1) (shift a) := by
  intro l r ha
  have hl := h (l-1) r
  have hr := h l (r-1)
  unfold shift at ha
  split at ha <;> split at ha <;> omega

theorem initial (d : Nat) : Supported 0 (coeff d 0) := by
  intro l r h
  rw [coeff] at h
  split at h <;> omega

theorem support (d j : Nat) : Supported j (coeff d j) := by
  match j with
  | 0 => exact initial d
  | 1 => exact shift_support _ _ (initial d)
  | j+2 =>
    have h1 := shift_support _ _ (support d (j+1))
    have h0 := support d j
    intro l r h
    rw [coeff] at h
    by_cases hb : coeff d j l r = 0
    · rw [hb, Int.mul_zero, Int.add_zero] at h
      exact h1 l r h
    · have := h0 l r hb
      omega


abbrev Word := Nat → Bool

def toggle (x : Word) (i : Nat) : Word := fun j => if j = i then !(x j) else x j

def count (x : Word) : Nat → Nat
  | 0 => 0
  | n+1 => count x n + if x n then 1 else 0

theorem outside (x : Word) (i n : Nat) (hi : n ≤ i) :
    count (toggle x i) n = count x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [count, ih (by omega), toggle, show n ≠ i by omega]

theorem edge_count (x : Word) (i n : Nat) (hi : i < n) :
    if x i then count x n = count (toggle x i) n + 1
    else count (toggle x i) n = count x n + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = i
    · subst n
      cases hx : x i <;> simp [count, outside x i i (Nat.le_refl _), toggle, hx]
    · specialize ih (by omega)
      rw [count, count, show toggle x i n = x n by simp [toggle,h]]
      cases hx : x i <;> simp [hx] at ih ⊢ <;> omega

theorem edge_sign (x : Word) (i n : Nat) (hi : i < n) :
    g (count (toggle x i) n) * f (count x n) = if x i then -1 else 1 := by
  have h := edge_count x i n hi
  split at h
  · rw [h, fall]
    simp_all
  · rw [h, rise]
    simp_all

theorem involutive (x : Word) (i : Nat) : toggle (toggle x i) i = x := by
  funext j
  unfold toggle
  split <;> simp

end OccupiedCube.Parity


namespace OccupiedCube.Geometry
open Parity
abbrev Triple := Nat × Nat × Nat

def triples : List Triple := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]

theorem size : triples.length = 35 := by decide

def digit (Q v : Nat) : Nat → Nat
  | 0 => v%Q
  | n+1 => digit Q (v/Q) n

theorem digit_lt {Q : Nat} (hq : 0 < Q) (v i : Nat) : digit Q v i < Q := by
  induction i generalizing v with
  | zero => exact Nat.mod_lt _ hq
  | succ i ih => exact ih _

theorem determine (Q n a b : Nat) (hq : 0 < Q) (ha : a < Q^n) (hb : b < Q^n)
    (h : ∀ i, i < n → digit Q a i = digit Q b i) : a = b := by
  induction n generalizing a b with
  | zero => simp only [Nat.pow_zero] at ha hb; omega
  | succ n ih =>
    rw [Nat.pow_succ] at ha hb
    have hc := ih (a/Q) (b/Q) ((Nat.div_lt_iff_lt_mul hq).mpr ha)
      ((Nat.div_lt_iff_lt_mul hq).mpr hb) (fun i hi => h (i+1) (by omega))
    have hd : a%Q = b%Q := h 0 (by omega)
    have e := Nat.mod_add_div a Q
    rw [hd,hc,Nat.mod_add_div] at e
    exact e.symm

def agree (Q a b : Nat) (i : Nat) : Bool := decide (digit Q a i = digit Q b i)

def match3 (x : Word) (t : Triple) := x t.1 && x t.2.1 && x t.2.2
def odd3 (x : Word) : List Triple → Bool
  | [] => false
  | t :: ts => xor (match3 x t) (odd3 x ts)

def seven (a b c d e f g : Bool) : Word
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => g

set_option maxHeartbeats 3000000 in
theorem test :
    ∀ a b c d e f g, let x := seven a b c d e f g
      odd3 x triples = decide (count x 7 = 3 ∨ count x 7 = 7) := by decide

theorem overlap (x : Word) : odd3 x triples = decide (count x 7 = 3 ∨ count x 7 = 7) :=
  test (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

theorem count_all (x : Word) (n : Nat) :
    count x n ≤ n ∧ (count x n = n ↔ ∀ i, i < n → x i = true) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count]
    constructor
    · split <;> omega
    constructor
    · intro h i hi
      have hn : x n = true := by split at h <;> first | assumption | omega
      by_cases e : i = n
      · rw [e]; exact hn
      exact ih.2.mp (by split at h <;> omega) i (by omega)
    · intro h
      simp only [h n (by omega), ↓reduceIte, ih.2.mpr (fun i hi => h i (by omega))]

theorem all_iff (Q a b : Nat) (hq : 0 < Q) (ha : a < Q^7) (hb : b < Q^7) :
    count (agree Q a b) 7 = 7 ↔ a = b := by
  rw [(count_all _ _).2]
  constructor
  · exact fun h => determine Q 7 a b hq ha hb (fun i hi => of_decide_eq_true (h i hi))
  · rintro rfl i _
    simp [agree]

def pack (q i j : Nat) := i + q*j

theorem pack_lt {q m i j : Nat} (hi : i < q) (hj : j < m) : pack q i j < q*m := by
  have := Nat.mul_le_mul_left q hj
  rw [Nat.mul_succ] at this
  unfold pack
  omega

theorem pack_eq {q i j a b : Nat} (hi : i < q) (ha : a < q) :
    pack q i j = pack q a b ↔ i = a ∧ j = b := by
  constructor
  · intro h
    have hm := congrArg (fun z => z%q) h
    simp only [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt ha] at hm
    unfold pack at h
    exact ⟨hm,Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by omega)⟩
  · rintro ⟨rfl,rfl⟩; rfl

def key (Q v : Nat) (t : Triple) :=
  pack Q (digit Q v t.1) (pack Q (digit Q v t.2.1) (digit Q v t.2.2))

theorem key_lt (Q v : Nat) (hq : 0 < Q) (t : Triple) : key Q v t < Q^3 := by
  rw [show Q^3 = Q*(Q*Q) by grind]
  exact pack_lt (digit_lt hq _ _) (pack_lt (digit_lt hq _ _) (digit_lt hq _ _))

theorem key_eq (Q v w : Nat) (hq : 0 < Q) (t : Triple) :
    decide (key Q v t = key Q w t) = match3 (agree Q v w) t := by
  unfold key
  simp only [pack_eq (digit_lt hq _ _) (digit_lt hq _ _)]
  simp [match3,agree,Bool.and_assoc]

end OccupiedCube.Geometry


namespace OccupiedCube.Geometry
open Parity

def sequence (Q v : Nat) : Nat → List Triple → List Nat
  | _, [] => []
  | b, t::ts => pack (Q^3) (key Q v t) b :: sequence Q v (b+1) ts

theorem span {Q v b j : Nat} (hq : 0 < Q) {ts : List Triple}
    (hj : j ∈ sequence Q v b ts) : Q^3*b ≤ j ∧ j < Q^3*(b+ts.length) := by
  induction ts generalizing b with
  | nil => simp [sequence] at hj
  | cons t ts ih =>
    rw [sequence,List.mem_cons] at hj
    rw [List.length_cons]
    rcases hj with rfl|hj
    · exact ⟨Nat.le_add_left _ _,pack_lt (key_lt _ _ hq _) (by omega)⟩
    obtain ⟨lo,hi⟩ := ih hj
    rw [show b+1+ts.length = b+(ts.length+1) by omega] at hi
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ (by omega : b ≤ b+1)) lo, hi⟩

def change (x : Word) : List Nat → Word
  | [] => x
  | i :: s => change (toggle x i) s

def parity (x : Word) : List Nat → Bool
  | [] => false
  | i :: s => xor (x i) (parity x s)

theorem changed_other (x : Word) (s : List Nat) (i : Nat) (h : i ∉ s) :
    change x s i = x i := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih =>
    simp only [List.mem_cons,not_or] at h
    rw [change, ih _ h.2]
    simp [toggle,h.1]

theorem read_congr (x y : Word) (s : List Nat) (h : ∀ i ∈ s, x i = y i) :
    parity x s = parity y s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [parity, parity,h a (by simp),ih (fun i hi => h i (by simp [hi]))]

theorem separate {Q u v b c j : Nat} {ts : List Triple} (hq : 0 < Q)
    (h : b + ts.length ≤ c ∨ c + ts.length ≤ b)
    (hj : j ∈ sequence Q v b ts) : j ∉ sequence Q u c ts := by
  intro hj'
  obtain ⟨l,r⟩ := span hq hj
  obtain ⟨l',r'⟩ := span hq hj'
  rcases h with h|h
  · have := Nat.mul_le_mul_left (Q^3) h
    omega
  · have := Nat.mul_le_mul_left (Q^3) h
    omega

theorem aligned (Q u v b : Nat) (hq : 0 < Q) (x : Word) (ts : List Triple) :
    parity (change x (sequence Q u b ts)) (sequence Q v b ts) =
      xor (parity x (sequence Q v b ts)) (odd3 (agree Q u v) ts) := by
  induction ts generalizing b x with
  | nil => rfl
  | cons t ts ih =>
    let a := pack (Q^3) (key Q u t) b
    let z := pack (Q^3) (key Q v t) b
    have apart (v w : Nat) :
        pack (Q^3) (key Q v t) b ∉ sequence Q w (b+1) ts := by
      intro h
      exact Nat.not_lt.mpr (span hq h).1 (pack_lt (key_lt Q v hq t) (by omega))
    have preserve : parity (toggle x a) (sequence Q v (b+1) ts) =
        parity x (sequence Q v (b+1) ts) := by
      apply read_congr
      intro i hi
      have hn : i ≠ a := by rintro rfl; exact apart u v hi
      simp [toggle, hn]
    have flipBit : toggle x a z = xor (x z) (match3 (agree Q u v) t) := by
      have eq : a = z ↔ key Q u t = key Q v t := by
        simp only [a,z,pack_eq (key_lt Q u hq t) (key_lt Q v hq t),and_true]
      rw [← key_eq Q u v hq]
      simp only [toggle, ← eq]
      by_cases h : a = z
      · simp [h]
      · simp [h,Ne.symm h]
    rw [sequence,sequence,change,parity,parity,odd3,changed_other _ _ _ (apart v u),
      ih,preserve,flipBit]
    simp only [z]
    cases x (pack (Q^3) (key Q v t) b) <;>
      cases parity x (sequence Q v (b+1) ts) <;> cases odd3 (agree Q u v) ts <;>
      cases match3 (agree Q u v) t <;> rfl

def names (Q q v : Nat) := sequence Q v (35*q) triples

theorem names_length (Q q v : Nat) : (names Q q v).length = 35 := by
  have len (ts : List Triple) (b : Nat) : (sequence Q v b ts).length = ts.length := by
    induction ts generalizing b with
    | nil => rfl
    | cons t ts ih => rw [sequence,List.length_cons,ih,List.length_cons]
  rw [names,len,size]

theorem names_lt {Q q v n i : Nat} (hq : 0 < Q) (h : q < n) (hi : i ∈ names Q q v) :
    i < 35*n*Q^3 := by
  have e := (span hq hi).2
  rw [size,← Nat.mul_succ,Nat.mul_comm (Q^3)] at e
  exact Nat.lt_of_lt_of_le e (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))

theorem action (Q p q u v : Nat) (hq : 0 < Q) (hu : u < Q^7) (hv : v < Q^7) (x : Word) :
    parity (change x (names Q p u)) (names Q q v) =
      xor (parity x (names Q q v)) (decide (p = q ∧ (u = v ∨ count (agree Q u v) 7 = 3))) := by
  by_cases h : p = q
  · subst p
    rw [names,names,aligned _ _ _ _ hq,overlap]
    simp only [all_iff _ _ _ hq hu hv, true_and, or_comm]
  · have dist : 35*q + triples.length ≤ 35*p ∨ 35*p + triples.length ≤ 35*q := by
      rw [size]; omega
    simp only [h,false_and,decide_false,Bool.xor_false]
    apply read_congr
    intro i hi
    exact changed_other x _ i (separate hq dist hi)

end OccupiedCube.Geometry


namespace OccupiedCube.Triangle
open Lean.Grind.Semiring Lean.Grind.Ring
open OccupiedCube.Parity
variable {R : Type} [Lean.Grind.Ring R]
attribute [local instance] Lean.Grind.Ring.intCast

def sum (a : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => sum a n + a n

def eval (d : Nat) (a : Nat → Nat → Int) (B V : R) : R :=
  sum (fun l => sum (fun r => (Int.cast (a l r) : R) * (B^l * V * B^r)) (d-l+1)) (d+1)

def factorial : Nat → Int
  | 0 => 1
  | n+1 => ((n+1 : Nat) : Int) * factorial n


def inputs (B X : R) : Nat → R
  | 0 => X
  | r+1 => B * inputs B X r

theorem inputs_eq (B X : R) (r : Nat) : inputs B X r = B^r * X := by
  induction r with
  | zero => rw [inputs, pow_zero, one_mul]
  | succ r ih => rw [inputs, ih, ← mul_assoc, show r+1 = 1+r by omega, pow_add, pow_succ, pow_zero, one_mul]

def row (a : Nat → Nat → Int) (B V X : R) (l n : Nat) : R :=
  V * sum (fun r => Int.cast (a l r) * inputs B X r) n

def fullRow (d : Nat) (a : Nat → Nat → Int) (B V : R) (l : Nat) : R :=
  sum (fun r => Int.cast (a l r) * (B^l * V * B^r)) (d-l+1)

theorem row_eq (a : Nat → Nat → Int) (B V X : R) (l n : Nat) :
    B^l * row a B V X l n =
      sum (fun r => Int.cast (a l r) * (B^l * V * B^r)) n * X := by
  unfold row
  induction n with
  | zero => simp only [sum, mul_zero, zero_mul]
  | succ n ih =>
    rw [sum, sum, left_distrib, left_distrib, right_distrib, ih, inputs_eq]
    rw [← mul_assoc (B^l) V, ← mul_assoc (B^l * V), ← intCast_mul_comm]
    simp only [mul_assoc]


def descend (d : Nat) (a : Nat → Nat → Int) (B V X : R) : Nat → R
  | 0 => row a B V X d 1
  | k+1 => B * descend d a B V X k + row a B V X (d-(k+1)) (k+2)

theorem tail_eq (d : Nat) (a : Nat → Nat → Int) (B V X : R)
    (k : Nat) (hk : k ≤ d) :
    sum (fullRow d a B V) (d-k) * X + B^(d-k) * descend d a B V X k =
      eval d a B V * X := by
  induction k with
  | zero =>
    change _ = sum (fullRow d a B V) (d+1) * X
    rw [Nat.sub_zero, descend, row_eq, sum.eq_2 _ d, right_distrib]
    simp only [fullRow, Nat.sub_self]
  | succ k ih =>
    have step : d-k = d-(k+1)+1 := by omega
    specialize ih (by omega)
    rw [step, sum.eq_2 _ (d-(k+1)), right_distrib, pow_succ] at ih
    rw [descend, left_distrib, ← mul_assoc _ B, row_eq, add_comm (B^(d-(k+1)) * B * _),
      ← add_assoc]
    unfold fullRow at ih ⊢
    rw [show d-(d-(k+1))+1 = k+2 by omega] at ih
    exact ih

theorem horner (d : Nat) (a : Nat → Nat → Int) (B V X : R) :
    descend d a B V X d = eval d a B V * X := by
  have h := tail_eq d a B V X d (Nat.le_refl _)
  rw [Nat.sub_self, sum, zero_mul, pow_zero, one_mul, add_comm, add_zero] at h
  exact h

end OccupiedCube.Triangle





namespace OccupiedCube.Triangle
open Lean.Grind.Semiring Lean.Grind.Ring OccupiedCube.Parity
variable {R : Type} [Lean.Grind.Ring R]
attribute [local instance] Lean.Grind.Ring.intCast
theorem zero_add (a : R) : 0 + a = a := by rw [add_comm, add_zero]


theorem sum_congr (n : Nat) {a b : Nat → R} (h : ∀ i, i < n → a i = b i) :
    sum a n = sum b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sum_first (a : Nat → R) (n : Nat) :
    sum a (n+1) = a 0 + sum (fun i => a (i+1)) n := by
  induction n with
  | zero => simp [sum,add_zero,zero_add]
  | succ n ih => rw [sum.eq_2 a (n+1), ih, sum.eq_2 _ n, add_assoc]

theorem sum_map (f : R → R) (z : f 0 = 0) (ad : ∀ a b, f (a+b) = f a + f b)
    (s : Nat → R) (n : Nat) : sum (fun i => f (s i)) n = f (sum s n) := by
  induction n with
  | zero => exact z.symm
  | succ n ih => rw [sum,sum,ih,ad]

theorem sum_zeros (n : Nat) : sum (fun _ => (0 : R)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,ih,add_zero]

theorem sum_left (b : R) (s : Nat → R) (n : Nat) :
    sum (fun i => b * s i) n = b * sum s n :=
  sum_map (fun x => b*x) (mul_zero b) (left_distrib b) s n

theorem sum_right (b : R) (s : Nat → R) (n : Nat) :
    sum (fun i => s i * b) n = sum s n * b :=
  sum_map (fun x => x*b) (zero_mul b) (fun x y => right_distrib x y b) s n

theorem sum_add (s t : Nat → R) (n : Nat) :
    sum (fun i => s i + t i) n = sum s n + sum t n := by
  induction n with
  | zero => simp [sum,add_zero]
  | succ n ih => rw [sum,sum,sum,ih]; grind

theorem sum_sub (s t : Nat → R) (n : Nat) :
    sum (fun i => s i - t i) n = sum s n - sum t n := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => rw [sum,sum,sum,ih]; grind

abbrev Table := Nat → Nat → Int

theorem eval_add (d : Nat) (a b : Table) (B V : R) :
    eval d (fun l r => a l r + b l r) B V = eval d a B V + eval d b B V := by
  simp only [eval, intCast_add, right_distrib, sum_add]

theorem eval_sub (d : Nat) (a b : Table) (B V : R) :
    eval d (fun l r => a l r - b l r) B V = eval d a B V - eval d b B V := by
  have dif (x y z : R) : (x-y)*z = x*z - y*z := by grind
  simp only [eval, intCast_sub, dif, sum_sub]

theorem eval_factor (d : Nat) (b : Int) (a : Table) (B V : R) :
    eval d (fun l r => b * a l r) B V = Int.cast b * eval d a B V := by
  simp only [eval, intCast_mul, mul_assoc, sum_left]

theorem pad (d : Nat) (a : Table) (B V : R) (h : ∀ l r, d < l+r → a l r = 0) :
    eval (d+1) a B V = eval d a B V := by
  unfold eval
  rw [sum.eq_2 _ (d+1)]
  have zero (l r : Nat) (hr : d < l+r) :
      Int.cast (a l r) * (B^l * V * B^r) = 0 := by rw [h l r hr, intCast_zero, zero_mul]
  simp only [Nat.sub_self, sum.eq_2 _ 0, sum.eq_1,zero (d+1) 0 (by omega),add_zero]
  apply sum_congr
  intro i hi
  rw [show d+1-i+1 = d-i+1+1 by omega, sum.eq_2 _ (d-i+1), zero i _ (by omega),add_zero]

def ad (B V : R) := B*V - V*B

theorem shift_eval (d : Nat) (a : Table) (B V : R) :
    eval (d+1) (shift a) B V = ad B (eval d a B V) := by
  unfold ad shift
  rw [eval_sub]
  congr 1
  · unfold eval
    rw [sum_first]
    simp only [ite_true, Nat.succ_ne_zero, ite_false,Nat.add_sub_add_right,
      Nat.add_sub_cancel, intCast_zero, zero_mul, sum_zeros, zero_add]
    rw [← sum_left]
    apply sum_congr
    intro i _
    rw [← sum_left]
    apply sum_congr
    intro j _
    have p : B^(i+1) = B * B^i := by
      rw [Nat.add_comm, pow_add,pow_succ,pow_zero,one_mul]
    rw [p, ← mul_assoc B (Int.cast _), ← intCast_mul_comm]
    simp only [mul_assoc]
  · unfold eval
    rw [sum.eq_2 _ (d+1)]
    simp only [Nat.sub_self, sum.eq_2 _ 0, sum.eq_1,ite_true, intCast_zero, zero_mul, add_zero]
    rw [← sum_right]
    apply sum_congr
    intro i hi
    rw [sum_first]
    simp only [ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
      intCast_zero, zero_mul, zero_add]
    rw [show d+1-i = d-i+1 by omega, ← sum_right]
    apply sum_congr
    intro j _
    rw [pow_succ]
    simp only [mul_assoc]

def gen (d : Nat) (B V : R) (j : Nat) := eval j (coeff d j) B V

theorem gen_zero (d : Nat) (B V : R) : gen d B V 0 = V := by
  simp [gen,coeff,eval,sum,pow_zero,intCast_one, one_mul,mul_one,zero_add]

theorem gen_one (d : Nat) (B V : R) : gen d B V 1 = ad B V := by
  change eval (0+1) (shift (coeff d 0)) B V = _
  rw [shift_eval, ← gen, gen_zero]

theorem gen_step (d : Nat) (B V : R) (j : Nat) :
    gen d B V (j+2) = ad B (gen d B V (j+1)) +
      Int.cast ((j+1)*(d-(j+1)+1) : Nat) * gen d B V j := by
  have z (l r : Nat) (h : j < l+r) : coeff d j l r = 0 := by
    by_cases hz : coeff d j l r = 0
    · exact hz
    · have := (support d j l r hz).1
      omega
  unfold gen
  rw [show coeff d (j+2) = fun l r => shift (coeff d (j+1)) l r +
      ((j+1)*(d-(j+1)+1) : Nat) * coeff d j l r by funext l r; rw [coeff],
      eval_add, shift_eval,eval_factor,pad (j+1) _ _ _ (fun l r h => z l r (by omega)),
      pad j _ _ _ z]

end OccupiedCube.Triangle


namespace OccupiedCube.Rotation
open Lean.Grind.Semiring Lean.Grind.Ring Triangle
variable {R : Type} [Lean.Grind.Ring R]
attribute [local instance] Lean.Grind.Ring.intCast

theorem ad_add (B a b : R) : ad B (a+b) = ad B a + ad B b := by unfold ad; grind
theorem ad_mul (B a b : R) : ad B (a*b) = ad B a * b + a * ad B b := by unfold ad; grind
theorem ad_zero (B : R) : ad B 0 = 0 := by unfold ad; grind

def k (n : Nat) : R := Int.cast (n : Int)
theorem k_succ (n : Nat) : (k (n+1) : R) = k n + 1 := by
  unfold k
  rw [Int.natCast_add,intCast_add,Int.natCast_one,intCast_one]
theorem k_zero : (k 0 : R) = 0 := intCast_zero
theorem k_comm (n : Nat) (a : R) : a * k n = k n * a := (intCast_mul_comm _ _).symm


def F (Z X : Nat → R) (W : R) : List Nat → Nat → R
  | [], 0 => W
  | [], _+1 => 0
  | i::s, 0 => Z i * F Z X W s 0
  | i::s, j+1 => Z i * F Z X W s (j+1) + X i * F Z X W s j

def product (A : Nat → R) (W : R) : List Nat → R
  | [] => W
  | i::s => A i * product A W s

variable (B : R) (Z X : Nat → R) (W : R)
theorem F_low (s : List Nat) : F Z X W s 0 = product Z W s := by
  induction s <;> simp_all [F,product]
theorem F_above (s : List Nat) (j : Nat) (h : s.length < j) : F Z X W s j = 0 := by
  induction s generalizing j with
  | nil => cases j with
    | zero => omega
    | succ j => rfl
  | cons i s ih =>
    simp only [List.length_cons] at h
    cases j with
    | zero => omega
    | succ j => rw [F,ih _ (by omega), ih _ (by omega),mul_zero,mul_zero,add_zero]
theorem F_high (s : List Nat) : F Z X W s s.length = product X W s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [List.length_cons,F,F_above Z X W s _ (by omega),mul_zero,zero_add,ih,product]

def rotates (s : List Nat) : Prop :=
  ∀ i ∈ s, ad B (Z i) = X i ∧ ad B (X i) = -Z i
variable (hW : ad B W = 0)
include hW

theorem F_first (s : List Nat) (h : rotates B Z X s) :
    ad B (F Z X W s 0) = F Z X W s 1 := by
  induction s with
  | nil => exact hW
  | cons i s ih =>
    have hi := (h i (by simp)).1
    rw [F,ad_mul,hi,ih (fun l hl => h l (by simp [hl])),F,add_comm]

theorem F_next (s : List Nat) (h : rotates B Z X s) (j : Nat) :
    ad B (F Z X W s (j+1)) = k (j+2) * F Z X W s (j+2) -
      (k s.length - k j) * F Z X W s j := by
  induction s generalizing j with
  | nil =>
    cases j <;> simp only [F,List.length_nil,k_zero,ad_zero] <;> grind
  | cons i s ih =>
    have ht : rotates B Z X s := fun l hl => h l (by simp [hl])
    obtain ⟨hz,hx⟩ := h i (by simp)
    rw [F,ad_add,ad_mul,ad_mul,hz,hx,ih ht j,List.length_cons,F]
    cases j with
    | zero =>
      rw [F_first B Z X W hW s ht, F]
      simp only [k_succ,k_zero]
      have h0 := k_comm s.length (Z i)
      clear ih
      simp only [sub_eq_add_neg,left_distrib,right_distrib,neg_mul,mul_neg,← mul_assoc,h0]
      grind
    | succ j =>
      rw [ih ht j,F]
      simp only [k_succ]
      have h0 := k_comm s.length (Z i)
      have h1 := k_comm s.length (X i)
      have h2 := k_comm j (Z i)
      have h3 := k_comm j (X i)
      clear ih
      simp only [sub_eq_add_neg,left_distrib,right_distrib,neg_mul,mul_neg,← mul_assoc,h0,h1,h2,h3]
      grind
omit hW in
theorem ad_cast (u : Int) (a : R) : ad B (Int.cast u * a) = Int.cast u * ad B a := by
  have he := intCast_mul_comm u B
  unfold ad
  rw [← mul_assoc B, ← he]
  grind
omit hW in
theorem cancel (a b : R) (d j : Nat) (h : j+1 ≤ d) :
    Int.cast (factorial (j+1)) * (k (j+2) * a - (k d - k j) * b) +
    Int.cast ((j+1)*(d-(j+1)+1) : Nat) * (Int.cast (factorial j) * b) =
    Int.cast (factorial (j+2)) * a := by
  have dif : k (d-(j+1)+1) = (k d : R) - k j := by
    unfold k
    rw [← intCast_sub,show ((d-(j+1)+1 : Nat) : Int) = (d : Int) - (j : Int) by omega]
  have prod : (Int.cast ((j+1)*(d-(j+1)+1) : Nat) : R) = k (j+1) * (k d - k j) := by
    rw [← dif,Int.natCast_mul,intCast_mul]
    rfl
  have fac (n : Nat) : (Int.cast (factorial (n+1)) : R) = k (n+1) * Int.cast (factorial n) := by
    rw [factorial,intCast_mul]; rfl
  rw [prod,fac (j+1),fac j]
  have h1 := k_comm (j+2) (k (j+1) * Int.cast (factorial j) : R)
  have h2 := intCast_mul_comm (factorial j) (k d - k j : R)
  rw [sub_eq_add_neg _ ((k d - k j)*b),left_distrib,← mul_assoc _ (k (j+2)), h1, mul_neg,
      mul_assoc (k (j+1)) (Int.cast (factorial j)) ((k d - k j)*b),← mul_assoc (Int.cast (factorial j)), h2]
  clear fac
  grind

theorem F_gen (s : List Nat) (h : rotates B Z X s) (j : Nat) (hj : j ≤ s.length) :
    gen s.length B (product Z W s) j = Int.cast (factorial j) * F Z X W s j := by
  match j with
  | 0 => rw [gen_zero,F_low,factorial,intCast_one,one_mul]
  | 1 => rw [gen_one,← F_low,F_first B Z X W hW s h,show factorial 1 = 1 by rfl,intCast_one,one_mul]
  | j+2 =>
    rw [gen_step, F_gen s h (j+1) (by omega), F_gen s h j (by omega),
        ad_cast,F_next B Z X W hW s h j,cancel _ _ _ _ (by omega)]

theorem toggle (s : List Nat) (h : rotates B Z X s) :
    eval s.length (Parity.coeff s.length s.length) B (product Z W s) =
      Int.cast (factorial s.length) * product X W s := by
  rw [← gen, F_gen B Z X W hW s h _ (Nat.le_refl _), F_high]

end OccupiedCube.Rotation

namespace OccupiedCube.Rotation
open Lean.Grind.Semiring Lean.Grind.Ring Triangle
variable {R : Type} [Lean.Grind.Ring R]
attribute [local instance] Lean.Grind.Ring.intCast

theorem eval_linear (d : Nat) (a : Table) (B U V : R) :
    eval d a B (U+V) = eval d a B U + eval d a B V := by
  simp only [eval,left_distrib,right_distrib,sum_add]

theorem eval_family (d : Nat) (a : Table) (B : R) (V : Nat → R) (n : Nat) :
    eval d a B (sum V n) = sum (fun i => eval d a B (V i)) n := by
  induction n with
  | zero => simp only [sum,eval,mul_zero,zero_mul,sum_zeros,add_zero]
  | succ n ih => rw [sum,sum,eval_linear,ih]

def bank (A W : Nat → R) (s : Nat → List Nat) (n : Nat) : R :=
  sum (fun i => product A (W i) (s i)) n

theorem weighted (d n : Nat) (s : Nat → List Nat) (B : R) (Z X W : Nat → R)
    (hs : ∀ i, i < n → (s i).length = d)
    (hr : ∀ i, i < n → rotates B Z X (s i)) (hw : ∀ i, i < n → ad B (W i) = 0) :
    eval d (Parity.coeff d d) B (bank Z W s n) =
      Int.cast (factorial d) * bank X W s n := by
  unfold bank
  rw [eval_family,← sum_left]
  apply sum_congr
  intro i hi
  rw [← hs i hi]
  exact toggle B Z X (W i) (hw i hi) (s i) (hr i hi)

end OccupiedCube.Rotation


namespace OccupiedCube.Selectors
open Lean.Grind.Semiring Lean.Grind.Ring Triangle Rotation
variable {R : Type} [Lean.Grind.Ring R]

def sq (A T : R) := ad A (ad A T)


def shared (A B x : R) :=
  let a := A*x
  A * (A * (B*x) - 2 * (B*a)) + B * (A*a)

theorem shared_eq (A B x : R) : shared A B x = sq A B * x := by
  unfold shared sq ad
  grind

theorem linear (A B T : R) : sq A (B+T) = sq A B + sq A T := by
  simp only [sq,ad_add]

theorem family (A : R) (B : Nat → R) (n : Nat) :
    sq A (sum B n) = sum (fun i => sq A (B i)) n :=
  (sum_map (sq A) (by rw [sq,ad_zero,ad_zero]) (linear A) B n).symm

theorem ad_plus (A B T : R) : ad (A+B) T = ad A T + ad B T := by
  unfold ad; grind

def cross (A B T : R) := ad A (ad B T) + ad B (ad A T)
theorem polarize (A B T : R) : sq (A+B) T = sq A T + sq B T + cross A B T := by
  unfold sq cross
  rw [ad_plus,ad_plus,ad_add,ad_add]
  grind

theorem sum_const (A : R) (n : Nat) : sum (fun _ => A) n = k n * A := by
  induction n with
  | zero => rw [sum,k_zero,zero_mul]
  | succ n ih => rw [sum,ih,k_succ,right_distrib,one_mul]

theorem cross_sum (M : Nat → R) (A T : R) (n : Nat) :
    sum (fun i => cross (M i) A T) n = cross (sum M n) A T := by
  induction n with
  | zero => simp only [sum,cross,ad]; grind
  | succ n ih =>
    rw [sum,sum,ih]
    unfold cross
    rw [ad_plus,ad_plus,ad_add]
    grind

def singles (M : Nat → R) (T : R) (n : Nat) := sum (fun i => sq (M i) T) n
def pairs (M : Nat → R) (T : R) (n : Nat) :=
  sum (fun j => sum (fun i => sq (M i + M j) T) j) n

theorem pair_sum (M : Nat → R) (T : R) (n : Nat) :
    pairs M T n = sq (sum M n) T + (k n - 2) * singles M T n := by
  induction n with
  | zero => simp only [pairs,singles,sum,sq,ad]; grind
  | succ n ih =>
    rw [pairs,sum, ← pairs, ih, sum, polarize,
      show singles M T (n+1) = singles M T n + sq (M n) T by rfl,k_succ]
    have h : sum (fun i => sq (M i + M n) T) n =
        singles M T n + k n * sq (M n) T + cross (sum M n) (M n) T := by
      simp only [polarize,sum_add,sum_const,cross_sum,singles]
    rw [h]
    grind

theorem eight (M : Nat → R) (T : R) :
    pairs M T 8 - 6 * singles M T 8 = sq (sum M 8) T := by
  rw [pair_sum]
  simp only [k_succ,k_zero]
  grind


theorem discard (A P T : R) (ha : P*A = A*P) (ht : P*T = T*P) :
    sq (A+P) T = sq A T := by
  have h : ad P T = 0 := by rw [ad,ht]; grind
  have g : ad P (ad A T) = 0 := by
    have e : P*(A*T) = (A*T)*P := by rw [← mul_assoc,ha,mul_assoc,ht,mul_assoc]
    have f : P*(T*A) = (T*A)*P := by rw [← mul_assoc,ht,mul_assoc,ha,mul_assoc]
    rw [ad,ad,sub_eq_add_neg (A*T),left_distrib,right_distrib,mul_neg,neg_mul,e,f]
    grind
  rw [sq,ad_plus A P T,h,add_zero,ad_plus,g,add_zero,sq]

theorem pair_branch (A M N P T : R) (h : A + A = M + N + P)
    (ha : P*(M+N) = (M+N)*P) (ht : P*T = T*P) :
    sq A (4*T) = sq (M+N) T := by
  calc
    _ = sq (A+A) T := by unfold sq ad; grind
    _ = _ := by rw [h,discard _ _ _ ha ht]

theorem one_branch (A M P T : R) (h : A = M + P)
    (ha : P*M = M*P) (ht : P*T = T*P) :
    sq A (-(6*T)) = -(6*sq M T) := by
  calc
    _ = -(6*sq A T) := by unfold sq ad; grind
    _ = _ := by rw [h,discard _ _ _ ha ht]

theorem collapse (M : Nat → R) (P A T X : R) (h : sum M 8 = 8*A + P)
    (ha : P*A = A*P) (ht : P*T = T*P) (inv : A*A = 1) (home : A*T*A = X*T) :
    pairs M T 8 - 6 * singles M T 8 = 128 * (T - X*T) := by
  have c : P*(8*A) = (8*A)*P := by
    rw [show P*(8*A)=8*(P*A) by grind,ha,mul_assoc]
  rw [eight,h,discard _ _ _ c ht]
  have e : sq (8*A) T = 64 * ((A*A)*T + T*(A*A) - 2*(A*T*A)) := by
    unfold sq ad
    grind
  rw [e,inv,one_mul,mul_one,home]
  grind

end OccupiedCube.Selectors


namespace OccupiedCube.Rows
open Parity Geometry Triangle Rotation Selectors Graph Graph.Op
open Lean.Grind.Semiring Lean.Grind.Ring

abbrev State := Word × Word × Word
def home (Q j : Nat) := j%Q^7
def label (Q j : Nat) := names Q (j/Q^7) (home Q j)
def mark (Q t j : Nat) (y : Word) :=
  if home Q j = t then parity y (label Q j) else false
def row (Q t : Nat) (s : State) : State :=
  (fun j => xor (s.1 j) (mark Q t j s.2.1), s.2.1, Parity.toggle s.2.2 t)
def helper (Q i : Nat) (s : State) : State := (s.1,change s.2.1 (label Q i),s.2.2)
def datum (i : Nat) (s : State) : State := (Parity.toggle s.1 i,s.2)

theorem row_twice (Q t : Nat) (s : State) : row Q t (row Q t s) = s := by
  simp only [row,Parity.involutive]
  congr 1
  funext j
  cases s.1 j <;> cases mark Q t j s.2.1 <;> rfl

theorem row_comm (Q t r : Nat) (s : State) : row Q t (row Q r s) = row Q r (row Q t s) := by
  simp only [row,Prod.mk.injEq,true_and]
  refine ⟨?_,?_⟩
  · funext j
    cases s.1 j <;> cases mark Q t j s.2.1 <;> cases mark Q r j s.2.1 <;> rfl
  · funext j
    unfold Parity.toggle
    split <;> split <;> rfl

theorem mark_hit (Q i j : Nat) (hq : 0 < Q) (y : Word) :
    mark Q (home Q i) j (change y (label Q i)) =
      if j = i then !(mark Q (home Q i) j y) else mark Q (home Q i) j y := by
  have low (a : Nat) : home Q a < Q^7 := Nat.mod_lt _ (Nat.pow_pos hq)
  unfold mark label
  by_cases h : home Q j = home Q i
  · simp only [h,ite_true,action _ _ _ _ _ hq (low i) (low i),true_or,and_true]
    have same : i/Q^7 = j/Q^7 ↔ j = i := by
      constructor
      · intro he
        have e := Nat.mod_add_div j (Q^7)
        unfold home at h
        rw [h,← he,Nat.mod_add_div] at e
        exact e.symm
      · intro e; rw [e]
    by_cases e : j = i
    · simp [e]
    · simp [e, same]
  · have ne : j ≠ i := by rintro rfl; exact h rfl
    simp [h,ne]

theorem row_hit (Q i : Nat) (hq : 0 < Q) (s : State) :
    row Q (home Q i) (helper Q i (row Q (home Q i) s)) = helper Q i (datum i s) := by
  simp only [row,helper,datum,Parity.involutive]
  congr 1
  funext j
  rw [mark_hit _ _ _ hq]
  simp only [Parity.toggle]
  split <;> cases s.1 j <;> cases mark Q (home Q i) j s.2.1 <;> rfl

theorem row_miss (Q i t : Nat) (hq : 0 < Q) (h : t ≠ home Q i)
    (d : count (agree Q (home Q i) t) 7 ≠ 3) (s : State) :
    helper Q i (row Q t s) = row Q t (helper Q i s) := by
  simp only [row,helper]
  congr 1
  funext j
  unfold mark label
  split
  next e =>
    have low (a : Nat) : home Q a < Q^7 := Nat.mod_lt _ (Nat.pow_pos hq)
    rw [action _ _ _ _ _ hq (low i) (low j)]
    simp [e,d,Ne.symm h]
  · rfl

variable {K : Type} [Lean.Grind.Ring K]
abbrev A (K : Type) [Lean.Grind.Ring K] := Op K State
def pull (p : State → State) : A K := ⟨fun x s => x (p s),fun _ _ _ => rfl⟩
def R (Q t : Nat) : A K := pull (row Q t)
def T (Q i : Nat) : A K := pull (helper Q i)
def X (i : Nat) : A K := pull (datum i)

theorem commute (Q t r : Nat) : (R Q t : A K)*R Q r = R Q r*R Q t := by
  apply point
  intro x s
  exact congrArg x (row_comm Q r t s)

theorem inv (Q t : Nat) : (R Q t : A K)*R Q t = 1 := by
  apply point
  intro x s
  rw [one_apply]
  exact congrArg x (row_twice Q t s)

theorem home_op (Q i : Nat) (hq : 0 < Q) :
    (R Q (home Q i) : A K)*T Q i*R Q (home Q i) = X i*T Q i := by
  apply point
  intro x s
  exact congrArg x (row_hit Q i hq s)

theorem miss (Q i t : Nat) (hq : 0 < Q) (h : t ≠ home Q i)
    (d : count (agree Q (home Q i) t) 7 ≠ 3) : (R Q t : A K) * T Q i = T Q i * R Q t := by
  apply point
  intro x s
  exact congrArg x (row_miss Q i t hq h d s)

variable {D : Type} [Lean.Grind.Ring D]
def signs (a : D) (x : Word) (j : Nat) := if x j then a else -a
theorem sign_count (a : D) (x : Word) (n : Nat) :
    sum (signs a x) n = (k (count x n)+k (count x n)-k n)*a := by
  induction n with
  | zero => rw [sum,count,k_zero]; grind
  | succ n ih =>
    rw [sum,ih,signs,count,k_succ]
    cases x n
    · grind
    · simp only [↓reduceIte,k_succ]; grind

def M (Q i j : Nat) : A K :=
  sum (fun t => if j = 7 then R Q t else signs (R Q t) (agree Q (home Q i) t) j) (Q^7)
def score (Q i t : Nat) : A K :=
  sum (signs (R Q t) (agree Q (home Q i) t)) 7 + R Q t

theorem swap (a : Nat → Nat → D) (r m : Nat) :
    sum (fun i => sum (a i) m) r = sum (fun j => sum (fun i => a i j) r) m := by
  induction r with
  | zero => simp only [sum,sum_zeros]
  | succ r ih => rw [sum,ih,← sum_add]; rfl

theorem aggregate (Q i : Nat) : sum (M Q i : Nat → A K) 8 = sum (score Q i) (Q^7) := by
  unfold M
  rw [swap]
  apply sum_congr
  intro t _
  rw [sum.eq_2 _ 7,score]
  simp only [ite_true]
  congr 1

theorem home_score (Q i : Nat) (hq : 0 < Q) :
    (score Q i (home Q i) : A K) = 8 * R Q (home Q i) := by
  have h : home Q i < Q^7 := Nat.mod_lt _ (Nat.pow_pos hq)
  rw [score,sign_count,(all_iff _ _ _ hq h h).mpr rfl]
  simp only [k_succ,k_zero]
  grind

theorem dead (Q i t : Nat) (d : count (agree Q (home Q i) t) 7 = 3) :
    (score Q i t : A K) = 0 := by
  rw [score,sign_count,d]
  simp only [k_succ,k_zero]
  grind

theorem sum_comm (b : D) (a : Nat → D) (n : Nat) (h : ∀ i, i < n → a i*b = b*a i) :
    sum a n * b = b * sum a n := by
  rw [← sum_left,← sum_right]
  exact sum_congr _ h

theorem score_comm (Q i t : Nat) (b : A K) (h : R Q t*b = b*R Q t) :
    score Q i t*b = b*score Q i t := by
  have eq : sum (signs (R Q t) (agree Q (home Q i) t)) 7 * b =
      b * sum (signs (R Q t) (agree Q (home Q i) t)) 7 := by
    apply sum_comm
    intro j _
    unfold signs
    split
    · exact h
    · rw [neg_mul,mul_neg,h]
  rw [score,left_distrib,right_distrib,eq,h]

def rest (Q i t : Nat) : A K := if t = home Q i then 0 else score Q i t

theorem split_sum (Q i : Nat) (hq : 0 < Q) :
    sum (M Q i : Nat → A K) 8 = 8*R Q (home Q i) + sum (rest Q i) (Q^7) := by
  have p (n : Nat) : sum (score Q i : Nat → A K) n =
      (if home Q i < n then 8*R Q (home Q i) else 0) + sum (rest Q i) n := by
    induction n with
    | zero => simp [sum,add_zero]
    | succ n ih =>
      rw [sum,sum,ih,rest]
      by_cases hn : n = home Q i
      · subst n
        simp only [Nat.lt_irrefl,ite_false,Nat.lt_succ_self,ite_true,home_score _ _ hq]
        grind
      · simp only [hn,ite_false,show home Q i < n+1 ↔ home Q i < n by omega,add_assoc]
  rw [aggregate,p]
  simp [show home Q i < Q^7 from Nat.mod_lt _ (Nat.pow_pos hq)]

theorem selector_total (Q i : Nat) (hq : 0 < Q) :
    pairs (M Q i) (T Q i : A K) 8 - 6 * singles (M Q i) (T Q i) 8 =
      128 * (T Q i - X i*T Q i) := by
  apply collapse _ _ _ _ _ (split_sum Q i hq) _ _ (inv _ _) (home_op _ _ hq)
  · apply sum_comm
    intro t _
    unfold rest
    split
    · rw [zero_mul,mul_zero]
    exact score_comm _ _ _ _ (commute _ _ _)
  · apply sum_comm
    intro t _
    unfold rest
    split
    · rw [zero_mul,mul_zero]
    next h =>
      by_cases d : count (agree Q (home Q i) t) 7 = 3
      · rw [dead Q i t d,zero_mul,mul_zero]
      exact score_comm _ _ _ _ (miss _ _ _ hq h d)

end OccupiedCube.Rows







namespace OccupiedCube

private theorem slack (k i : Nat) (hi : i < k) :
    (2*k - (i+1))*(k+1)*(2*k+i) < (2*k-i)*k*(2*k+(i+1)) := by
  have e : (2*k - (i+1))*(k+1)*(2*k+i) + (2*k+i*(i+1)) =
      (2*k-i)*k*(2*k+(i+1)) := by
    obtain ⟨d, hd⟩ : ∃ d, k = i+1+d := ⟨k-(i+1), by omega⟩
    subst k
    rw [show 2*(i+1+d)-(i+1) = i+1+2*d by omega,
        show 2*(i+1+d)-i = i+2+2*d by omega]
    grind
  omega

private theorem advance (k i : Nat) (hi : i < k)
    (h : (2*k-i)*(k+1)^i ≤ (2*k+i)*k^i) :
    (2*k-(i+1))*(k+1)^(i+1) < (2*k+(i+1))*k^(i+1) := by
  rw [Nat.pow_succ, Nat.pow_succ]
  suffices (2*k-i) * ((2*k-(i+1))*((k+1)^i*(k+1))) <
           (2*k-i) * ((2*k+(i+1))*(k^i*k)) from Nat.lt_of_mul_lt_mul_left this
  calc
    _ = (2*k-(i+1))*(k+1)*((2*k-i)*(k+1)^i) := by ac_rfl
    _ ≤ (2*k-(i+1))*(k+1)*((2*k+i)*k^i) := Nat.mul_le_mul_left _ h
    _ = ((2*k-(i+1))*(k+1)*(2*k+i))*k^i := by ac_rfl
    _ < ((2*k-i)*k*(2*k+(i+1)))*k^i :=
      Nat.mul_lt_mul_of_pos_right (slack k i hi) (Nat.pow_pos (by omega))
    _ = _ := by ac_rfl

theorem quotient_bound (k : Nat) (hk : 0 < k) : (k+1)^k < 3*k^k := by
  have bound (i : Nat) (hi : i ≤ k) : (2*k-i)*(k+1)^i ≤ (2*k+i)*k^i := by
    induction i with
    | zero => simp
    | succ i ih => exact Nat.le_of_lt (advance k i hi (ih (by omega)))
  have last := advance k (k-1) (by omega) (bound _ (by omega))
  rw [show k-1+1 = k by omega, show 2*k-k = k by omega,
      show 2*k+k = k*3 by omega, Nat.mul_assoc] at last
  exact Nat.lt_of_mul_lt_mul_left last


abbrev Cell := Nat × Nat
abbrev Chart := List Cell × Nat


def spread (k : Nat) : Nat → Nat → Nat → Chart
  | 0, _, v => ([], v)
  | n+1, z, v =>
    let rest := spread k n (z/2) (v/k)
    ((v%k + 1, z%2) :: rest.1, rest.2)


def foldBack (k y : Nat) : List Cell → Nat × Nat
  | [] => (0, y)
  | c :: cs =>
    let rest := foldBack k y cs
    (c.2 + 2*rest.1, (c.1-1) + k*rest.2)

def Regular (k : Nat) (c : Cell) : Prop :=
  0 < c.1 ∧ c.1 ≤ k ∧ c.2 < 2

theorem spread_spec (k : Nat) (hk : 0 < k) (n z v : Nat) (hz : z < 2^n) :
    let p := spread k n z v
    p.1.length = n ∧ (∀ c ∈ p.1, Regular k c) ∧ p.2 = v / k^n ∧
    foldBack k p.2 p.1 = (z,v) := by
  induction n generalizing z v with
  | zero =>
    have : z = 0 := by simp at hz; omega
    simp [spread, foldBack, this]
  | succ n ih =>
    have hz' : z/2 < 2^n := by rw [Nat.pow_succ] at hz; omega
    obtain ⟨hlen, hreg, hy, hread⟩ := ih (z/2) (v/k) hz'
    simp only [spread, List.length_cons, foldBack, hread]
    refine ⟨congrArg Nat.succ hlen, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · have hv := Nat.mod_lt v hk
        simp only [Regular]
        omega
      · exact hreg c hc
    · rw [hy, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm k]
    · simp [Nat.mod_add_div]


def put (t : Nat) : Nat → List Cell → List Cell
  | 0, cs => (0,t) :: cs
  | _+1, [] => [(0,t)]
  | f+1, c :: cs => c :: put t f cs


def pull : List Cell → Option (Nat × Nat × List Cell)
  | [] => none
  | c :: cs =>
    if c.1 = 0 then some (0, c.2, cs)
    else (pull cs).map (fun p => (p.1+1, p.2.1, c :: p.2.2))

theorem put_spec (k t f : Nat) (cs : List Cell)
    (hcs : ∀ c ∈ cs, Regular k c) (hf : f ≤ cs.length) :
    let out := put t f cs
    out.length = cs.length+1 ∧
    (∀ c ∈ out, c = (0,t) ∨ Regular k c) ∧ pull out = some (f,t,cs) := by
  induction f generalizing cs with
  | zero =>
    simp only [put, List.length_cons, pull, ite_true]
    refine ⟨trivial, ?_, trivial⟩
    intro c hc
    exact (List.mem_cons.mp hc).imp_right (hcs c)
  | succ f ih =>
    cases cs with
    | nil => simp at hf
    | cons c cs =>
      have h : Regular k c := hcs c (by simp)
      have hn : c.1 ≠ 0 := Nat.ne_of_gt h.1
      obtain ⟨hl, hr, hp⟩ := ih cs (fun x hx => hcs x (by simp [hx])) (by simpa using hf)
      simp only [put, List.length_cons, pull, hn, ite_false, hp, Option.map_some]
      refine ⟨congrArg Nat.succ hl, ?_, trivial⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr h
      · exact hr x hx

def residualLimit (k : Nat) := 2*(k+1)^k
def volume (k : Nat) := residualLimit k * 2^k * (k+1)

theorem volume_eq (k : Nat) : volume k = (2*(k+1))^(k+1) := by
  rw [volume, residualLimit, Nat.mul_pow, Nat.pow_succ, Nat.pow_succ]
  ac_rfl

def encode (k r t : Nat) : Chart :=
  let q := r/(k+1)
  let p := spread k k (q % 2^k) (q / 2^k)
  (put t (r%(k+1)) p.1, p.2)


def Within (k : Nat) (p : Chart) : Prop :=
  p.1.length = k+1 ∧ p.2 < 6 ∧ ∀ c ∈ p.1, c.1 ≤ k ∧ c.2 < 2

def candidate (k : Nat) (p : Chart) : Option (Nat × Nat) := do
  let (f,t,cs) ← pull p.1
  let (z,v) := foldBack k p.2 cs
  return (f + (k+1)*(z + 2^k*v), t)


def decode (k : Nat) (p : Chart) : Option (Nat × Nat) := do
  let (r,t) ← candidate k p
  if r < volume k ∧ t < 2 ∧ encode k r t = p then some (r,t) else none

theorem encode_spec (k : Nat) (hk : 0 < k) (r t : Nat)
    (hr : r < volume k) (ht : t < 2) :
    Within k (encode k r t) ∧ decode k (encode k r t) = some (r,t) := by
  let q := r/(k+1)
  let z := q % 2^k
  let v := q / 2^k
  let f := r%(k+1)
  let p := spread k k z v
  have hq : q < residualLimit k * 2^k := (Nat.div_lt_iff_lt_mul (by omega)).mpr hr
  have hv : v < residualLimit k := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hq
  have hz : z < 2^k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  obtain ⟨hl, hreg, hy, hfold⟩ := spread_spec k hk k z v hz
  have hf : f ≤ p.1.length := by
    rw [show p.1.length = k from hl]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  obtain ⟨hlen, hc, hp⟩ := put_spec k t f p.1 hreg hf
  have hcan : candidate k (encode k r t) = some (r,t) := by
    change candidate k (put t f p.1, p.2) = _
    have hfold' : foldBack k p.2 p.1 = (z,v) := hfold
    simp [candidate, hp, hfold', f, z, v, q, Nat.mod_add_div]
  constructor
  · change Within k (put t f p.1, p.2)
    refine ⟨hlen.trans (congrArg Nat.succ hl), ?_, ?_⟩
    · change p.2 < 6
      rw [show p.2 = v/k^k from hy]
      apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos hk)).mpr
      unfold residualLimit at hv
      have := quotient_bound k hk
      omega
    · intro c h
      rcases hc c h with h | h
      · subst c
        exact ⟨Nat.zero_le _, ht⟩
      · exact h.2
  · simp [decode, hcan, hr, ht]

theorem decode_iff (k : Nat) (hk : 0 < k) (p : Chart) (r t : Nat) :
    decode k p = some (r,t) ↔ r < volume k ∧ t < 2 ∧ encode k r t = p := by
  constructor
  · unfold decode
    cases candidate k p with
    | none => simp
    | some pair =>
      obtain ⟨a,b⟩ := pair
      simp only [Option.bind_eq_bind, Option.bind]
      split <;> simp_all
      rintro rfl rfl
      assumption
  · rintro ⟨hr,ht,rfl⟩
    exact (encode_spec k hk r t hr ht).2

theorem disjoint (k : Nat) (hk : 0 < k) {r t s u : Nat}
    (hr : r < volume k) (ht : t < 2) (hs : s < volume k) (hu : u < 2)
    (eq : encode k r t = encode k s u) : r = s ∧ t = u := by
  have h := (encode_spec k hk r t hr ht).2
  rw [eq, (encode_spec k hk s u hs hu).2] at h
  exact Prod.mk.inj (Option.some.inj h.symm)

end OccupiedCube







namespace OccupiedCube.Collector

def hole (k r : Nat) := r%(k+1)

def Profile (p : Chart) (f t : Nat) : Prop :=
  p.1[f]? = some (0,t) ∧
  (∀ i u, p.1[i]? = some (0,u) → i = f ∧ u = t)

def paint (p : Chart) (f t : Nat) : Chart := (p.1.set f (0,t), p.2)

theorem put_profile (k f t : Nat) (cs : List Cell) (hf : f ≤ cs.length)
    (hc : ∀ c ∈ cs, Regular k c) :
    Profile (put t f cs, 0) f t ∧
    ∀ u, (put t f cs).set f (0,u) = put u f cs := by
  induction f generalizing cs with
  | zero =>
    refine ⟨⟨rfl, ?_⟩, fun _ => rfl⟩
    intro i u h
    cases i with
    | zero => simpa [put, eq_comm] using h
    | succ i =>
      have h' : cs[i]? = some (0,u) := h
      have : 0 < 0 := (hc _ (List.mem_of_getElem? h')).1
      omega
  | succ f ih =>
    cases cs with
    | nil => simp at hf
    | cons c cs =>
      obtain ⟨⟨hz, hu⟩,hp⟩ := ih cs (by simpa using hf) (fun x hx => hc x (by simp [hx]))
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact hz
      · intro i u h
        cases i with
        | zero =>
          have he : c = (0,u) := Option.some.inj h
          have hx := (hc c (by simp)).1
          rw [he] at hx
          exact False.elim (Nat.lt_irrefl _ hx)
        | succ i =>
          obtain ⟨rfl, rfl⟩ := hu i u h
          exact ⟨rfl,rfl⟩
      · intro u
        exact congrArg (List.cons c) (hp u)

theorem profile (k r t : Nat) (hk : 0 < k) :
    Profile (encode k r t) (hole k r) t ∧
    ∀ u, paint (encode k r t) (hole k r) u = encode k r u := by
  let q := r/(k+1)
  let p := spread k k (q%2^k) (q/2^k)
  obtain ⟨hl, hc, _, _⟩ := spread_spec k hk k (q%2^k) (q/2^k)
    (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have hf : hole k r ≤ p.1.length := by
    rw [show p.1.length = k from hl]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  obtain ⟨h, hp⟩ := put_profile k _ t p.1 hf hc
  exact ⟨h, fun u => congrArg (fun cs => (cs, p.2)) (hp u)⟩

theorem xor_eq_zero (b c : Nat) (h : b ^^^ c = 0) : b = c := by
  have := congrArg (fun n : Nat => n ^^^ c) h
  simpa [Nat.xor_assoc] using this

def edit (p : Chart) (i b c : Nat) : Chart :=
  let a := p.1[i]?.getD (0,0)
  (p.1.set i (a.1 ^^^ b ^^^ c, a.2), p.2)

theorem edit_at (k r t b c : Nat) (hk : 0 < k) :
    edit (encode k r t) (hole k r) b c =
      ((encode k r t).1.set (hole k r) (b ^^^ c,t), (encode k r t).2) := by
  simp [edit, (profile k r t hk).1.1]

theorem edit_same (k r t b : Nat) (hk : 0 < k) :
    edit (encode k r t) (hole k r) b b = encode k r t := by
  rw [edit_at k r t b b hk, Nat.xor_self]
  exact (profile k r t hk).2 t

theorem edit_different (k r t s u b c : Nat) (hk : 0 < k) (hbc : b ≠ c) :
    edit (encode k r t) (hole k r) b c ≠ encode k s u := by
  intro h
  have he := (profile k s u hk).1.1
  rw [← h, edit_at k r t b c hk] at he
  simp only [List.getElem?_set] at he
  split at he
  · split at he
    · exact hbc (xor_eq_zero b c (Prod.mk.inj (Option.some.inj he)).1)
    · contradiction
  · have := ((profile k r t hk).1.2 _ _ he).1
    exact (by assumption : hole k r ≠ hole k s) this.symm

theorem unchanged (k r i t u : Nat) (hk : 0 < k) (hi : i ≠ hole k r) :
    (encode k r t).1[i]? = (encode k r u).1[i]? := by
  rw [← (profile k r t hk).2 u]
  exact (List.getElem?_set_ne (a := (0,u)) hi.symm).symm

theorem repaint (k r i b c t u : Nat) (hk : 0 < k) (hi : i ≠ hole k r) :
    paint (edit (encode k r t) i b c) (hole k r) u = edit (encode k r u) i b c := by
  simp only [paint, edit]
  rw [← unchanged k r i t u hk hi, ← (profile k r t hk).2 u, List.set_comm _ _ hi]
  rfl

theorem foreign (k r i b c s t u : Nat) (hk : 0 < k) (hi : i ≠ hole k r)
    (h : edit (encode k r t) i b c = encode k s u) :
    u = t ∧ ∀ v, edit (encode k r v) i b c = encode k s v := by
  have e : (encode k s u).1[hole k r]? = some (0,t) := by
    rw [← h]
    simp only [edit, List.getElem?_set_ne hi]
    exact (profile k r t hk).1.1
  obtain ⟨hg, ht⟩ := (profile k s u hk).1.2 _ _ e
  refine ⟨ht.symm, ?_⟩
  intro v
  rw [← repaint k r i b c t v hk hi, h, hg, (profile k s u hk).2 v]

abbrev XBank := Nat → Nat → Bool

def flip (x : XBank) (i b : Nat) : XBank :=
  fun j d => if i = j ∧ b = d then !(x j d) else x j d

theorem flip_twice (x : XBank) (i b : Nat) :
    flip (flip x i b) i b = x := by
  funext j d
  unfold flip
  split <;> simp

open Lean.Grind.AddCommGroup
variable {R : Type} [Lean.Grind.Ring R]

def signed (t : Nat) (w : R) : R := if t = 0 then w else -w

def atCell (p : Chart) (i : Nat) := p.1[i]?.getD (0,0)
def pulse (p : Chart) (i b : Nat) := edit p i b 0

theorem read_other (p : Chart) (i b j : Nat) (h : i ≠ j) :
    atCell (pulse p i b) j = atCell p j := by
  simp [atCell, pulse, edit, List.getElem?_set_ne h]

theorem read_here (p : Chart) (i b : Nat) (h : i < p.1.length) :
    atCell (pulse p i b) i = ((atCell p i).1 ^^^ b,(atCell p i).2) := by
  simp [atCell, pulse, edit, List.getElem?_set_self h]

theorem pulse_pair (p : Chart) (i b c : Nat) (hi : i < p.1.length) :
    pulse (pulse p i b) i c = edit p i b c := by
  have aux (q : Chart) (a : Nat) : pulse q i a =
      (q.1.set i ((atCell q i).1 ^^^ a, (atCell q i).2), q.2) := by
    simp [pulse, edit, atCell]
  rw [aux, read_here p i b hi, aux]
  simp only [List.set_set]
  rfl

theorem pulse_comm (p : Chart) (i b j c : Nat) (h : i ≠ j) :
    pulse (pulse p i b) j c = pulse (pulse p j c) i b := by
  simp only [pulse, edit, List.getElem?_set_ne h, List.getElem?_set_ne h.symm]
  rw [List.set_comm _ _ h]

theorem flip_comm (x : XBank) (i b j c : Nat) (h : i ≠ j) :
    flip (flip x i b) j c = flip (flip x j c) i b := by
  funext a d
  unfold flip
  split <;> split <;> grind



def mask (x : XBank) (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => mask x j n ^^^ (if x j (n+1) then n+1 else 0)

theorem mask_change (x : XBank) (i b j n : Nat) (hb : 0 < b) :
    mask x j n ^^^ mask (flip x i b) j n = if i = j ∧ b ≤ n then b else 0 := by
  induction n with
  | zero => simp [mask, show ¬ b ≤ 0 by omega]
  | succ n ih =>
    have aux (a u c v : Nat) : (a ^^^ u) ^^^ (c ^^^ v) = (a ^^^ c) ^^^ (u ^^^ v) :=
      by ac_rfl
    rw [mask, mask, aux, ih]
    by_cases h : i = j ∧ b = n+1
    · obtain ⟨rfl,rfl⟩ := h
      cases hx : x i (n+1) <;> simp [flip, hx, show ¬ n+1 ≤ n by omega]
    · have he : i = j ∧ b ≤ n+1 ↔ i = j ∧ b ≤ n := by grind
      simp [flip, h, he]

theorem mask_fits (x : XBank) (j n d : Nat) (hn : n < 2^d) :
    mask x j n < 2^d := by
  induction n with
  | zero => exact hn
  | succ n ih =>
    rw [mask]
    apply Nat.xor_lt_two_pow (ih (by omega))
    split <;> omega



theorem conjugate (p : Chart) (x : XBank) (k i b j : Nat) (hi : i < p.1.length)
    (hb : 0 < b) (hk : b ≤ k) :
    ((atCell p j).1 ^^^ mask x j k ^^^ mask (flip x i b) j k, (atCell p j).2) =
      atCell (pulse p i b) j := by
  rw [Nat.xor_assoc, mask_change x i b j k hb]
  by_cases h : i = j
  · subst j
    simp [hk, read_here p i b hi]
  · simp [h, read_other p i b j h]


theorem stays_in_range (p : Chart) (x : XBank) (k d i b j : Nat)
    (hk : k+1 = 2^d) (hs : (atCell p j).1 ≤ k) :
    (atCell p j).1 ^^^ mask x j k ≤ k ∧
    (atCell p j).1 ^^^ mask x j k ^^^ mask (flip x i b) j k ≤ k := by
  have ha := Nat.xor_lt_two_pow (show (atCell p j).1 < 2^d by omega)
      (mask_fits x j k d (by omega))
  have hc := Nat.xor_lt_two_pow ha (mask_fits (flip x i b) j k d (by omega))
  omega


end OccupiedCube.Collector



namespace OccupiedCube.Rows
open Parity Geometry Triangle Rotation Selectors Graph Graph.Op
open Lean.Grind.Semiring Lean.Grind.Ring

theorem flip_flip (x : Word) (i j : Nat) :
    Parity.toggle (Parity.toggle x i) j = Parity.toggle (Parity.toggle x j) i := by
  funext m
  unfold Parity.toggle
  split <;> split <;> rfl

theorem change_flip (x : Word) (s : List Nat) (i : Nat) :
    change (Parity.toggle x i) s = Parity.toggle (change x s) i := by
  induction s generalizing x with
  | nil => rfl
  | cons j s ih => rw [change,change,flip_flip x i j,ih]

theorem change_comm (x : Word) (s r : List Nat) :
    change (change x s) r = change (change x r) s := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih => simp only [change,ih,change_flip]

theorem change_inv (x : Word) (s : List Nat) : change (change x s) s = x := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih =>
    rw [change,change,← change_flip,Parity.involutive,ih]

def mask (Q : Nat) (d : Word) (x : Word) : Nat → Word
  | 0 => x
  | n+1 => if d n then change (mask Q d x n) (label Q n) else mask Q d x n

theorem mask_comm (Q : Nat) (d x : Word) (s : List Nat) (n : Nat) :
    mask Q d (change x s) n = change (mask Q d x n) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mask,mask,ih]
    split
    · rw [change_comm]
    · rfl

theorem mask_inv (Q : Nat) (d x : Word) (n : Nat) :
    mask Q d (mask Q d x n) n = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mask,mask]
    split
    · rw [mask_comm,ih,change_inv]
    · exact ih

theorem mask_out (Q : Nat) (d x : Word) (n i : Nat) (hi : n ≤ i) :
    mask Q (Parity.toggle d i) x n = mask Q d x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mask,mask,ih (by omega)]
    simp [Parity.toggle,show n ≠ i by omega]

theorem mask_hit (Q : Nat) (d x : Word) (n i : Nat) (hi : i < n) :
    mask Q (Parity.toggle d i) x n = change (mask Q d x n) (label Q i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [mask,mask]
    by_cases e : n = i
    · subst n
      rw [mask_out _ _ _ _ _ (by omega)]
      cases h : d i <;> simp [Parity.toggle,h,change_inv]
    · rw [ih (by omega),show Parity.toggle d i n = d n by simp [Parity.toggle,e]]
      split
      · rw [change_comm]
      · rfl

def shear (Q n : Nat) (s : State) : State := (s.1,mask Q s.1 s.2.1 n,s.2.2)

theorem restore (Q n i : Nat) (hi : i < n) (s : State) :
    shear Q n (helper Q i (datum i (shear Q n s))) = datum i s := by
  simp only [shear,helper,datum,mask_hit _ _ _ n i hi,mask_comm,mask_inv,change_inv]

variable {K : Type} [Lean.Grind.Ring K]

def correction (Q i : Nat) : A K := pairs (M Q i) (T Q i) 8 - 6 * singles (M Q i) (T Q i) 8
def plain (Q n : Nat) : A K := sum (T Q) n
def bare (n : Nat) : A K := sum X n

theorem finish (Q n : Nat) (hq : 0 < Q) (u : A K) (hu : u*128 = 1) :
    pull (shear Q n) * (plain Q n - u * sum (correction Q) n) * pull (shear Q n) = bare n := by
  rw [plain,bare,← sum_left,← sum_sub,← sum_left,← sum_right]
  apply sum_congr
  intro i hi
  rw [correction,selector_total _ _ hq,← mul_assoc u,hu,one_mul,
    show (T Q i : A K) - (T Q i - X i*T Q i) = X i*T Q i by grind]
  apply point
  intro x s
  exact congrArg x (restore Q n i hi s)


def val (Q i j : Nat) := if j = 7 then 0 else digit Q (home Q i) j
def rank (j k : Nat) := j*(j-1)/2+k
def pairSlot (Q i j k : Nat) := pack Q (val Q i k) (pack Q (val Q i j) (rank j k))
def singleSlot (Q i j : Nat) := 28*Q^2 + pack Q (val Q i j) j
def slots (Q : Nat) := 32*Q^2-1

theorem rank_lt (j k : Nat) (hj : j < 8) (hk : k < j) : rank j k < 28 := by
  have := Nat.mul_le_mul (show j ≤ 7 by omega) (show j-1 ≤ 6 by omega)
  unfold rank
  omega

theorem val_lt (Q i j : Nat) (hq : 0 < Q) : val Q i j < Q := by
  unfold val
  split
  · exact hq
  · exact digit_lt hq _ _

theorem slot_space (Q : Nat) (hq : 3 ≤ Q) : 28*Q^2 + Q*8 ≤ slots Q := by
  have := Nat.mul_le_mul_left Q hq
  rw [slots,Nat.pow_two]
  omega

theorem pairs_fit (Q i j k : Nat) (hq : 3 ≤ Q) (hj : j < 8) (hk : k < j) :
    pairSlot Q i j k < slots Q := by
  have bound := pack_lt (val_lt Q i k (by omega)) (pack_lt (val_lt Q i j (by omega))
    (rank_lt j k hj hk))
  rw [show Q*(Q*28) = 28*Q^2 by grind] at bound
  exact Nat.lt_of_lt_of_le bound (Nat.le_trans (Nat.le_add_right _ _) (slot_space Q hq))

theorem singles_fit (Q i j : Nat) (hq : 3 ≤ Q) (hj : j < 8) :
    singleSlot Q i j < slots Q :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (pack_lt (val_lt Q i j (by omega)) hj) _)
    (slot_space Q hq)

variable {D : Type} [Lean.Grind.Ring D]

def deposit (slot : Nat) (v : D) (b : Nat) : D := if b = slot+1 then v else 0
theorem paid (l n : Nat) (v : D) (hl : l < n) :
    sum (fun b => deposit l v (b+1)) n = v := by
  have eq (m : Nat) : sum (fun b => deposit l v (b+1)) m = if l < m then v else 0 := by
    induction m with
    | zero => simp [sum]
    | succ m ih =>
      rw [sum,ih,deposit]
      by_cases h : m = l
      · subst m; simp [zero_add]
      · simp [h,show l < m+1 ↔ l < m by omega,add_zero]
  simpa only [hl,↓reduceIte] using eq n

theorem delta (n i : Nat) (hi : i < n) (v : D) :
    sum (fun j => if i = j then v else 0) n = v := by
  simpa [deposit,eq_comm] using paid i n v hi

def singleValue (Q i j : Nat) : A K := 6 * sq (M Q i j) (T Q i)
def pairValue (Q i j k : Nat) : A K := sq (M Q i k + M Q i j) (T Q i)

def branch (Q i b : Nat) : A K :=
  sum (fun j => sum (fun k => deposit (pairSlot Q i j k) (pairValue Q i j k) b) j) 8 -
  sum (fun j => deposit (singleSlot Q i j) (singleValue Q i j) b) 8

theorem slot_zero (Q i : Nat) : (branch Q i 0 : A K) = 0 := by
  have z (l : Nat) (x : A K) : deposit l x 0 = 0 := by simp [deposit]
  unfold branch
  simp only [z,sum_zeros]
  grind

theorem whole (Q i : Nat) (hq : 3 ≤ Q) :
    sum (fun b => (branch Q i (b+1) : A K)) (slots Q) = correction Q i := by
  rw [correction,pairs,singles,← sum_left]
  unfold branch
  rw [sum_sub,swap,swap (fun b j => deposit (singleSlot Q i j) (singleValue Q i j : A K) (b+1))]
  congr 1
  · apply sum_congr
    intro j hj
    rw [swap]
    apply sum_congr
    intro k hk
    exact paid _ _ _ (pairs_fit Q i j k hq hj hk)
  · apply sum_congr
    intro j hj
    exact paid _ _ _ (singles_fit Q i j hq hj)

end OccupiedCube.Rows


namespace OccupiedCube.Rows
open Parity Geometry Triangle Rotation Selectors Graph Graph.Op
open Lean.Grind.Semiring Lean.Grind.Ring

def pureFlip (t : Nat) (s : State) : State := (s.1,s.2.1,Parity.toggle s.2.2 t)
def xorRows (Q : Nat) (enable : Word) (s : State) : State :=
  (fun i => xor (s.1 i) (enable (home Q i) && s.2.2 (home Q i) && parity s.2.1 (label Q i)),s.2)

theorem row_xor (Q t : Nat) (enable : Word) (s : State) :
    xorRows Q enable (pureFlip t (xorRows Q enable s)) =
      if enable t then row Q t s else pureFlip t s := by
  unfold xorRows pureFlip row
  split
  next e =>
    congr 1
    funext i
    unfold mark Parity.toggle
    by_cases h : home Q i = t
    · simp only [h,ite_true,e,Bool.true_and]
      cases s.1 i <;> cases s.2.2 t <;> cases parity s.2.1 (label Q i) <;> rfl
    · simp [h]
  next e =>
    congr 1
    funext i
    unfold Parity.toggle
    by_cases h : home Q i = t
    · simp [h,e]
    · simp [h]

def signMask (neg : Word) (s : State) : Nat → Bool
  | 0 => false
  | i+1 => xor (signMask neg s i) (neg i && s.2.2 i)

theorem sign_change (t : Nat) (neg : Word) (s : State) (n : Nat) :
    signMask neg (pureFlip t s) n =
    xor (signMask neg s n) (if t < n then neg t else false) := by
  induction n with
  | zero => simp [signMask]
  | succ n ih =>
    rw [signMask,signMask,ih]
    by_cases h : t = n
    · subst n
      simp only [pureFlip,Parity.toggle,ite_true,Nat.lt_irrefl,Nat.lt_succ_self,ite_false]
      cases signMask neg s t <;> cases neg t <;> cases s.2.2 t <;> rfl
    · simp only [pureFlip,Parity.toggle,Ne.symm h,ite_false,show t < n+1 ↔ t < n by omega]
      rw [Bool.xor_assoc,Bool.xor_assoc,Bool.xor_comm (if t < n then neg t else false)]

variable {K : Type} [Lean.Grind.Ring K]
def signedRow (neg : Word) (t : Nat) (a : A K) := if neg t then -a else a
def phase (neg : Word) (n : Nat) : A K where
  app x s := if signMask neg s n then -x s else x s
  linear _ _ _ := by split <;> grind

def pureCube (n : Nat) : A K := sum (fun t => pull (pureFlip t)) n
def implemented (Q : Nat) (enable neg : Word) : A K :=
  let n := Q^7
  pull (xorRows Q enable) * (phase neg n * pureCube n * phase neg n) * pull (xorRows Q enable)

def rowTerm (Q : Nat) (enable neg : Word) (t : Nat) : A K :=
  signedRow neg t (if enable t then R Q t else pull (pureFlip t))

theorem phase_edge (neg : Word) (n t : Nat) (h : t < n) :
    (phase neg n : A K) * pull (pureFlip t) * phase neg n =
      signedRow neg t (pull (pureFlip t)) := by
  apply point
  intro x s
  simp only [mul_apply,phase,pull,sign_change,h,↓reduceIte,signedRow]
  cases signMask neg s n <;> cases neg t <;> simp only [Bool.false_xor,Bool.true_xor,
    Bool.not_false,Bool.not_true,↓reduceIte,neg_apply] <;> grind

theorem implemented_eq (Q : Nat) (enable neg : Word) :
    (implemented Q enable neg : A K) = sum (rowTerm Q enable neg) (Q^7) := by
  simp only [implemented,pureCube,← sum_left,← sum_right]
  apply sum_congr
  intro t h
  rw [phase_edge _ _ _ h]
  have he : (pull (xorRows Q enable) : A K) * pull (pureFlip t) * pull (xorRows Q enable) =
      if enable t then R Q t else pull (pureFlip t) := by
    apply point
    intro x s
    have eq := congrArg x (row_xor Q t enable s)
    split <;> split at eq <;> first | exact eq | contradiction
  unfold rowTerm signedRow
  split
  · rw [mul_neg,neg_mul,he]
  exact he


def flag (Q i j : Nat) (t : Nat) : Bool :=
  if j = 7 then true else agree Q (home Q i) t j

def selected (Q : Nat) (a : Word) (t : Nat) : A K :=
  if a t then R Q t else -R Q t

theorem digitSum (Q i j : Nat) :
    (M Q i j : A K) = sum (selected Q (flag Q i j)) (Q^7) := by
  apply sum_congr
  intro t _
  by_cases h : j = 7 <;> simp [selected,flag,h,signs]

def enabled (a b : Word) (t : Nat) := a t == b t
def negative (a b : Word) (t : Nat) := !a t && !b t
def extra (a b : Word) (t : Nat) : A K :=
  if enabled a b t then 0 else pull (pureFlip t) + pull (pureFlip t)

theorem split_pair (Q : Nat) (a b : Word) :
    (implemented Q (enabled a b) (negative a b) : A K) + implemented Q (enabled a b) (negative a b) =
      sum (selected Q a) (Q^7) + sum (selected Q b) (Q^7) + sum (extra a b) (Q^7) := by
  rw [implemented_eq,← sum_add,← sum_add,← sum_add]
  apply sum_congr
  intro t _
  cases ha : a t <;> cases hb : b t <;> simp [rowTerm,signedRow,selected,extra,enabled,negative,ha,hb] <;> grind

theorem pure_comm (Q t r : Nat) : (pull (pureFlip t) : A K) * R Q r = R Q r * pull (pureFlip t) := by
  apply point
  intro x s
  apply congrArg x
  simp only [pureFlip,row,flip_flip s.2.2 t r]

theorem extra_comm (Q : Nat) (a b d : Word) :
    sum (extra a b) (Q^7) * sum (selected Q d : Nat → A K) (Q^7) =
    sum (selected Q d) (Q^7) * sum (extra a b) (Q^7) := by
  apply sum_comm
  intro t _
  symm
  apply sum_comm
  intro r _
  have he := (pure_comm (K := K) Q t r).symm
  unfold selected extra
  split <;> split <;>
    simp only [zero_mul,mul_zero,left_distrib,right_distrib,neg_mul,mul_neg,he] <;> grind

def pairRow (Q i j k : Nat) : A K :=
  let a := flag Q i k
  let b := flag Q i j
  implemented Q (enabled a b) (negative a b)

theorem implemented_pair (Q i j k : Nat) :
    sq (pairRow Q i j k : A K) (4*T Q i) = pairValue Q i j k := by
  unfold pairValue
  rw [digitSum,digitSum]
  apply pair_branch _ _ _ _ _ (split_pair _ _ _)
  · rw [left_distrib,right_distrib,extra_comm,extra_comm]
  · apply sum_comm
    intro t _
    have he : pull (pureFlip t)*T Q i = (T Q i : A K)*pull (pureFlip t) := rfl
    unfold extra
    split
    · rw [zero_mul,mul_zero]
    · rw [left_distrib,right_distrib,he]

theorem implemented_single (Q i j : Nat) :
    sq (pairRow Q i j j : A K) (-(6*T Q i)) = -singleValue Q i j := by
  have he : (pairRow Q i j j : A K) = M Q i j := by
    rw [digitSum,pairRow,implemented_eq]
    apply sum_congr
    intro t _
    cases h : flag Q i j t <;> simp [rowTerm,signedRow,selected,enabled,negative,h]
  rw [he,singleValue]
  unfold sq ad
  grind

end OccupiedCube.Rows

namespace OccupiedCube.Rows
open Triangle Selectors Graph Graph.Op Lean.Grind.Semiring
variable {K : Type} [Lean.Grind.Ring K]

def emitted (Q i b : Nat) : A K :=
  sum (fun j => sum (fun k => deposit (pairSlot Q i j k)
    (shared (pairRow Q i j k) (4*T Q i) 1) b) j) 8 +
  sum (fun j => deposit (singleSlot Q i j)
    (shared (pairRow Q i j j) (-(6*T Q i)) 1) b) 8

theorem emitted_eq (Q i b : Nat) : (emitted Q i b : A K) = branch Q i b := by
  have dep (l : Nat) (v : A K) : deposit l (-v) b = -deposit l v b := by
    unfold deposit
    split <;> grind
  simp only [emitted,branch,shared_eq,mul_one,implemented_pair,implemented_single,dep,
    sum_map (fun a : A K => -a) (by grind) (by intros; grind),Lean.Grind.Ring.sub_eq_add_neg]

end OccupiedCube.Rows



namespace OccupiedCube.Outer
open Triangle Selectors Graph Graph.Op
open Lean.Grind.Semiring Lean.Grind.Ring
variable {R : Type} [Lean.Grind.Ring R]

def term (A D B : R) := A*D*B + A*D*B - D*A*B - A*B*D

theorem negative (A D : R) : -(shared A D 1) = term A D A := by
  unfold shared term
  grind

theorem left (f : Nat → R) (n : Nat) (D B : R) :
    term (sum f n) D B = sum (fun i => term (f i) D B) n := by
  simp only [term,← sum_left,← sum_right,sum_sub,sum_add]

theorem right (A D : R) (f : Nat → R) (n : Nat) :
    term A D (sum f n) = sum (fun i => term A D (f i)) n := by
  simp only [term,← sum_left,← sum_right,sum_sub,sum_add]

abbrev State := Chart × Collector.XBank
abbrev A (R : Type) [Lean.Grind.Ring R] := Op R State

def edge (i b : Nat) : A R :=
  ⟨fun x p => x (Collector.pulse p.1 i b, Collector.flip p.2 i b),fun _ _ _ => rfl⟩

def moves (k : Nat) : A R := sum (fun i => sum (fun b => edge i (b+1)) k) (k+1)

def slot (W : Nat → Nat → R) (p : Chart) (l : Nat) :=
  Collector.signed (Collector.atCell p l).2 (W l (Collector.atCell p l).1)

def diag (W : Nat → Nat → R) (k : Nat) : A R :=
  ⟨fun x p => sum (slot W p.1) (k+1)*x p, fun _ _ _ => left_distrib ..⟩

theorem runSum (f : Nat → A R) (n : Nat) (x : State → R) (p : State) :
    (sum f n).app x p = sum (fun i => (f i).app x p) n := by
  induction n with
  | zero => exact zero_apply _ _
  | succ n ih => rw [sum,sum,add_apply,ih]

def outer (W : Nat → Nat → R) (k : Nat) := -(shared (moves k) (diag W k) 1)

open Rows
variable {K : Type} [Lean.Grind.Ring K]

def selected (Q n : Nat) (_copy b : Nat) : Rows.A K := sum (fun i => emitted Q i b) n

end OccupiedCube.Outer




namespace OccupiedCube.Physical
open Triangle Rotation Graph Graph.Op Lean.Grind.Semiring Lean.Grind.Ring
attribute [local instance] Lean.Grind.Ring.intCast
variable {K : Type} [Lean.Grind.Ring K]

abbrev A (K : Type) [Lean.Grind.Ring K] := Op K Parity.Word
def X (i : Nat) : A K := ⟨fun x y => x (Parity.toggle y i),fun _ _ _ => rfl⟩
def diag (w : Parity.Word → Int) : A K :=
  ⟨fun x y => Int.cast (w y) * x y, fun _ _ _ => left_distrib ..⟩
def z (i : Nat) (y : Parity.Word) : Int := if y i then -1 else 1
def Z (i : Nat) : A K := diag (z i)
def p (n : Nat) (x : Parity.Word) := Parity.f (Parity.count x n)
def q (n : Nat) (x : Parity.Word) := Parity.g (Parity.count x n)
def C (n : Nat) : A K := sum X n
def generator (c : K) (n : Nat) : A K := scalar c * sum (fun i => X i * Z i) n

theorem edge (n i : Nat) (hi : i < n) : (diag (q n) : A K)*X i*diag (p n) = X i * Z i := by
  apply point
  intro x t
  have he := Parity.edge_sign (Parity.toggle t i) i n hi
  rw [Parity.involutive] at he
  simp only [mul_apply,diag,q,p,X,Z,z,← mul_assoc,← intCast_mul,he]

theorem twice (c : K) (hc : c+c = 1) (n : Nat) :
    2*generator c n = sum (fun i => X i * Z i) n := by
  rw [generator,← mul_assoc,show 2 * (scalar c : A K) = scalar c + scalar c by grind,
    half hc,one_mul]

theorem link (c : K) (hc : c+c = 1) (n : Nat) :
    2*generator c n = diag (q n)*C n*diag (p n) := by
  rw [twice c hc,C,← sum_left,← sum_right]
  apply sum_congr
  exact fun i hi => (edge n i hi).symm

theorem externalX (i j : Nat) (ne : i ≠ j) :
    ad ((X i : A K)*Z i) (X j) = 0 := by
  apply point
  intro x t
  have he : Parity.toggle (Parity.toggle t i) j = Parity.toggle (Parity.toggle t j) i := by
    funext m
    simp only [Parity.toggle]
    split <;> split <;> rfl
  have hz : z i (Parity.toggle (Parity.toggle t j) i) = z i (Parity.toggle t i) := by
    simp [z,Parity.toggle,ne]
  simp only [ad,mul_apply,sub_apply,X,Z,diag,hz,he,zero_apply]
  grind

theorem externalZ (i j : Nat) (ne : i ≠ j) :
    ad ((X i : A K)*Z i) (Z j) = 0 := by
  apply point
  intro x t
  have hz : z j (Parity.toggle t i) = z j t := by simp [z,Parity.toggle,Ne.symm ne]
  simp only [ad,mul_apply,sub_apply,X,Z,diag,hz,zero_apply,← mul_assoc,← intCast_mul,
    Int.mul_comm (z j t)]
  grind

theorem internalX (i : Nat) : ad ((X i : A K)*Z i) (X i) = 2*(-Z i) := by
  apply point
  intro x t
  rw [show 2*(-Z i : A K) = -Z i + -Z i by grind]
  simp only [ad,mul_apply,sub_apply,add_apply,neg_apply,X,Z,diag,Parity.involutive]
  cases ht : t i <;> simp [z,Parity.toggle,ht,intCast_neg,intCast_one,neg_mul,one_mul] <;> grind

theorem internalZ (i : Nat) : ad ((X i : A K)*Z i) (Z i) = 2*X i := by
  apply point
  intro x t
  rw [show 2*(X i : A K) = X i + X i by grind]
  simp only [ad,mul_apply,sub_apply,add_apply,X,Z,diag]
  cases ht : t i <;> simp [z,Parity.toggle,ht,intCast_neg,intCast_one,neg_mul,one_mul] <;> grind

theorem local_ad (c : K) (hc : c+c = 1) (n j : Nat) (T Y : A K)
    (hit : ad (X j * Z j) T = 2*Y)
    (others : ∀ i, i ≠ j → ad (X i * Z i) T = 0) (hj : j < n) :
    ad (generator c n) T = Y := by
  have atN (m : Nat) :
      ad (sum (fun i => X i * Z i) m) T = if j < m then 2*Y else 0 := by
    induction m with
    | zero => simp only [sum,ad,Nat.not_lt_zero,ite_false]; grind
    | succ m ih =>
      rw [sum, show ∀ a b : A K, ad (a+b) T = ad a T + ad b T by intros; unfold ad; grind, ih]
      by_cases h : m = j
      · subst m; simp [hit,zero_add]
      · simp only [others m h,add_zero,show j < m+1 ↔ j < m by omega]
  have he : 2*ad (generator c n) T = 2*Y := by
    rw [show ∀ b : A K, 2 * ad b T = ad (2*b) T by intros; unfold ad; grind, twice c hc, atN]
    simp [hj]
  have h2 : (scalar c : A K)*2 = 1 := by
    rw [show (scalar c : A K)*2 = scalar c + scalar c by grind,half hc]
  have he' := congrArg (fun a => (scalar c : A K)*a) he
  simpa only [← mul_assoc,h2,one_mul] using he'

theorem rotates_on (c : K) (hc : c+c = 1) (n : Nat) (s : List Nat) (hs : ∀ j ∈ s, j < n) :
    rotates (generator c n) Z X s := by
  intro j hj
  exact ⟨local_ad c hc n j _ _ (internalZ j) (fun i h => externalZ i j h) (hs j hj),
    local_ad c hc n j _ _ (internalX j) (fun i h => externalX i j h) (hs j hj)⟩

theorem scale_commute (w : K) (d : Parity.Word → Int) :
    (scalar w : A K) * diag d = diag d * scalar w := by
  apply point
  intro x t
  simp only [mul_apply,scalar_apply,diag,← mul_assoc,intCast_mul_comm (d t) w]

theorem weight_commute (c w : K) (hc : c+c = 1) (n : Nat) :
    ad (generator c n) (scalar w) = 0 := by
  have hz (i : Nat) : ad (X i * Z i) (scalar w) = 0 := by
    have he : X i * scalar w = scalar w * X i := rfl
    rw [ad,mul_assoc,Z,← scale_commute,← mul_assoc,he,mul_assoc]
    grind
  cases n with
  | zero => simp only [generator,sum,mul_zero,ad]; grind
  | succ n => exact local_ad c hc _ 0 _ 0 (by rw [hz,mul_zero]) (fun i _ => hz i) (by omega)

def support (Q : Nat) (q v : Nat → Nat) (i : Nat) := Geometry.names Q (q i) (v i)

def step (N : Nat) (u : K) (a V : A K) : A K :=
  let c := u * Int.cast (2^34 * factorial 35)
  let B := scalar c * (diag (q N) * a * diag (p N))
  scalar (u * Int.cast (2^35 : Int)) * descend 35 (Parity.coeff 35 35) B V 1 35
def eval35 (N : Nat) (u : K) (V : A K) := step N u (C N) V
theorem run (Q m r : Nat) (a v : Nat → Nat) (W : Nat → K)
    (hQ : 0 < Q) (ha : ∀ i, i < r → a i < m) (_c u : K)
    (_hc : _c+_c = 1) (hu : u * Int.cast (2^35 * factorial 35) = 1) :
    eval35 (35*m*Q^3) u (bank Z (fun i => scalar (W i)) (support Q a v) r) =
      bank X (fun i => scalar (W i)) (support Q a v) r := by
  let n := 35*m*Q^3

  let c := u * Int.cast (2^34 * factorial 35)
  have hc : c+c = 1 := by
    unfold c
    rw [← left_distrib, ← intCast_add,
      show (2^34 * factorial 35 + 2^34 * factorial 35 : Int) = 2^35 * factorial 35 by
        rw [Int.pow_succ _ 34]; grind]
    exact hu
  have eq : scalar c * (diag (q n) * C n * diag (p n)) = generator c n := by
    rw [← link c hc n, ← mul_assoc, show (scalar c : A K) * 2 = scalar c + scalar c by grind, half hc,one_mul]
  have unit : (scalar (u * Int.cast (2^35 : Int)) : A K) * Int.cast (factorial 35) = 1 := by
    apply point
    intro x t
    change (u*Int.cast (2^35 : Int))*(Int.cast (factorial 35) * x t) = _
    rw [← mul_assoc, mul_assoc u,← intCast_mul,hu,one_mul,one_apply]
  have res := weighted 35 r (support Q a v) (generator c n)
    Z X (fun i => scalar (W i)) (fun i _ => Geometry.names_length _ _ _)
    (fun i hi => rotates_on c hc n _ (fun _ hj => Geometry.names_lt hQ (ha i hi) hj))
    (fun i _ => weight_commute c _ hc n)
  rw [eval35,step]
  rw [eq,horner,mul_one,res,← mul_assoc,unit,one_mul]
theorem toggled (s : List Nat) (w : K) (x : Parity.Word → K) (y : Parity.Word) :
    (product X (scalar w) s).app x y = w * x (Geometry.change y s) := by
  induction s generalizing y with
  | nil => rfl
  | cons i s ih => exact ih (Parity.toggle y i)

theorem applySum (a : Nat → A K) (n : Nat) (x : Parity.Word → K) (y : Parity.Word) :
    (sum a n).app x y = sum (fun i => (a i).app x y) n := by
  induction n with
  | zero => exact zero_apply _ _
  | succ n ih => rw [sum,sum,add_apply,ih]

theorem realized (Q m r : Nat) (a v : Nat → Nat) (W : Nat → K)
    (hQ : 0 < Q) (ha : ∀ i, i < r → a i < m) (c u : K)
    (hc : c+c = 1) (hu : u * Int.cast (2^35 * factorial 35) = 1)
    (x : Parity.Word → K) (y : Parity.Word) :
    (eval35 (35*m*Q^3) u (bank Z (fun i => scalar (W i)) (support Q a v) r)).app x y =
      sum (fun i => W i * x (Geometry.change y (Geometry.names Q (a i) (v i)))) r := by
  rw [run Q m r a v W hQ ha c u hc hu,bank,applySum]
  exact sum_congr _ (fun i _ => toggled _ _ _ _)

end OccupiedCube.Physical


namespace OccupiedCube.Rows
open Geometry Triangle Selectors Graph Graph.Op
open Lean.Grind.Semiring Lean.Grind.Ring
attribute [local instance] Lean.Grind.Ring.intCast
variable {K : Type} [Lean.Grind.Ring K]

def decodeRank (r : Nat) : Nat × Nat :=
  ([(1,0),(2,0),(2,1),(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3),(5,0),(5,1),(5,2),(5,3),(5,4),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5),(7,6)][r]?).getD (0,0)

theorem decodeRank_rank (j k : Nat) (hj : j < 8) (hk : k < j) :
    decodeRank (rank j k) = (j,k) := by
  have table : ∀ a b : Fin 8, b.val < a.val →
      decodeRank (rank a.val b.val) = (a.val,b.val) := by decide
  exact table ⟨j,hj⟩ ⟨k,by omega⟩ hk

def testDigit (Q j v t : Nat) : Bool :=
  if j = 7 then true else decide (v = digit Q t j)

theorem test_val (Q i j : Nat) : testDigit Q j (val Q i j) = flag Q i j := by
  funext t
  by_cases h : j = 7 <;> simp [testDigit,val,flag,agree,h]

def bySlot (Q b : Nat) : A K :=
  let s := b-1
  if s < 28*Q^2 then
    let jk := decodeRank (s/Q/Q)
    let a := testDigit Q jk.2 (s%Q)
    let c := testDigit Q jk.1 (s/Q%Q)
    implemented Q (enabled a c) (negative a c)
  else
    let v := s - 28*Q^2
    let a := testDigit Q (v/Q) (v%Q)
    implemented Q (enabled a a) (negative a a)

theorem unpack (Q u v : Nat) (hu : u < Q) :
    pack Q u v % Q = u ∧ pack Q u v / Q = v := by
  simp [pack,Nat.mod_eq_of_lt hu,Nat.add_mul_div_left _ _ (by omega : Q > 0), Nat.div_eq_of_lt hu]

theorem lookup_pair (Q i j k : Nat) (hq : 0 < Q) (hj : j < 8) (hk : k < j) :
    (bySlot Q (pairSlot Q i j k + 1) : A K) = pairRow Q i j k := by
  have bound := pack_lt (val_lt Q i k hq) (pack_lt (val_lt Q i j hq) (rank_lt j k hj hk))
  rw [show Q*(Q*28) = 28*Q^2 by grind] at bound
  simp only [bySlot,Nat.add_sub_cancel,pairSlot,bound,↓reduceIte,(unpack _ _ _ (val_lt Q i k hq)).1,
    (unpack _ _ _ (val_lt Q i k hq)).2,(unpack _ _ _ (val_lt Q i j hq)).1,
    (unpack _ _ _ (val_lt Q i j hq)).2,decodeRank_rank _ _ hj hk,test_val,pairRow]

theorem lookup_single (Q i j : Nat) (hq : 0 < Q) :
    (bySlot Q (singleSlot Q i j + 1) : A K) = pairRow Q i j j := by
  have bound : ¬ singleSlot Q i j < 28*Q^2 := by unfold singleSlot; omega
  simp only [bySlot,Nat.add_sub_cancel,bound,ite_false]
  simp only [singleSlot,Nat.add_sub_cancel_left,(unpack _ _ _ (val_lt Q i j hq)).1,
    (unpack _ _ _ (val_lt Q i j hq)).2,test_val,pairRow]

def source (Q i b : Nat) : A K :=
  sum (fun j => sum (fun k => deposit (pairSlot Q i j k) (4*T Q i) b) j) 8 +
  sum (fun j => deposit (singleSlot Q i j) (-(6*T Q i)) b) 8

theorem deposited (D V F : A K) (l b : Nat) (hit : b = l+1 → D = F) :
    sq D (deposit l V b) = deposit l (shared F V 1) b := by
  rw [shared_eq,mul_one]
  unfold deposit
  split
  next he => rw [hit he]
  simp only [sq,Rotation.ad_zero]

theorem emitted_batch (Q i b : Nat) (hq : 0 < Q) :
    sq (bySlot Q b : A K) (source Q i b) = emitted Q i b := by
  rw [source,Selectors.linear,family,family,emitted]
  congr 1
  · apply sum_congr
    intro j hj
    rw [family]
    apply sum_congr
    intro k hk
    apply deposited
    rintro rfl
    exact lookup_pair _ _ _ _ hq hj hk
  · apply sum_congr
    intro j _
    apply deposited
    rintro rfl
    exact lookup_single _ _ _ hq

def batch (Q n : Nat) (_copy b : Nat) : A K :=
  shared (bySlot Q b) (sum (fun i => source Q i b) n) 1

theorem batch_eq (Q n : Nat) (hq : 0 < Q) :
    (batch Q n : Nat → Nat → A K) = Outer.selected Q n := by
  funext a b
  simp only [batch,shared_eq,mul_one,family,emitted_batch _ _ _ hq,Outer.selected]

def coefficient (Q i b : Nat) : K :=
  sum (fun j => sum (fun k => deposit (pairSlot Q i j k) 4 b) j) 8 +
  sum (fun j => deposit (singleSlot Q i j) (-6) b) 8

theorem scaled_source (Q i b : Nat) :
    (source Q i b : A K) = scalar (coefficient Q i b) * T Q i := by
  let f : K → A K := fun v => scalar v * T Q i
  have z : f 0 = 0 := by
    change (0 : A K) * _ = _
    rw [zero_mul]
  have ad (a b : K) : f (a+b) = f a + f b := by
    apply point
    intro x t
    exact right_distrib _ _ _
  have dep (l : Nat) (v : K) : f (deposit l v b) = deposit l (f v) b := by
    unfold deposit
    split <;> first | rfl | exact z
  have neg6 : f (-6) = -(6*T Q i) := by
    apply point
    intro x t
    exact neg_mul (6 : K) _
  change _ = f (coefficient Q i b)
  have mp (g : Nat → K) (n : Nat) : f (sum g n) = sum (fun j => f (g j)) n := by
    induction n with
    | zero => exact z
    | succ n ih => rw [sum,sum,ad,ih]
  simp only [source,coefficient,ad,mp,dep,neg6]
  rfl

end OccupiedCube.Rows


namespace OccupiedCube.Copies
open Triangle Selectors Graph Graph.Op Lean.Grind.Semiring Lean.Grind.Ring
open Rows
variable {R : Type} [Lean.Grind.Ring R]

theorem distributed (A B : Nat → R) (n : Nat)
    (ha : ∀ i j, j ≠ i → A j * A i = A i * A j)
    (hb : ∀ i j, j ≠ i → A j * B i = B i * A j) :
    sq (sum A n) (sum B n) = sum (fun i => sq (A i) (B i)) n := by
  rw [family]
  apply sum_congr
  intro i hi
  let rest := fun j => if j = i then (0 : R) else A j
  have part (m : Nat) : sum A m = (if i < m then A i else 0) + sum rest m := by
    induction m with
    | zero => simp [sum,add_zero]
    | succ m ih =>
      rw [sum,sum,ih]
      by_cases h : m = i
      · subst m; simp only [rest,Nat.lt_irrefl,Nat.lt_succ_self,ite_true,ite_false]; grind
      · simp only [rest,h,ite_false,show i < m+1 ↔ i < m by omega,add_assoc]
  have eq : sum A n = A i + sum rest n := by simpa only [hi,↓reduceIte] using part n
  rw [eq]
  apply Selectors.discard
  · apply sum_comm
    intro j _
    unfold rest
    split
    · rw [zero_mul,mul_zero]
    exact ha _ _ (by assumption)
  · apply sum_comm
    intro j _
    unfold rest
    split
    · rw [zero_mul,mul_zero]
    exact hb _ _ (by assumption)

abbrev State := Parity.Word × (Nat → Parity.Word × Parity.Word)
abbrev Bank (K : Type) [Lean.Grind.Ring K] := Op K State

def view (i : Nat) (p : State) : Rows.State := (p.1,p.2 i)
def put (i : Nat) (p : State) (s : Rows.State) : State :=
  (s.1,fun j => if j = i then s.2 else p.2 j)
theorem put_view (i : Nat) (p : State) : put i p (view i p) = p := by
  unfold put view
  congr 1
  funext j
  split <;> grind
theorem view_put (i : Nat) (p : State) (s : Rows.State) : view i (put i p s) = s := by
  simp [put,view]
theorem put_put (i : Nat) (p : State) (a b : Rows.State) :
    put i (put i p a) b = put i p b := by
  unfold put
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

variable {K : Type} [Lean.Grind.Ring K]

def lift (i : Nat) (a : Rows.A K) : Bank K where
  app x p := a.app (fun s => x (put i p s)) (view i p)
  linear _ _ _ := a.linear _ _ _

theorem lift_mul (i : Nat) (a b : Rows.A K) :
    lift i (a*b) = lift i a * lift i b := by
  apply point
  intro x p
  simp only [mul_apply,lift,put_put,view_put]
theorem lift_add (i : Nat) (a b : Rows.A K) :
    lift i (a+b) = lift i a + lift i b := rfl
theorem lift_neg (i : Nat) (a : Rows.A K) :
    lift i (-a) = -lift i a := rfl
theorem lift_zero (i : Nat) : lift i (0 : Rows.A K) = 0 := by
  apply point
  intro x p
  simp only [lift,zero_apply]
theorem lift_one (i : Nat) : lift i (1 : Rows.A K) = 1 := by
  apply point
  intro x p
  simp only [lift,one_apply,put_view]
theorem lift_sum (i : Nat) (a : Nat → Rows.A K) (n : Nat) :
    lift i (sum a n) = sum (fun j => lift i (a j)) n := by
  induction n with
  | zero => exact lift_zero _
  | succ n ih => rw [sum,sum,lift_add,ih]
theorem lift_sq (i : Nat) (a b : Rows.A K) :
    lift i (sq a b) = sq (lift i a) (lift i b) := by
  simp only [sq,ad,sub_eq_add_neg,lift_mul,lift_add,lift_neg]

def xorOp (e : Parity.Word × Parity.Word → Parity.Word)
    (g : Parity.Word × Parity.Word → Parity.Word × Parity.Word) : Rows.A K :=
  Rows.pull (fun p => (fun j => xor (p.1 j) (e p.2 j),g p.2))

theorem other (i j : Nat) (ne : i ≠ j)
    (e f : Parity.Word × Parity.Word → Parity.Word)
    (g h : Parity.Word × Parity.Word → Parity.Word × Parity.Word) :
    lift i (xorOp e g : Rows.A K) * lift j (xorOp f h) =
    lift j (xorOp f h) * lift i (xorOp e g) := by
  apply point
  intro x p
  simp only [mul_apply,lift,xorOp,Rows.pull,put,view,ne,Ne.symm ne,ite_false]
  congr 1
  apply Prod.ext
  · funext d
    simp only
    cases p.1 d <;> cases e (p.2 i) d <;> cases f (p.2 j) d <;> rfl
  · funext d
    simp only
    split <;> split <;> first | rfl | grind

abbrev Local := Parity.Word × Parity.Word

inductive Built : Rows.A K → Prop
  | atom (e : Local → Parity.Word) (g : Local → Local) : Built (xorOp e g)
  | zero : Built 0
  | add {a b : Rows.A K} : Built a → Built b → Built (a+b)
  | neg {a : Rows.A K} : Built a → Built (-a)

theorem closure (i : Nat) (a : Rows.A K) (ha : Built a) (b : Bank K)
    (hc : ∀ e g, lift i (xorOp e g) * b = b * lift i (xorOp e g)) :
    lift i a * b = b * lift i a := by
  induction ha with
  | atom e g => exact hc _ _
  | zero => rw [lift_zero,zero_mul,mul_zero]
  | add _ _ h1 h2 => rw [lift_add,left_distrib,right_distrib,h1,h2]
  | neg _ h => rw [lift_neg,neg_mul,mul_neg,h]

theorem commute (i j : Nat) (ne : i ≠ j) (a b : Rows.A K) (ha : Built a) (hb : Built b) :
    lift i a * lift j b = lift j b * lift i a := by
  apply closure _ _ ha
  intro e g
  symm
  apply closure _ _ hb
  exact fun f h => other j i ne.symm f e h g

theorem built_sum (a : Nat → Rows.A K) (n : Nat) (h : ∀ i, Built (a i)) : Built (sum a n) := by
  induction n with
  | zero => exact Built.zero
  | succ n ih => exact Built.add ih (h _)

theorem plainXor (g : Local → Local) :
    Built (Rows.pull (fun s => (s.1,g s.2)) : Rows.A K) := by
  have eq : (Rows.pull (fun s => (s.1,g s.2)) : Rows.A K) = xorOp (fun _ _ => false) g := by
    apply point
    intro x s
    simp only [Rows.pull,xorOp,Bool.xor_false]
  rw [eq]
  exact Built.atom _ _

theorem built_bySlot (Q b : Nat) : Built (bySlot Q b : Rows.A K) := by
  have each (a c : Parity.Word) : Built (implemented Q a c : Rows.A K) := by
    rw [implemented_eq]
    apply built_sum
    intro t
    have hr : Built (R Q t : Rows.A K) :=
      Built.atom (fun s j => mark Q t j s.1) (fun s => (s.1,Parity.toggle s.2 t))
    have hp : Built (Rows.pull (pureFlip t) : Rows.A K) :=
      plainXor (fun s => (s.1,Parity.toggle s.2 t))
    unfold rowTerm signedRow
    split <;> split <;> first | assumption | exact Built.neg hr | exact Built.neg hp
  simp only [bySlot]
  split <;> exact each _ _

theorem built_source (Q i b : Nat) : Built (source Q i b : Rows.A K) := by
  have ht : Built (T Q i : Rows.A K) :=
    plainXor (fun s => (Geometry.change s.1 (label Q i),s.2))
  have dp (a : Nat) (v : Rows.A K) (h : Built v) : Built (deposit a v b) := by
    unfold deposit
    split
    · exact h
    · exact Built.zero
  have h2 : Built (T Q i + T Q i : Rows.A K) := Built.add ht ht
  have h4 : Built (4*T Q i : Rows.A K) := by
    rw [show (4*T Q i : Rows.A K) = T Q i + T Q i + (T Q i + T Q i) by grind]
    exact Built.add h2 h2
  have h6 : Built (-(6*T Q i) : Rows.A K) := by
    rw [show (6*T Q i : Rows.A K) = 4*T Q i + (T Q i + T Q i) by grind]
    exact Built.neg (Built.add h4 h2)
  exact Built.add (built_sum _ _ (fun _ => built_sum _ _ (fun _ => dp _ _ h4)))
    (built_sum _ _ (fun _ => dp _ _ h6))

def first (Q : Nat) (p : Chart) (i : Nat) : Bank K :=
  lift i (bySlot Q (Collector.atCell p i).1)
def second (Q n : Nat) (p : Chart) (i : Nat) : Bank K :=
  lift i (Collector.signed (Collector.atCell p i).2
    (sum (fun j => source Q j (Collector.atCell p i).1) n))
def simultaneous (Q n : Nat) (p : Chart) : Bank K :=
  shared (sum (first Q p) (slots Q+1)) (sum (second Q n p) (slots Q+1)) 1
def localTable (Q n i b : Nat) : Bank K := lift i (batch Q n i b)

theorem inner (Q n : Nat) (p : Chart) :
    (simultaneous Q n p : Bank K) = sum (Outer.slot (localTable Q n) p) (slots Q+1) := by
  have hA (i j : Nat) (h : j ≠ i) :
      (first Q p j : Bank K) * first Q p i = first Q p i * first Q p j :=
    commute _ _ h _ _ (built_bySlot _ _) (built_bySlot _ _)
  have hB (i j : Nat) (h : j ≠ i) :
      (first Q p j : Bank K) * second Q n p i = second Q n p i * first Q p j := by
    unfold first second
    apply commute _ _ h _ _ (built_bySlot _ _)
    unfold Collector.signed
    split
    · exact built_sum _ _ (fun _ => built_source _ _ _)
    · exact Built.neg (built_sum _ _ (fun _ => built_source _ _ _))
  rw [simultaneous,shared_eq,mul_one,distributed _ _ _ hA hB]
  apply sum_congr
  intro i _
  simp only [first,second,Outer.slot,localTable,batch,shared_eq,mul_one,← lift_sq]
  unfold Collector.signed
  split
  · rfl
  have eq (a b : Rows.A K) : sq a (-b) = -sq a b := by unfold sq ad; grind
  rw [eq,lift_neg]

def diagonal (Q n : Nat) : Outer.A (Bank K) :=
  ⟨fun x p => simultaneous Q n p.1*x p,fun _ _ _ => left_distrib ..⟩

theorem diagonal_eq (Q n : Nat) :
    (diagonal Q n : Outer.A (Bank K)) = Outer.diag (localTable Q n) (slots Q) := by
  apply point
  intro x p
  simp only [diagonal,Outer.diag,inner]

theorem local_eq (Q n i b : Nat) (hq : 0 < Q) :
    (localTable Q n i b : Bank K) = lift i (sum (fun j => branch Q j b) n) := by
  rw [localTable,batch_eq Q n hq,Outer.selected]
  simp only [emitted_eq]

def flipData (j : Nat) (p : State) : State := (Parity.toggle p.1 j,p.2)
def target (n : Nat) : Bank K := sum (fun j => ⟨fun x p => x (flipData j p),fun _ _ _ => rfl⟩) n

theorem lift_bare (i n : Nat) : lift i (bare n : Rows.A K) = target n := by
  rw [bare,lift_sum,target]
  apply sum_congr
  intro j _
  apply point
  intro x p
  simp only [lift,X,Rows.pull]
  apply congrArg x
  unfold put view datum flipData
  congr 1
  funext t
  by_cases h : t = i <;> simp [h]

end OccupiedCube.Copies


namespace OccupiedCube.Copies
open Triangle Selectors Graph Graph.Op Lean.Grind.Semiring Lean.Grind.Ring
open Rows Parity
variable {K : Type} [Lean.Grind.Ring K]

def settings (Q b : Nat) : Word × Word :=
  let s := b-1
  if s < 28*Q^2 then
    let jk := decodeRank (s/Q/Q)
    let a := testDigit Q jk.2 (s%Q)
    let c := testDigit Q jk.1 (s/Q%Q)
    (enabled a c,negative a c)
  else
    let v := s - 28*Q^2
    let a := testDigit Q (v/Q) (v%Q)
    (enabled a a,negative a a)

def pin (Q b : Nat) : Rows.A K :=
  Rows.pull (xorRows Q (settings Q b).1) * phase (settings Q b).2 (Q^7)

theorem mask_eq (a : Word) (s r : Rows.State) (h : s.2.2 = r.2.2) (n : Nat) :
    signMask a s n = signMask a r n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [signMask,signMask,h,ih]

theorem pin_swap (Q b : Nat) :
    (pin Q b : Rows.A K) = phase (settings Q b).2 (Q^7) * Rows.pull (xorRows Q (settings Q b).1) := by
  apply point
  intro x s
  simp only [pin,mul_apply,phase,Rows.pull,mask_eq _ (xorRows _ _ s) s rfl]

theorem pin_pair (Q b : Nat) :
    (pin Q b : Rows.A K) * pureCube (Q^7) * pin Q b = bySlot Q b := by
  have e : (bySlot Q b : Rows.A K) = implemented Q (settings Q b).1 (settings Q b).2 := by
    simp only [bySlot,settings]
    split <;> rfl
  rw [e, show (pin Q b : Rows.A K) * pureCube (Q^7) =
        (Rows.pull (xorRows Q (settings Q b).1) * phase (settings Q b).2 (Q^7)) * pureCube (Q^7)
        from rfl,pin_swap]
  simp only [implemented,mul_assoc]

theorem pin_inv (Q b : Nat) : (pin Q b : Rows.A K)*pin Q b = 1 := by
  have e (s : Rows.State) (a : Word) : xorRows Q a (xorRows Q a s) = s := by
    simp [xorRows]
  apply point
  intro x s
  simp only [pin,mul_apply,phase,Rows.pull,e,one_apply,mask_eq _ (xorRows _ _ s) s rfl]
  split <;> grind

theorem phase_other (i j : Nat) (ne : i ≠ j) (a : Rows.A K) (ha : Built a) (d : Word) (n : Nat) :
    lift i a * lift j (phase d n) = lift j (phase d n) * lift i a := by
  apply closure _ _ ha
  intro e g
  apply point
  intro x p
  simp only [lift,mul_apply,xorOp,Rows.pull,phase,put_view]
  have eq : view j (put i p ((fun k => xor ((view i p).1 k) (e (view i p).2 k)),g (view i p).2))
      |>.2.2 = (view j p).2.2 := by simp [view,put,Ne.symm ne]
  rw [mask_eq _ _ _ eq]

theorem pin_comm (Q b i j : Nat) (ne : i ≠ j) (a : Rows.A K) (ha : Built a) :
    lift i a * lift j (pin Q b) = lift j (pin Q b) * lift i a := by
  have hp : Built (Rows.pull (xorRows Q (settings Q b).1) : Rows.A K) :=
    Built.atom (fun s t => (settings Q b).1 (home Q t) && s.2 (home Q t) &&
      Geometry.parity s.1 (label Q t)) id
  rw [pin,lift_mul,← mul_assoc,commute _ _ ne _ _ ha hp,mul_assoc,phase_other _ _ ne _ ha,mul_assoc]

def switch (Q : Nat) (p : Chart) (i : Nat) : Bank K :=
  lift i (pin Q (Collector.atCell p i).1)

def forward (f : Nat → Bank K) : Nat → Bank K
  | 0 => 1
  | n+1 => f n * forward f n
def reverse (f : Nat → Bank K) : Nat → Bank K
  | 0 => 1
  | n+1 => reverse f n * f n

theorem invisible (Q : Nat) (p : Chart) (i n : Nat) (hn : n ≤ i) (a : Rows.A K)
    (ha : Built a) :
    forward (switch Q p) n * lift i a * reverse (switch Q p) n = lift i a := by
  induction n with
  | zero => rw [forward,reverse,one_mul,mul_one]
  | succ n ih =>
    have assoc (x y z w : Bank K) : x*y*z*(w*x) = x*(y*z*w)*x := by simp only [mul_assoc]
    rw [forward,reverse,assoc,
      ih (by omega),switch,← pin_comm _ _ _ _ (by omega) _ ha,mul_assoc,
      ← lift_mul,pin_inv,lift_one,mul_one]

def rowBank (Q n : Nat) : Bank K := sum (fun i => lift i (pureCube (Q^7))) n

theorem globalFirst (Q : Nat) (p : Chart) (n : Nat) :
    forward (switch Q p) n * (rowBank Q n : Bank K) * reverse (switch Q p) n =
    sum (first Q p) n := by
  induction n with
  | zero => simp [rowBank,sum,mul_zero,zero_mul]
  | succ n ih =>
    rw [forward,reverse,rowBank,sum,← rowBank,sum,left_distrib,right_distrib]
    have e : Built (pureCube (Q^7) : Rows.A K) :=
      built_sum _ _ (fun t => plainXor (fun s => (s.1,Parity.toggle s.2 t)))
    have eq (x : Bank K) :
        switch Q p n * forward (switch Q p) n * x * (reverse (switch Q p) n * switch Q p n) =
        switch Q p n * (forward (switch Q p) n * x * reverse (switch Q p) n) * switch Q p n := by
      simp only [mul_assoc]
    rw [eq,eq (lift n _),ih,invisible _ _ _ _ (Nat.le_refl _) _ e]
    have co : sum (first Q p) n * (switch Q p n : Bank K) = switch Q p n * sum (first Q p) n := by
      apply sum_comm
      intro i hi
      exact pin_comm _ _ _ _ (by omega) _ (built_bySlot _ _)
    rw [← co,mul_assoc, switch,← lift_mul,pin_inv,lift_one,mul_one,
      ← lift_mul,← lift_mul,pin_pair]
    rfl




def single (a : Bank K) : Prop :=
  ∀ p, ∃ y, ∃ d : K, ∀ x, a.app x p = d * x y

theorem single_one : single (1 : Bank K) := by
  intro p
  exact ⟨p,1,fun _ => rfl⟩
theorem single_product {a b : Bank K} (ha : single a) (hb : single b) : single (a*b) := by
  intro p
  obtain ⟨y,d,e⟩ := ha p
  obtain ⟨z,r,g⟩ := hb y
  refine ⟨z,d*r,?_⟩
  intro x
  rw [mul_apply,e,g,mul_assoc]

theorem single_switch (Q : Nat) (p : Chart) (i : Nat) : single (switch Q p i : Bank K) := by
  intro s
  let b := (Collector.atCell p i).1
  let y := xorRows Q (settings Q b).1 (view i s)
  refine ⟨put i s y,if signMask (settings Q b).2 y (Q^7) then -1 else 1,?_⟩
  intro x
  change (if signMask (settings Q b).2 y (Q^7) then -x (put i s y) else x (put i s y)) = _
  split <;> grind

theorem both_single (Q : Nat) (p : Chart) (n : Nat) :
    single (forward (switch Q p) n : Bank K) ∧ single (reverse (switch Q p) n : Bank K) := by
  induction n with
  | zero => exact ⟨single_one,single_one⟩
  | succ n ih =>
    exact ⟨single_product (single_switch _ _ _) ih.1,single_product ih.2 (single_switch _ _ _)⟩

end OccupiedCube.Copies


namespace OccupiedCube.Copies
open Geometry Triangle Selectors Graph Graph.Op Lean.Grind.Semiring Lean.Grind.Ring
open Parity
attribute [local instance] Lean.Grind.Ring.intCast

def flat (m : Nat) (p : State) (j : Nat) : Bool := (p.2 (j/m)).1 (j%m)
def fill (m : Nat) (p : State) (y : Word) : State :=
  (p.1, fun i => ((fun j => if j < m then y (pack m j i) else (p.2 i).1 j),(p.2 i).2))

theorem filled (m : Nat) (p : State) : fill m p (flat m p) = p := by
  unfold fill
  congr 1
  funext i
  apply Prod.ext
  · funext j
    simp only [flat]
    split
    next h => simp only [(Rows.unpack m j i h).1,(Rows.unpack m j i h).2]
    · rfl
  · rfl

def edit (p : State) (i : Nat) (s : List Nat) : State :=
  (p.1,fun t => (if t = i then change (p.2 t).1 s else (p.2 t).1,(p.2 t).2))

theorem changes (m : Nat) (p : State) (y : Word) (i : Nat) (s : List Nat)
    (h : ∀ j ∈ s, j < m) :
    fill m p (change y (s.map (fun j => pack m j i))) = edit (fill m p y) i s := by
  unfold fill edit
  congr 1
  funext t
  apply Prod.ext
  · funext j
    simp only
    by_cases ht : t = i
    · subst t
      simp only [ite_true]
      by_cases hj : j < m
      · simp only [hj,ite_true]
        have aux (s : List Nat) (hs : ∀ k ∈ s, k < m) (x z : Word)
            (same : ∀ k, k < m → x (pack m k i) = z k) :
            change x (s.map (fun k => pack m k i)) (pack m j i) = change z s j := by
          induction s generalizing x z with
          | nil => exact same j hj
          | cons k s ih =>
            have hk := hs k (by simp)
            rw [List.map_cons,change,change]
            apply ih (fun l hl => hs l (by simp [hl]))
            intro l hl
            simp [toggle,pack_eq hl hk,same l hl]
        exact aux s h y _ (by intro k hk; simp [hk])
      · have hn : j ∉ s := fun he => hj (h j he)
        rw [changed_other _ _ _ hn]
        simp [hj]
    · simp only [ht,ite_false]
      by_cases hj : j < m
      · simp only [hj,ite_true]
        apply changed_other
        intro bad
        obtain ⟨k,hk,he⟩ := List.mem_map.mp bad
        exact ht ((pack_eq (h k hk) hj).mp he).2.symm
      · simp [hj]
  · rfl

def width (Q m : Nat) := 35*m*Q^3
theorem shiftNames (Q m i j : Nat) :
    names Q (pack m (j/Q^7) i) (Rows.home Q j) =
      (Rows.label Q j).map (fun t => pack (width Q m) t i) := by
  have aux (b : Nat) (ts : List Triple) :
      sequence Q (Rows.home Q j) (b+35*m*i) ts =
      (sequence Q (Rows.home Q j) b ts).map (fun t => pack (width Q m) t i) := by
    induction ts generalizing b with
    | nil => rfl
    | cons t ts ih =>
      rw [sequence,sequence,List.map_cons,show b+35*m*i+1=b+1+35*m*i by omega,ih]
      congr 1
      unfold pack width
      grind
  unfold Rows.label names
  rw [show 35*pack m (j/Q^7) i = 35*(j/Q^7)+35*m*i by unfold pack; grind,aux]

variable {K : Type} [Lean.Grind.Ring K]
theorem shiftSum (a : Nat → K) (r m : Nat) :
    sum a (r+m) = sum a r + sum (fun j => a (r+j)) m := by
  induction m with
  | zero => simp [sum,add_zero]
  | succ m ih => rw [← Nat.add_assoc,sum,ih,add_assoc,sum.eq_2 _ m]

theorem rect (a : Nat → K) (m n : Nat) :
    sum a (m*n) = sum (fun i => sum (fun j => a (pack n j i)) n) m := by
  induction m with
  | zero => rw [Nat.zero_mul,sum,sum]
  | succ m ih =>
    rw [Nat.succ_mul,shiftSum,ih,sum.eq_2 _ m]
    simp only [pack,Nat.mul_comm n m,Nat.add_comm (m*n)]

theorem eval_sum (f : Nat → Bank K) (n : Nat) (x : State → K) (p : State) :
    (sum f n).app x p = sum (fun i => (f i).app x p) n := by
  induction n with
  | zero => exact zero_apply _ _
  | succ n ih => rw [sum,sum,add_apply,ih]

def quot (Q m n j : Nat) := pack m ((j%n)/Q^7) (j/n)
def liftFlat (d : Nat) (a : Physical.A K) : Bank K :=
  ⟨fun x p => a.app (fun y => x (fill d p y)) (flat d p), fun _ _ _ => a.linear _ _ _⟩
def evaluate (Q m n H : Nat) (u : K) (w : Nat → Nat → K) : Bank K :=
  let a := Physical.eval35 (35*(m*H)*Q^3) u
    (Rotation.bank Physical.Z (fun j => scalar (w (j/n) (j%n)))
      (Physical.support Q (quot Q m n) (fun j => Rows.home Q (j%n))) (H*n))
  let d := width Q m
  liftFlat d a

theorem all_helpers (Q m n H : Nat) (hq : 0 < Q) (hn : 0 < n)
    (hm : ∀ i, i < n → i/Q^7 < m) (c u : K) (hc : c+c = 1)
    (hu : u * Int.cast (2^35 * factorial 35) = 1) (w : Nat → Nat → K) :
    evaluate Q m n H u w =
    sum (fun i => sum (fun j => lift i (scalar (w i j) * Rows.T Q j)) n) H := by
  apply point
  intro x p
  have bound (j : Nat) (hj : j < H*n) : quot Q m n j < m*H :=
    pack_lt (hm _ (Nat.mod_lt _ hn)) ((Nat.div_lt_iff_lt_mul hn).mpr hj)
  refine Eq.trans (Physical.realized Q (m*H) (H*n) (quot Q m n) (fun j => Rows.home Q (j%n))
    (fun j => w (j/n) (j%n)) hq bound c u hc hu (fun y => x (fill (width Q m) p y))
    (flat (width Q m) p)) ?_
  rw [rect,eval_sum]
  apply sum_congr
  intro i _
  rw [eval_sum]
  apply sum_congr
  intro j hj
  simp only [quot,(Rows.unpack _ _ i hj).1,(Rows.unpack _ _ i hj).2,shiftNames]
  rw [changes (width Q m) p (flat (width Q m) p) i (Rows.label Q j) (fun _ h => names_lt hq (hm j hj) h),filled]
  simp only [lift,mul_apply,scalar_apply,Rows.T,Rows.pull]
  congr 2
  unfold edit put view Rows.helper
  congr 1
  funext t
  by_cases he : t = i <;> simp [he]


def weights (Q : Nat) (p : Chart) (i j : Nat) : K :=
  Collector.signed (Collector.atCell p i).2 (Rows.coefficient Q j (Collector.atCell p i).1)

theorem globalSecond (Q m n : Nat) (hq : 0 < Q) (hn : 0 < n)
    (hm : ∀ i, i < n → i/Q^7 < m) (c u : K) (hc : c+c = 1)
    (hu : u * Int.cast (2^35 * factorial 35) = 1) (p : Chart) :
    evaluate Q m n (Rows.slots Q+1) u (weights Q p) =
    sum (second Q n p) (Rows.slots Q+1) := by
  rw [all_helpers _ _ _ _ hq hn hm c u hc hu]
  apply sum_congr
  intro i _
  unfold second weights Collector.signed
  have hn' (v : K) : (scalar (-v) : Rows.A K) = -scalar v := by
    apply point
    intro x t
    exact neg_mul v _
  split
  · simp only [Rows.scaled_source,lift_sum]
  · simp only [Rows.scaled_source,lift_neg,lift_sum,hn',neg_mul,
      sum_map (fun a : Bank K => -a) (by grind) (by intros; grind)]

def unique (f i _ : Nat) : K := if f = i then 1 else 0

theorem globalPlain (Q m n H f : Nat) (hq : 0 < Q) (hn : 0 < n) (hf : f < H)
    (hm : ∀ i, i < n → i/Q^7 < m) (c u : K) (hc : c+c = 1)
    (hu : u * Int.cast (2^35 * factorial 35) = 1) :
    evaluate Q m n H u (unique f) = lift f (Rows.plain Q n) := by
  rw [all_helpers _ _ _ _ hq hn hm c u hc hu]
  apply Eq.trans _ (Rows.delta H f hf _)
  apply sum_congr
  intro i _
  unfold unique
  by_cases h : f = i
  · subst i
    simp only [ite_true,Rows.plain,lift_sum]
    apply sum_congr
    intro j _
    change lift f ((1 : Rows.A K)*Rows.T Q j) = _
    rw [one_mul]
  · simp only [h,ite_false]
    apply Eq.trans _ (sum_zeros n)
    apply sum_congr
    intro j _
    change lift i ((0 : Rows.A K)*Rows.T Q j) = _
    rw [zero_mul,lift_zero]

end OccupiedCube.Copies




namespace OccupiedCube.Price

def grade (n : Nat) := n.log2/11
def Q (n : Nat) := 2^grade n
def u (n : Nat) := 2^(22+9*grade n)
def m (n : Nat) := 32*Q n^2
def F (n : Nat) := max 1 (n.log2 + 1 - 128)
def vol (n : Nat) := F n ^ 42
def capacity (n : Nat) := 2^11 * Q n^4
def helpers (n : Nat) := 35*capacity n*Q n^3
def bits (n : Nat) := m n * ((m n-1) + (6+2*grade n) + Q n^7 + helpers n)

theorem qpos (n : Nat) : 0 < Q n := Nat.pow_pos (by decide)
theorem upos (n : Nat) : 0 < u n := Nat.pow_pos (by decide)
theorem small (n : Nat) (h : grade n < 12) : n < 2^132 :=
  Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by unfold grade at h; omega))

theorem quotients (n : Nat) : n < capacity n * Q n^7 := by
  rw [capacity, Nat.mul_assoc, ← Nat.pow_add,Q,← Nat.pow_mul,← Nat.pow_add]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold grade; omega))

theorem named (n j : Nat) (hj : j < n) : j/Q n^7 < capacity n :=
  (Nat.div_lt_iff_lt_mul (Nat.pow_pos (qpos n))).mpr (Nat.lt_trans hj (quotients n))

theorem room (n : Nat) (h : 12 ≤ grade n) : 4*u n ≤ Q n^11 ∧ Q n^11 ≤ n := by
  have hn : n ≠ 0 := by
    intro hz
    subst n
    exact (by decide : ¬ 12 ≤ grade 0) h
  rw [u,Q,← Nat.pow_mul,show 4 = 2^2 from rfl,← Nat.pow_add]
  exact ⟨Nat.pow_le_pow_right (by decide) (by omega),
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold grade; omega)) (Nat.log2_self_le hn)⟩

theorem decrease (n : Nat) (h : 12 ≤ grade n) : u n < n := by
  obtain ⟨a,b⟩ := room n h
  have := upos n
  omega

theorem slots (n : Nat) (h : 12 ≤ grade n) : 6+2*grade n ≤ Q n^2 := by
  have aux (a : Nat) (ha : 12 ≤ a) : 6+2*a ≤ (2^a)^2 := by
    induction a with
    | zero => omega
    | succ a ih =>
      by_cases e : a = 11
      · subst a; decide
      specialize ih (by omega)
      rw [Nat.pow_succ 2 a,Nat.mul_pow]
      omega
  exact aux _ h

theorem fits (n : Nat) (h : 12 ≤ grade n) : bits n < u n := by
  have p : Q n^2 ≤ Q n^7 := Nat.pow_le_pow_right (qpos n) (by decide)
  have hg := slots n h
  have lh : helpers n = 35*2^11*Q n^7 := by
    rw [helpers,capacity,← Nat.mul_assoc, Nat.mul_assoc (35*2^11),← Nat.pow_add]
  have inner : m n-1+(6+2*grade n)+Q n^7+helpers n ≤ (34+35*2^11)*Q n^7 := by
    rw [lh,m,Nat.add_mul]
    omega
  calc
    _ ≤ m n*((34+35*2^11)*Q n^7) := Nat.mul_le_mul_left _ inner
    _ = (32*(34+35*2^11))*Q n^9 := by
      rw [m,show Q n^9 = Q n^2 * Q n^7 from Nat.pow_add (Q n) 2 7]
      ac_rfl
    _ < 2^22*Q n^9 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (qpos n))
    _ = u n := by rw [u,Nat.pow_add,Nat.mul_comm 9,Nat.pow_mul]; rfl

theorem log_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · subst a; exact Nat.zero_le _
  by_cases e : a.log2 ≤ b.log2
  · exact e
  have p : 2^(b.log2+1) ≤ 2^a.log2 := Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.log2_self_le ha
  have := Nat.lt_log2_self (n := b)
  omega

theorem vol_mono {a b : Nat} (h : a ≤ b) : vol a ≤ vol b := by
  apply Nat.pow_le_pow_left
  unfold F
  have := log_mono h
  omega

theorem vol_pos (n : Nat) : 1 ≤ vol n := Nat.pow_pos (by unfold F; omega)

theorem ratio (n : Nat) (h : 12 ≤ grade n) : 11*F (u n) ≤ 9*F n := by
  unfold F u
  rw [Nat.log2_two_pow]
  unfold grade at *
  omega

theorem contraction (n : Nat) (h : 12 ≤ grade n) :
    25*3946*vol (u n) ≤ 24*vol n := by
  apply Nat.le_of_mul_le_mul_left (c := 11^42) _ (by decide)
  calc
    _ = (25*3946)*(11*F (u n))^42 := by rw [Nat.mul_pow,vol]; rw [Nat.mul_left_comm]
    _ ≤ (25*3946)*(9*F n)^42 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ratio n h) 42)
    _ = (25*3946*9^42)*vol n := by rw [Nat.mul_pow,vol,Nat.mul_assoc (25*3946)]
    _ ≤ (24*11^42)*vol n := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [Nat.mul_comm 24,Nat.mul_assoc]

def square (a b : Nat) := 4*a+3*b
def node (control row helper plain : Nat) :=
  6*square control (square row (70*helper)) + 70*plain

theorem budget (x : Nat) : node x x x x = 3946*x := by unfold node square; omega
theorem monotone {a b c d x : Nat} (h1 : a ≤ x) (h2 : b ≤ x) (h3 : c ≤ x) (h4 : d ≤ x) :
    node a b c d ≤ 3946*x := by unfold node square; omega

def controlSize (n : Nat) := m n*(m n-1)
def rowSize (n : Nat) := m n*Q n^7
def helperSize (n : Nat) := m n*helpers n

theorem sizes (n : Nat) (h : 12 ≤ grade n) :
    controlSize n ≤ u n ∧ rowSize n ≤ u n ∧ helperSize n ≤ u n := by
  have e := fits n h
  simp only [bits,Nat.mul_add] at e
  unfold controlSize rowSize helperSize
  omega



def price (over n : Nat) : Nat :=
  if h : 12 ≤ grade n then
    over + node (price over (controlSize n)) (price over (rowSize n))
      (price over (helperSize n)) (price over (helperSize n))
  else n+1
termination_by n
decreasing_by
  all_goals
    obtain ⟨h1,h2,h3⟩ := sizes n h
    have := decrease n h
    omega

def constant (over : Nat) := 25*over + 2^132

theorem bound (over n : Nat) : price over n ≤ constant over * vol n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [price]
    split
    next h =>
      obtain ⟨h1,h2,h3⟩ := sizes n h
      have sm (a : Nat) (ha : a ≤ u n) : price over a ≤ constant over * vol (u n) :=
        Nat.le_trans (ih a (Nat.lt_of_le_of_lt ha (decrease n h)))
          (Nat.mul_le_mul_left _ (vol_mono ha))
      have children := monotone (sm _ h1) (sm _ h2) (sm _ h3) (sm _ h3)
      have factor := Nat.mul_le_mul_left (constant over) (contraction n h)
      rw [Nat.mul_left_comm (constant over), Nat.mul_left_comm (constant over) 24] at factor
      have cover : 25*over ≤ constant over * vol n := by
        have e := Nat.mul_le_mul_left (constant over) (vol_pos n)
        rw [Nat.mul_one] at e
        exact Nat.le_trans (Nat.le_add_right _ _) e
      omega
    next h =>
      have e := Nat.mul_le_mul_left (constant over) (vol_pos n)
      rw [Nat.mul_one] at e
      exact Nat.le_trans (Nat.le_trans (small n (by omega)) (Nat.le_add_left _ _)) e

def root (over n : Nat) := 2*price over (n/2) + n%2

theorem root_bound (over n : Nat) : root over n ≤ (2*constant over + 1) * vol n := by
  have a := Nat.le_trans (bound over (n/2))
    (Nat.mul_le_mul_left _ (vol_mono (show n/2 ≤ n by omega)))
  have b := vol_pos n
  rw [root,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
  omega

end OccupiedCube.Price


namespace OccupiedCube.Copies
open Triangle Selectors Graph Graph.Op Lean.Grind.Semiring Lean.Grind.Ring
attribute [local instance] Lean.Grind.Ring.intCast
variable {K : Type} [Lean.Grind.Ring K]

def firstPass (Q : Nat) (p : Chart) : Bank K :=
  let H := Rows.slots Q + 1
  forward (switch Q p) H * rowBank Q H * reverse (switch Q p) H

def slotSquare (Q m n : Nat) (u : K) (p : Chart) : Bank K :=
  shared (firstPass Q p) (evaluate Q m n (Rows.slots Q+1) u (weights Q p)) 1

def slotsOp (Q m n : Nat) (u : K) : Outer.A (Bank K) :=
  ⟨fun x p => slotSquare Q m n u p.1*x p, fun _ _ _ => left_distrib ..⟩

theorem slotsEq (Q m n : Nat) (hq : 0 < Q) (hn : 0 < n)
    (hm : ∀ i, i < n → i/Q^7 < m) (c u : K) (hc : c+c = 1)
    (hu : u * Int.cast (2^35 * factorial 35) = 1) :
    slotsOp Q m n u = diagonal Q n := by
  apply point
  intro x p
  simp only [slotsOp,slotSquare,firstPass,globalFirst,globalSecond _ _ _ hq hn hm c u hc hu,
    diagonal,simultaneous]

end OccupiedCube.Copies


namespace OccupiedCube.Outer
open Triangle Graph Graph.Op Collector
variable {R : Type} [Lean.Grind.Ring R]

def twist (k : Nat) (s : State) : State :=
  ((s.1.1.mapIdx (fun j a => (a.1 ^^^ mask s.2 j k,a.2)),s.1.2),s.2)
def update (i b : Nat) (s : State) : State := (s.1,Collector.flip s.2 i b)

theorem twist_update (k i b : Nat) (hb : 0 < b) (h : b ≤ k) (s : State) :
    twist k (update i b (twist k s)) = (pulse s.1 i b,Collector.flip s.2 i b) := by
  simp only [twist,update,pulse,edit,Prod.mk.injEq,and_true]
  apply List.ext_getElem
  · simp
  intro j hj _
  have hj' : j < s.1.1.length := by simpa using hj
  simp only [List.getElem_mapIdx,List.getElem_set,Nat.xor_assoc,mask_change _ _ _ _ _ hb]
  by_cases he : i = j
  · subst j
    simp [List.getElem?_eq_getElem hj',h]
  · simp [he]

def perm (k : Nat) : A R := ⟨fun x s => x (twist k s),fun _ _ _ => rfl⟩
def aux (i b : Nat) : A R := ⟨fun x s => x (update i b s),fun _ _ _ => rfl⟩
def control (k : Nat) : A R := sum (fun i => sum (fun b => aux i (b+1)) k) (k+1)
def controlPass (k : Nat) : A R := perm k * control k * perm k

theorem control_eq (k : Nat) : (controlPass k : A R) = moves k := by
  simp only [controlPass,control,moves,← sum_left,← sum_right]
  apply sum_congr
  intro i _
  apply sum_congr
  intro b hb
  apply point
  intro x s
  exact congrArg x (twist_update k i (b+1) (by omega) hb s)

end OccupiedCube.Outer


namespace OccupiedCube.Outer
open Triangle Selectors Graph Graph.Op Collector
open Lean.Grind.Semiring Lean.Grind.Ring
variable {R : Type} [Lean.Grind.Ring R]

def localD (W : Nat → Nat → R) (i : Nat) : A R :=
  ⟨fun x p => slot W p.1 i * x p, fun _ _ _ => left_distrib ..⟩


theorem distribute (W : Nat → Nat → R) (k : Nat) :
    outer W k = sum (fun i => sum (fun b => sum (fun c =>
      term (edge i (b+1)) (localD W i) (edge i (c+1))) k) k) (k+1) := by
  let L := fun i => sum (fun b => edge i (b+1) : Nat → A R) k
  have aa (i j : Nat) (h : j ≠ i) : L j * L i = L i * L j := by
    apply Rows.sum_comm
    intro b _
    symm
    apply Rows.sum_comm
    intro c _
    apply point
    intro x p
    simp only [mul_apply,edge,pulse_comm _ i _ j _ h.symm,flip_comm _ i _ j _ h.symm]
  have ad (i j : Nat) (h : j ≠ i) : L j * localD W i = localD W i * L j := by
    apply Rows.sum_comm
    intro b _
    apply point
    intro x p
    simp only [mul_apply,edge,localD,slot,read_other _ j _ i h]
  have eq : diag W k = sum (localD W) (k+1) := by
    apply point
    intro x p
    rw [runSum]
    simp only [diag,localD,sum_right]
  rw [outer,shared_eq,mul_one,eq,moves,Copies.distributed L _ _ aa ad]
  rw [← sum_map (fun a : A R => -a) (by grind) (by intros; grind)]
  apply sum_congr
  intro i _
  have e := negative (L i) (localD W i)
  rw [shared_eq,mul_one] at e
  rw [e]
  simp only [L,left]
  simp only [right]

def expand (k : Nat) (z : Nat → XBank → R) (p : State) : R :=
  match decode k p.1 with
  | none => 0
  | some (s,t) => signed t (z s p.2)

theorem other (k r i b c : Nat) (hk : 0 < k) (hi : i ≠ hole k r)
    (z : Nat → XBank → R) (y : XBank) :
    expand k z (edit (encode k r 1) i b c,y) = -expand k z (edit (encode k r 0) i b c,y) := by
  have found (s t u v : Nat) (hv : v < 2)
      (h : decode k (edit (encode k r t) i b c) = some (s,u)) :
      u = t ∧ decode k (edit (encode k r v) i b c) = some (s,v) := by
    obtain ⟨hs,_,he⟩ := (decode_iff _ hk _ _ _).mp h
    obtain ⟨hu,hp⟩ := foreign _ _ _ _ _ _ _ _ hk hi he.symm
    exact ⟨hu,(decode_iff _ hk _ _ _).mpr ⟨hs,hv,(hp v).symm⟩⟩
  unfold expand
  cases h : decode k (edit (encode k r 0) i b c) with
  | some a =>
    obtain ⟨s,u⟩ := a
    obtain ⟨rfl,h1⟩ := found s 0 u 1 (by decide) h
    rw [h1]
    rfl
  | none =>
    cases h1 : decode k (edit (encode k r 1) i b c) with
    | none => grind
    | some a =>
      obtain ⟨s,u⟩ := a
      rw [(found s 1 u 0 (by decide) h1).2] at h
      contradiction

def factor (W : Nat → Nat → R) (i b c : Nat) (a : Cell) : R :=
  let d := fun l => signed a.2 (W i l)
  let u := a.1 ^^^ b
  d u + d u - d a.1 - d (u ^^^ c)

theorem localStep (W : Nat → Nat → R) (i b c : Nat) (p : Chart)
    (hi : i < p.1.length) (x : XBank) (y : State → R) :
    (term (edge i b) (localD W i) (edge i c)).app y (p,x) =
    factor W i b c (atCell p i) * y (edit p i b c, flip (flip x i b) i c) := by
  have h : i < (pulse p i b).1.length := by simpa [pulse,edit] using hi
  simp only [term,add_apply,sub_apply,mul_apply,edge,localD,slot]
  rw [read_here _ _ c h,read_here _ _ b hi,pulse_pair p i b c hi]
  unfold factor
  grind

theorem pair (W : Nat → Nat → R) (hw : ∀ i, W i 0 = 0)
    (k r i b c : Nat) (hk : 0 < k) (hr : r < volume k) (hi : i < k+1)
    (x : XBank) (z : Nat → XBank → R) :
    let a := (term (edge i b) (localD W i) (edge i c)).app (expand k z)
    a (encode k r 0,x) + a (encode k r 1,x) =
    if hole k r = i then if b = c then
      let w := W i b * z r x
      (w+w)+(w+w)
    else 0 else 0 := by
  have ok (t : Nat) (ht : t < 2) : i < (encode k r t).1.length := by
    rw [(encode_spec _ hk _ _ hr ht).1.1]
    exact hi
  dsimp only
  rw [localStep W _ _ _ _ (ok 0 (by decide)),localStep W _ _ _ _ (ok 1 (by decide))]
  split
  next h =>
    subst i
    split
    next he =>
      subst c
      simp only [edit_same _ _ _ _ hk,expand,(encode_spec _ hk _ 0 hr (by decide)).2,
        (encode_spec _ hk _ 1 hr (by decide)).2,flip_twice,atCell,
        (profile _ r 0 hk).1.1,(profile _ r 1 hk).1.1,Option.getD,factor,
        Nat.zero_xor,Nat.xor_self,hw,signed]
      grind
    next he =>
      have none (t : Nat) : decode k (edit (encode k r t) (hole k r) b c) = Option.none := by
        cases e : decode k (edit (encode k r t) (hole k r) b c) with
        | none => rfl
        | some a =>
          obtain ⟨s,u⟩ := a
          exact False.elim (edit_different _ _ _ s u _ _ hk he
            ((decode_iff _ hk _ _ _).mp e).2.2.symm)
      simp only [expand,none,mul_zero,add_zero]
  next h =>
    rw [other _ _ _ _ _ hk (Ne.symm h)]
    simp only [atCell,unchanged k r i 0 1 hk (Ne.symm h)]
    grind

def back (k r : Nat) (x : XBank) (c : R) (a : A R) (z : Nat → XBank → R) :=
  c * (c * (a.app (expand k z) (encode k r 0,x) + a.app (expand k z) (encode k r 1,x)))

theorem restoration (W : Nat → Nat → R) (hw : ∀ i, W i 0 = 0) (k r : Nat)
    (hk : k > 0) (hr : r < volume k) (x : XBank) (c : R) (hc : c+c = 1)
    (z : Nat → XBank → R) :
    back k r x c (outer W k) z = sum (fun b => W (hole k r) (b+1)) k * z r x := by
  have hh (a : R) : c * (a+a) = a := by rw [left_distrib,← right_distrib,hc,one_mul]
  simp only [back,distribute,runSum,← sum_add,← sum_left,← sum_right]
  apply Eq.trans _ (Rows.delta _ (hole k r) (Nat.mod_lt _ (by omega)) _)
  apply sum_congr
  intro i hi
  split
  next h =>
    subst i
    apply sum_congr
    intro b hb
    apply Eq.trans _ (Rows.delta _ b hb _)
    apply sum_congr
    intro d _
    rw [pair W hw _ _ _ _ _ hk hr hi]
    simp only [ite_true,Nat.succ.injEq]
    split
    · rw [hh,hh]
    · rw [mul_zero,mul_zero]
  next h =>
    apply Eq.trans _ (sum_zeros k)
    apply sum_congr
    intro b _
    apply Eq.trans _ (sum_zeros k)
    apply sum_congr
    intro d _
    rw [pair W hw _ _ _ _ _ hk hr hi]
    simp only [h,ite_false,mul_zero]

end OccupiedCube.Outer

namespace OccupiedCube.Copies
open Triangle Selectors Graph Graph.Op Lean.Grind.Semiring Lean.Grind.Ring
attribute [local instance] Lean.Grind.Ring.intCast
variable {K : Type} [Lean.Grind.Ring K]

def adjust (Q n r : Nat) : Bank K :=
  lift (Collector.hole (Rows.slots Q) r) (Rows.pull (Rows.shear Q n))

def frame (Q m n r : Nat) (x : Collector.XBank) (c u v : K)
    (z : Nat → Collector.XBank → Bank K) : Bank K :=
  let k := Rows.slots Q
  let f := Collector.hole k r
  let y := fun s a => adjust Q n s * z s a
  let step := -(shared (Outer.controlPass k) (slotsOp Q m n u) 1)
  adjust Q n r * (evaluate Q m n (k+1) u (unique f) * y r x -
    lift f (scalar v) * Outer.back k r x (scalar c) step y)

theorem frame_eq (Q m n r : Nat) (hq : 3 ≤ Q) (hn : 0 < n)
    (hm : ∀ i, i < n → i/Q^7 < m) (c u v : K) (hc : c+c = 1)
    (hu : u * Int.cast (2^35 * factorial 35) = 1) (hv : v*128 = 1) (x : Collector.XBank)
    (hr : r < volume (Rows.slots Q)) (z : Nat → Collector.XBank → Bank K) :
    frame Q m n r x c u v z = target n * z r x := by
  let k := Rows.slots Q
  let f := Collector.hole k r
  have hf : f < k+1 := Nat.mod_lt _ (by omega)
  have hk : 0 < k := by have := Rows.slot_space Q hq; unfold k; omega
  have hz (i : Nat) : (localTable Q n i 0 : Bank K) = 0 := by
    simp only [local_eq _ _ _ _ (show 0 < Q by omega),Rows.slot_zero,sum_zeros,lift_zero]
  have act (y : Nat → Collector.XBank → Bank K) :
      Outer.back k r x (scalar c) (-(shared (Outer.controlPass k) (slotsOp Q m n u) 1)) y =

      lift f (sum (Rows.correction Q) n) * y r x := by
    rw [Outer.control_eq,slotsEq Q m n (by omega) hn hm c u hc hu,diagonal_eq]
    have hsum : sum (fun b => localTable Q n f (b+1) : Nat → Bank K) k =
        lift f (sum (Rows.correction Q) n) := by
      simp only [local_eq _ _ _ _ (show 0 < Q by omega),← lift_sum]
      rw [Rows.swap]
      exact congrArg _ (sum_congr _ (fun i _ => Rows.whole Q i hq))
    rw [← hsum]
    exact Outer.restoration _ hz _ _ hk hr x _ (half hc) y
  have hv' : (scalar v : Rows.A K)*128 = 1 := by
    apply point
    intro a p
    change v*(128*a p) = _
    rw [← mul_assoc,hv,one_mul,one_apply]

  unfold frame
  dsimp only
  rw [act,globalPlain Q m n _ _ (by omega) hn hf hm c u hc hu,← lift_bare f]
  have eq := congrArg (lift f) (Rows.finish Q n (by omega) (scalar v) hv')
  simp only [sub_eq_add_neg,lift_mul,lift_add,lift_neg] at eq
  rw [← eq]
  simp only [f,k,adjust,mul_assoc,sub_eq_add_neg,right_distrib,neg_mul]
def signal (y : State → K) : Bank K := ⟨fun x p => y p*x p,fun _ _ _ => left_distrib ..⟩

def execute (Q m n : Nat) (c u v : K) (y : Nat → Collector.XBank → State → K)
    (r : Nat) (x : Collector.XBank) : State → K :=
  (frame Q m n r x c u v (fun s a => signal (y s a))).app (fun _ => 1)

theorem occupied (n r : Nat) (h : 12 ≤ Price.grade n) (c u v : K) (hc : c+c = 1)
    (hu : u * Int.cast (2^35 * factorial 35) = 1) (hv : v*128 = 1) (x : Collector.XBank)
    (hr : r < volume (Price.m n - 1)) (y : Nat → Collector.XBank → State → K) (p : State) :
    execute (Price.Q n) (Price.capacity n) n c u v y r x p =
      sum (fun j => y r x (flipData j p)) n := by
  have q : 3 ≤ Price.Q n :=
    Nat.le_trans (by decide : 3 ≤ 2^12) (Nat.pow_le_pow_right (by decide) h)
  have hn : 0 < n := by have := Price.decrease n h; omega
  rw [execute,frame_eq _ _ _ _ q hn (Price.named n) c u v hc hu hv x hr]
  simp only [mul_apply,signal,mul_one,target,eval_sum]

end OccupiedCube.Copies


namespace OccupiedCube.Lenses
open Triangle Graph Graph.Op Parity Geometry Copies
variable {K S : Type} [Lean.Grind.Ring K]

def extract (m delta : Nat) (y : Collector.XBank) (i : Nat) : Bool :=
  y (i/m) (i%m+delta)
def inject (m delta : Nat) (y : Collector.XBank) (z : Word) : Collector.XBank :=
  fun a b => if delta ≤ b ∧ b-delta < m then z (pack m (b-delta) a) else y a b

theorem inject_change (m delta : Nat) (y : Collector.XBank) (i j : Nat) (hj : j < m) :
    inject m delta y (toggle (extract m delta y) (pack m j i)) = Collector.flip y i (j+delta) := by
  funext a b
  unfold inject Collector.flip
  split
  next h =>
    have lt := h.2
    simp only [toggle,pack_eq lt hj,extract,(Rows.unpack m _ a lt).1,(Rows.unpack m _ a lt).2,
      Nat.sub_add_cancel h.1]
    split <;> split <;> first | rfl | exfalso; omega
  next h =>
    have ne : ¬(i = a ∧ j+delta = b) := by omega
    simp [ne]

end OccupiedCube.Lenses


namespace OccupiedCube.Substitute
open Triangle Selectors Graph Graph.Op Lean.Grind.Semiring Lean.Grind.Ring
open Parity Copies
attribute [local instance] Lean.Grind.Ring.intCast
variable {K : Type} [Lean.Grind.Ring K]

structure Scalars (K : Type) [Lean.Grind.Ring K] where
  c : K
  u : K
  v : K
  hc : c+c = 1
  hu : u * Int.cast (2^35 * factorial 35) = 1
  hv : v*128 = 1

theorem hsize (n : Nat) : Rows.slots (Price.Q n) + 1 = Price.m n := by
  have h := Nat.pow_pos (n := 2) (Price.qpos n)
  unfold Rows.slots Price.m
  omega

end OccupiedCube.Substitute



namespace OccupiedCube.Substitute
open Triangle Graph Graph.Op Parity Copies
variable {K : Type} [Lean.Grind.Ring K]


structure Slice where
  rank : Nat
  aux : Collector.XBank
  banks : Nat → Local

end OccupiedCube.Substitute


namespace OccupiedCube.Spectators
open Triangle Graph Graph.Op Parity Copies Price Substitute Geometry

def tagSize (n : Nat) := (6+2*grade n)*m n

theorem dyadic (n : Nat) : m n = 2^(5+2*grade n) := by
  rw [m,Q,Nat.pow_add,Nat.mul_comm 2 (grade n),Nat.pow_mul]

theorem mpos (n : Nat) : 0 < m n := by rw [dyadic]; exact Nat.pow_pos (by decide)

theorem tag_eq (n : Nat) : volume (m n-1) = 2^tagSize n := by
  rw [volume_eq,Nat.sub_add_cancel (mpos n),tagSize,Nat.pow_mul]
  have eq : 2*m n = 2^(6+2*grade n) := by
    rw [dyadic,show 6+2*grade n = (5+2*grade n)+1 by omega,Nat.pow_succ,Nat.mul_comm]
  rw [eq]

theorem split_bits (n : Nat) :
    bits n = tagSize n + controlSize n + rowSize n + helperSize n := by
  simp only [bits,tagSize,controlSize,rowSize,helperSize,Nat.mul_add,Nat.add_mul]
  ac_rfl

end OccupiedCube.Spectators

#print axioms OccupiedCube.Copies.occupied

namespace Bits

abbrev Word := Nat → Bool
def flip (x : Word) (j : Nat) : Word := fun i => if i = j then !(x i) else x i

def beforeBit (x : Word) : Nat → Bool
  | 0 => false
  | n+1 => xor (beforeBit x n) (x n)

theorem twice (x : Word) (i : Nat) : flip (flip x i) i = x := by
  funext j
  simp only [flip]
  split <;> simp

theorem swap (x : Word) (i j : Nat) : flip (flip x i) j = flip (flip x j) i := by
  funext k
  simp only [flip]
  split <;> split <;> rfl

theorem beforeBit_flip (x : Word) (i n : Nat) :
    beforeBit (flip x i) n = if i < n then !(beforeBit x n) else beforeBit x n := by
  induction n with
  | zero => simp [beforeBit]
  | succ n ih =>
    simp only [beforeBit, ih]
    by_cases less : i < n
    · have h : i < n+1 := by omega
      simp only [less,h,ite_true,flip,show n ≠ i by omega,ite_false]
      cases beforeBit x n <;> cases x n <;> rfl
    · by_cases eq : n = i
      · subst i
        simp only [flip,Nat.lt_irrefl,ite_false,ite_true,Nat.lt_succ_self]
        cases beforeBit x n <;> cases x n <;> rfl
      · have h : ¬ i < n+1 := by omega
        simp only [less,h,flip,eq,ite_false]

abbrev State := Word × Bool

def gamma (i : Nat) (s : State) : State :=
  (flip s.1 i, xor s.2 (beforeBit s.1 i))

def negate (s : State) : State := (s.1,!s.2)

def parity (n : Nat) (s : State) : State := (s.1,xor s.2 (beforeBit s.1 n))

theorem square (i : Nat) (s : State) : gamma i (gamma i s) = s := by
  rcases s with ⟨x,b⟩
  simp only [gamma,twice,beforeBit_flip,Nat.lt_irrefl,ite_false]
  cases b <;> cases beforeBit x i <;> rfl

theorem anti (i j : Nat) (h : i < j) (s : State) :
    gamma j (gamma i s) = negate (gamma i (gamma j s)) := by
  rcases s with ⟨x,b⟩
  have hn : ¬ j < i := by omega
  simp only [gamma,negate,beforeBit_flip,h,hn,ite_true,ite_false]
  rw [swap x i j]
  cases b <;> cases beforeBit x i <;> cases beforeBit x j <;> rfl

theorem parity_anti (i n : Nat) (h : i < n) (s : State) :
    parity n (gamma i s) = negate (gamma i (parity n s)) := by
  rcases s with ⟨x,b⟩
  simp only [gamma,negate,parity,beforeBit_flip,h,ite_true]
  cases b <;> cases beforeBit x i <;> cases beforeBit x n <;> rfl

#print axioms square
#print axioms anti
#print axioms parity_anti
end Bits


namespace Graph
open Lean.Grind Lean.Grind.Semiring
variable {A : Type} [Ring A]

def ad (x y : A) := x*y - y*x


def sweep (x : A) (a : Nat → A) : Nat → A
  | 0 => a 0
  | j+1 => a (j+1) + x*a j - sweep x a j*x

def levels (m : A) (link : Nat → A) : Nat → Nat → A
  | 0 => fun j => if j = 0 then m else 0
  | d+1 => sweep (link d) (levels m link d)

def nest (m : A) (link : Nat → A) : Nat → A
  | 0 => m
  | d+1 => ad (link d) (nest m link d)

theorem skip (x : A) (a : Nat → A) (d : Nat)
    (comm : ∀ i, i < d → ad x (a i) = 0) (i : Nat) (hi : i ≤ d) :
    sweep x a i = a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [sweep, ih (by omega)]
    have e := comm i hi
    unfold ad at e
    grind

theorem firstChange (x : A) (a : Nat → A) (d : Nat)
    (comm : ∀ i, i < d → ad x (a i) = 0) :
    sweep x a (d+1) = a (d+1) + ad x (a d) := by
  rw [sweep, skip x a d comm d (Nat.le_refl _)]
  unfold ad
  grind

theorem propagate (x j : A) (a : Nat → A) (same : j*x = x*j)
    (old : ∀ i, j*a i = a i*j) (i : Nat) :
    j*sweep x a i = sweep x a i*j := by
  induction i with
  | zero => exact old 0
  | succ i ih =>
    rw [sweep]
    have u := old i
    have v := old (i+1)
    have e : j*(x*a i) = (x*a i)*j := by
      rw [← mul_assoc,same,mul_assoc,u,← mul_assoc]
    have f : j*(sweep x a i*x) = (sweep x a i*x)*j := by
      rw [← mul_assoc,ih,mul_assoc,same,← mul_assoc]
    rw [Ring.sub_eq_add_neg,left_distrib,right_distrib,Ring.mul_neg,Ring.neg_mul, f, left_distrib, right_distrib, v,e]

theorem past (m j : A) (link : Nat → A) (d : Nat) (start : j*m = m*j)
    (far : ∀ i, i < d → j*link i = link i*j) :
    ∀ i, j*levels m link d i = levels m link d i*j := by
  induction d with
  | zero =>
    intro i
    simp only [levels]
    split
    · exact start
    · rw [mul_zero,zero_mul]
  | succ d ih =>
    exact propagate _ _ _ (far d (by omega)) (ih (fun i h => far i (by omega)))



theorem leading (m : A) (link : Nat → A) (d : Nat)
    (start : ∀ i, i < d → 0 < i → link i*m = m*link i)
    (far : ∀ i k, k < d → i+1 < k → link k*link i = link i*link k)
    (j : A) (init : 0 < d → j*m = m*j)
    (endFar : ∀ i, i+1 < d → j*link i = link i*j) :
    (∀ i, i < d → ad j (levels m link d i) = 0) ∧
    ad j (levels m link d d) = ad j (nest m link d) := by
  induction d generalizing j with
  | zero =>
    constructor
    · intro i h
      omega
    · rfl
  | succ d ih =>
    have recResult := ih (fun i h => start i (by omega))
      (fun i k h => far i k (by omega)) (link d) (start d (by omega))
      (fun i h => far i d (by omega) h)
    have prior := past m j link d (init (by omega)) (fun i h => endFar i (by omega))
    constructor
    · intro i hi
      rw [levels, skip _ _ d recResult.1 i (by omega)]
      unfold ad
      rw [prior]
      grind
    · rw [levels, firstChange _ _ d recResult.1, recResult.2, nest]
      unfold ad
      rw [left_distrib, right_distrib, prior]
      grind

#print axioms leading
end Graph

namespace Graph
open Lean.Grind Lean.Grind.Semiring
variable {A : Type} [Ring A]

theorem doubled (x y : A) (h : y*x = -(x*y)) : ad x y = x*y+x*y := by
  unfold ad
  rw [h]
  grind

theorem pairHit (a b : A) (sq : a*a = 1) (skew : a*b = -(b*a)) :
    ad (b*a) a = b+b := by
  have e : a*(b*a) = -(b*a*a) := by rw [← mul_assoc, skew, Ring.neg_mul]
  rw [doubled _ _ e, mul_assoc, sq, mul_one]

theorem pairMiss (a b v : A) (ha : v*a = -(a*v)) (hb : v*b = -(b*v)) :
    ad (b*a) v = 0 := by
  have e : v*(b*a) = b*a*v := by
    rw [← mul_assoc, hb, Ring.neg_mul, mul_assoc, ha, Ring.mul_neg, mul_assoc]
    grind
  unfold ad
  rw [e]
  grind



theorem endpoints (a b g v : A) (rv : v*(a*b) = -(b*v))
    (right : b*a = b) (ag : g*a = a*g) (av : v*a = a*v) :
    ad (b*g) (v*a) = b*(g*v + v*g) := by
  have e : v*a*(b*g) = -(b*(v*g)) := by
    rw [← mul_assoc, mul_assoc v a b, rv, Ring.neg_mul, mul_assoc]
  have f : b*g*(v*a) = b*(g*v) := by
    rw [av, ← mul_assoc, mul_assoc b g a, ag, ← mul_assoc, right, mul_assoc]
  unfold ad
  rw [e,f,left_distrib]
  grind

theorem finishHit (a b g : A) (rv : g*(a*b) = -(b*g)) (right : b*a = b)
    (ag : g*a = a*g) (sq : g*g = 1) : ad (b*g) (g*a) = b+b := by
  rw [endpoints _ _ _ _ rv right ag ag, sq, left_distrib, mul_one]

theorem finishMiss (a b g v : A) (rv : v*(a*b) = -(b*v)) (right : b*a = b)
    (ag : g*a = a*g) (av : v*a = a*v) (anti : g*v = -(v*g)) :
    ad (b*g) (v*a) = 0 := by
  rw [endpoints _ _ _ _ rv right ag av, anti, Ring.neg_add_cancel, mul_zero]

#print axioms pairHit
#print axioms pairMiss
#print axioms endpoints
#print axioms finishHit
#print axioms finishMiss
end Graph



namespace Graph.Paths
open Lean.Grind Lean.Grind.Semiring
variable {A V X Y : Type} [Ring A]

structure Edge (V A : Type) where
  src : V
  dst : V
  weight : A

inductive Path (V A : Type) where
  | start : V × A → Path V A
  | step : Path V A → Edge V A → Path V A

def tip : Path V A → V
  | .start u => u.1
  | .step _ e => e.dst

def value : Path V A → A
  | .start u => u.2
  | .step p e => e.weight * value p

def total (f : X → A) : List X → A
  | [] => 0
  | x :: xs => f x + total f xs

def twice : Nat → A → A
  | 0, x => x
  | k+1, x => twice k x + twice k x

theorem total_append (f : X → A) (xs ys : List X) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp only [List.nil_append,total]; grind
  | cons x xs ih => simp only [List.cons_append,total,ih,add_assoc]

theorem ad_twice (x y : A) (k : Nat) : ad x (twice k y) = twice k (ad x y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [twice,twice,← ih]
    unfold ad
    grind

theorem twice_add (x y : A) (k : Nat) :
    twice k (x+y) = twice k x + twice k y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [twice,twice,twice,ih]; grind

variable [DecidableEq V]

def joins (src : X → V) (join : Path V A → X → Y)
    (ps : List (Path V A)) (xs : List X) : List Y :=
  ps.flatMap fun p => xs.flatMap fun x =>
    if src x = tip p then [join p x] else []

def paths (us : List (V × A)) (es : Nat → List (Edge V A)) : Nat → List (Path V A)
  | 0 => us.map Path.start
  | k+1 => joins Edge.src Path.step (paths us es k) (es k)

def complete (us : List (V × A)) (es : Nat → List (Edge V A)) (d : Nat)
    (vs : List (V × A)) : List (Path V A × (V × A)) :=
  joins Prod.fst Prod.mk (paths us es d) vs

theorem joinSum (src : X → V) (join : Path V A → X → Y)
    (ps : List (Path V A)) (xs : List X)
    (f : X → A) (g : Path V A → A) (out : Y → A)
    (rule : ∀ p ∈ ps, ∀ x ∈ xs, ad (f x) (g p) =
      if src x = tip p then out (join p x) + out (join p x) else 0) :
    ad (total f xs) (total g ps) = twice 1 (total out (joins src join ps xs)) := by
  unfold joins
  induction ps with
  | nil => simp only [List.flatMap_nil,total,twice,ad]; grind
  | cons p ps ih =>
    have h : ad (total f xs) (g p) = twice 1 (total out (xs.flatMap fun x =>
        if src x = tip p then [join p x] else [])) := by
      have hp := rule p (List.mem_cons_self ..)
      clear ih rule
      induction xs with
      | nil => simp only [List.flatMap_nil,total,twice,ad]; grind
      | cons x xs hx =>
        rw [total,List.flatMap_cons,total_append,twice_add,
          show ∀ a b c : A, ad (a+b) c = ad a c + ad b c by intros; unfold ad; grind,
          hx (fun y hy => hp y (List.mem_cons_of_mem _ hy)),hp x (List.mem_cons_self ..)]
        split <;> simp only [total,twice,add_zero]
    rw [total,List.flatMap_cons,total_append,twice_add,
        show ∀ a b c : A, ad a (b+c) = ad a b + ad a c by intros; unfold ad; grind,
        h,ih (fun q hq => rule q (List.mem_cons_of_mem _ hq))]


structure Strip (x w y p : A) : Prop where
  wy : w*y = y*w
  px : p*x = x*p
  pw : p*w = w*p

theorem strip (x w y p : A) (h : Strip x w y p) :
    ad (x*w) (y*p) = ad x y * (w*p) := by
  have f : x*w*(y*p) = x*y*(w*p) := by
    rw [mul_assoc,← mul_assoc w,h.wy,mul_assoc,mul_assoc]
  have r : y*p*(x*w) = y*x*(w*p) := by
    rw [mul_assoc,← mul_assoc p,h.px,mul_assoc,h.pw,mul_assoc]
  unfold ad
  rw [f,r,Ring.sub_eq_add_neg (x*y),right_distrib,Ring.neg_mul,Ring.sub_eq_add_neg]

def pair (g : V → A) (e : Edge V A) := g e.dst * g e.src
def carrier (g a : V → A) (v : V) := g v * a v



structure LinkRule (g a : V → A) (e : Edge V A) (v : V) : Prop where
  page : a v * pair g e = pair g e * a v
  hit : e.src = v →
    g v * g v = 1 ∧ g v * g e.dst = -(g e.dst * g v) ∧ a v = a e.dst
  miss : e.src ≠ v →
    (g v * g e.src = -(g e.src * g v) ∧ g v * g e.dst = -(g e.dst * g v)) ∨
    g v * pair g e = pair g e * g v

structure EndRule (g a b : V → A) (t v : V) : Prop where
  hit : t = v →
    g t * (a v*b t) = -(b t*g t) ∧ b t*a v = b t ∧
    g t*a v = a v*g t ∧ g t*g t = 1
  miss : t ≠ v →
    (g v*(a v*b t) = -(b t*g v) ∧ b t*a v = b t ∧ g t*a v = a v*g t ∧
      g v*a v = a v*g v ∧ g t*g v = -(g v*g t)) ∨
    carrier g a v * (b t*g t) = b t*g t * carrier g a v

theorem linkAd (g a : V → A) (e : Edge V A) (v : V) (h : LinkRule g a e v) :
    ad (pair g e) (carrier g a v) =
      if e.src = v then carrier g a e.dst + carrier g a e.dst else 0 := by
  have aux : ad (pair g e) (carrier g a v) = ad (pair g e) (g v) * a v := by
    unfold ad carrier
    rw [Ring.sub_eq_add_neg (pair g e * g v),right_distrib,Ring.neg_mul,
      mul_assoc,mul_assoc,h.page,Ring.sub_eq_add_neg]
    rw [mul_assoc]
  rw [aux]
  split
  next eq =>
    obtain ⟨sq,anti,same⟩ := h.hit eq
    subst v
    rw [pair,pairHit _ _ sq anti,right_distrib,same]
    rfl
  next ne =>
    rcases h.miss ne with ⟨ha,hb⟩ | comm
    · rw [pair,pairMiss _ _ _ ha hb,zero_mul]
    · unfold ad
      rw [comm]
      grind

theorem endAd (g a b : V → A) (t v : V) (h : EndRule g a b t v) :
    ad (b t*g t) (carrier g a v) = if t = v then b t+b t else 0 := by
  split
  next eq =>
    obtain ⟨rv,r,ag,sq⟩ := h.hit eq
    subst v
    exact finishHit _ _ _ rv r ag sq
  next ne =>
    rcases h.miss ne with ⟨rv,r,ag,av,anti⟩ | comm
    · exact finishMiss _ _ _ _ rv r ag av anti
    · unfold ad
      rw [comm]
      grind

def startOp (g a : V → A) (u : V × A) := carrier g a u.1 * u.2
def linkOp (g : V → A) (e : Edge V A) := pair g e * e.weight
def endOp (g b : V → A) (u : V × A) := b u.1 * g u.1 * u.2
def live (g a : V → A) (p : Path V A) := carrier g a (tip p) * value p
def result (b : V → A) (q : Path V A × (V × A)) := b q.2.1 * (q.2.2 * value q.1)

theorem stepAd (g a : V → A) (e : Edge V A) (p : Path V A)
    (h : LinkRule g a e (tip p))
    (s : Strip (pair g e) e.weight (carrier g a (tip p)) (value p)) :
    ad (linkOp g e) (live g a p) = if e.src = tip p then
      live g a (.step p e) + live g a (.step p e) else 0 := by
  unfold linkOp live
  rw [strip _ _ _ _ s,linkAd _ _ _ _ h]
  split
  · rw [right_distrib]
    rfl
  · rw [zero_mul]

theorem finishAd (g a b : V → A) (u : V × A) (p : Path V A)
    (h : EndRule g a b u.1 (tip p))
    (s : Strip (b u.1*g u.1) u.2 (carrier g a (tip p)) (value p)) :
    ad (endOp g b u) (live g a p) =
      if u.1 = tip p then result b (p,u) + result b (p,u) else 0 := by
  unfold endOp live
  rw [strip _ _ _ _ s,endAd _ _ _ _ _ h]
  split
  · rw [right_distrib]
    rfl
  · rw [zero_mul]

def M (g a : V → A) (us : List (V × A)) := total (startOp g a) us
def Xk (g : V → A) (es : Nat → List (Edge V A)) (k : Nat) := total (linkOp g) (es k)
def J (g b : V → A) (vs : List (V × A)) := total (endOp g b) vs

theorem expand (g a : V → A) (us : List (V × A)) (es : Nat → List (Edge V A))
    (d : Nat)
    (links : ∀ k, k < d → ∀ p ∈ paths us es k, ∀ e ∈ es k,
      LinkRule g a e (tip p) ∧
      Strip (pair g e) e.weight (carrier g a (tip p)) (value p)) :
    nest (M g a us) (Xk g es) d = twice d (total (live g a) (paths us es d)) := by
  induction d with
  | zero =>
    clear links
    simp only [nest,twice,paths,M]
    induction us with
    | nil => rfl
    | cons u us ih => rw [List.map_cons,total,total,ih]; rfl
  | succ d ih =>
    have step := joinSum Edge.src Path.step (paths us es d) (es d)
      (linkOp g) (live g a) (live g a) (by
        intro p hp e he
        obtain ⟨r,s⟩ := links d (by omega) p hp e he
        exact stepAd _ _ _ _ r s)
    rw [nest,ih (fun k hk => links k (by omega)),ad_twice,Xk,step,paths]
    exact twice_add ..



theorem pathSum (g a b : V → A) (us : List (V × A)) (es : Nat → List (Edge V A))
    (vs : List (V × A)) (d : Nat)
    (links : ∀ k, k < d → ∀ p ∈ paths us es k, ∀ e ∈ es k,
      LinkRule g a e (tip p) ∧
      Strip (pair g e) e.weight (carrier g a (tip p)) (value p))
    (ends : ∀ p ∈ paths us es d, ∀ u ∈ vs,
      EndRule g a b u.1 (tip p) ∧
      Strip (b u.1*g u.1) u.2 (carrier g a (tip p)) (value p))
    (start : ∀ i, i < d → 0 < i → Xk g es i*M g a us = M g a us*Xk g es i)
    (far : ∀ i k, k < d → i+1 < k → Xk g es k*Xk g es i = Xk g es i*Xk g es k)
    (init : 0 < d → J g b vs*M g a us = M g a us*J g b vs)
    (endFar : ∀ i, i+1 < d → J g b vs*Xk g es i = Xk g es i*J g b vs) :
    (∀ i, i < d → ad (J g b vs) (levels (M g a us) (Xk g es) d i) = 0) ∧
    ad (J g b vs) (levels (M g a us) (Xk g es) d d) =
      twice (d+1) (total (result b) (complete us es d vs)) := by
  obtain ⟨before,atDepth⟩ := leading _ _ _ start far _ init endFar
  refine ⟨before,?_⟩
  have finish := joinSum Prod.fst Prod.mk (paths us es d) vs
    (endOp g b) (live g a) (result b) (by
      intro p hp u hu
      obtain ⟨r,s⟩ := ends p hp u hu
      exact finishAd _ _ _ _ _ r s)
  rw [atDepth,expand _ _ _ _ _ links,ad_twice,J,finish,complete]
  exact twice_add ..

def normalize (half : A) : Nat → A → A
  | 0, x => x
  | k+1, x => normalize half k (half*x)

theorem normalized (half : A) (h : half + half = 1) (d : Nat) (x y : A)
    (eq : x = twice d y) : normalize half d x = y := by
  subst x
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [twice,normalize,left_distrib,← right_distrib,h,one_mul,ih]

#print axioms expand
#print axioms pathSum
#print axioms normalized




def layer (us : List (V × A)) (es : Nat → List (Edge V A)) : Nat → List V
  | 0 => us.map Prod.fst
  | k+1 => (es k).map Edge.dst

theorem history (us : List (V × A)) (es : Nat → List (Edge V A)) (k : Nat)
    (z : A) (atStart : ∀ u ∈ us, u.2*z = z*u.2)
    (earlier : ∀ i, i < k → ∀ e ∈ es i, e.weight*z = z*e.weight)
    (p : Path V A) (h : p ∈ paths us es k) :
    tip p ∈ layer us es k ∧ value p * z = z * value p := by
  induction k generalizing p with
  | zero =>
    rw [paths,List.mem_map] at h
    obtain ⟨u,hu,rfl⟩ := h
    exact ⟨List.mem_map.mpr ⟨u,hu,rfl⟩,atStart _ hu⟩
  | succ k ih =>
    rw [paths,joins,List.mem_flatMap] at h
    obtain ⟨q,hq,h⟩ := h
    rw [List.mem_flatMap] at h
    obtain ⟨e,he,h⟩ := h
    split at h
    · rw [List.mem_singleton] at h
      subst p
      refine ⟨List.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
      have hq' := ih (fun i hi => earlier i (by omega)) q hq
      rw [value,mul_assoc,hq'.2,← mul_assoc,earlier k (by omega) e he,mul_assoc]
    · contradiction

structure Local (us : List (V × A)) (es : Nat → List (Edge V A)) (k : Nat)
    (g a : V → A) (x w : A) (rule : V → Prop) : Prop where
  atTip : ∀ v ∈ layer us es k, rule v ∧ w * carrier g a v = carrier g a v * w
  atStart : ∀ u ∈ us, u.2*x = x*u.2 ∧ u.2*w = w*u.2
  earlier : ∀ i, i < k → ∀ e ∈ es i,
    e.weight*x = x*e.weight ∧ e.weight*w = w*e.weight

theorem Local.apply {us : List (V × A)} {es : Nat → List (Edge V A)}
    {k : Nat} {g a : V → A} {x w : A} {rule : V → Prop}
    (h : Local us es k g a x w rule) (p : Path V A) (hp : p ∈ paths us es k) :
    rule (tip p) ∧ Strip x w (carrier g a (tip p)) (value p) := by
  obtain ⟨hv,hx⟩ := history us es k x (fun u hu => (h.atStart u hu).1)
    (fun i hi e he => (h.earlier i hi e he).1) p hp
  have hw := history us es k w (fun u hu => (h.atStart u hu).2)
    (fun i hi e he => (h.earlier i hi e he).2) p hp
  exact ⟨(h.atTip _ hv).1,(h.atTip _ hv).2,hx,hw.2⟩

#print axioms Local.apply

theorem commuteTotal (z : A) (f : X → A) (xs : List X)
    (h : ∀ x ∈ xs, z * f x = f x * z) : z * total f xs = total f xs * z := by
  induction xs with
  | nil => rw [total,mul_zero,zero_mul]
  | cons x xs ih =>
    rw [total,left_distrib,right_distrib,h x (List.mem_cons_self ..),
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

theorem commuteLists (f : X → A) (xs : List X) (g : Y → A) (ys : List Y)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, f x*g y = g y*f x) :
    total f xs * total g ys = total g ys * total f xs :=
  (commuteTotal _ _ _ (fun x hx => (commuteTotal _ _ _ (h x hx)).symm)).symm




def Disjoint (x w y : A) : Prop := x*y = y*x ∧ w*y = y*w

theorem swap (x w y p : A) (h : Disjoint x w y)
    (old : p*x = x*p ∧ p*w = w*p) : x*w*(y*p) = y*p*(x*w) := by
  rw [mul_assoc,← mul_assoc w,h.2,mul_assoc,← mul_assoc x,h.1,mul_assoc,
    ← old.2,← mul_assoc x,← old.1,mul_assoc,mul_assoc]

structure Schedule (g a b : V → A) (us : List (V × A)) (es : Nat → List (Edge V A))
    (vs : List (V × A)) (d : Nat) : Prop where
  links : ∀ k, k < d → ∀ e ∈ es k,
    Local us es k g a (pair g e) e.weight (LinkRule g a e)
  ends : ∀ u ∈ vs, Local us es d g a (b u.1*g u.1) u.2 (EndRule g a b u.1)
  start : ∀ k, k < d → 0 < k → ∀ e ∈ es k, ∀ u ∈ us,
    Disjoint (pair g e) e.weight (carrier g a u.1)
  far : ∀ i k, k < d → i+1 < k → ∀ e ∈ es k, ∀ f ∈ es i,
    Disjoint (pair g e) e.weight (pair g f)
  init : 0 < d → ∀ u ∈ vs, ∀ v ∈ us, Disjoint (b u.1*g u.1) u.2 (carrier g a v.1)
  endFar : ∀ i, i+1 < d → ∀ u ∈ vs, ∀ f ∈ es i,
    Disjoint (b u.1*g u.1) u.2 (pair g f)


theorem scheduleSum (g a b : V → A) (us : List (V × A)) (es : Nat → List (Edge V A))
    (vs : List (V × A)) (d : Nat) (s : Schedule g a b us es vs d) :
    (∀ i, i < d → ad (J g b vs) (levels (M g a us) (Xk g es) d i) = 0) ∧
    ad (J g b vs) (levels (M g a us) (Xk g es) d d) =
      twice (d+1) (total (result b) (complete us es d vs)) := by
  refine pathSum g a b us es vs d
    (fun k hk p hp e he => (s.links k hk e he).apply p hp)
    (fun p hp u hu => (s.ends u hu).apply p hp) ?_ ?_ ?_ ?_
  · intro k hk h
    exact commuteLists (linkOp g) (es k) (startOp g a) us (fun e he u hu =>
      swap _ _ _ _ (s.start k hk h e he u hu) ((s.links k hk e he).atStart u hu))
  · intro i k hk h
    exact commuteLists (linkOp g) (es k) (linkOp g) (es i) (fun e he f hf =>
      swap _ _ _ _ (s.far i k hk h e he f hf)
        ((s.links k hk e he).earlier i (by omega) f hf))
  · intro h
    exact commuteLists (endOp g b) vs (startOp g a) us (fun u hu v hv =>
      swap _ _ _ _ (s.init h u hu v hv) ((s.ends u hu).atStart v hv))
  · intro i h
    exact commuteLists (endOp g b) vs (linkOp g) (es i) (fun u hu f hf =>
      swap _ _ _ _ (s.endFar i h u hu f hf) ((s.ends u hu).earlier i (by omega) f hf))

theorem normalizedSum (g a b : V → A) (us : List (V × A)) (es : Nat → List (Edge V A))
    (vs : List (V × A)) (d : Nat) (s : Schedule g a b us es vs d)
    (half : A) (h : half+half = 1) :
    normalize half (d+1) (ad (J g b vs) (levels (M g a us) (Xk g es) d d)) =
      total (result b) (complete us es d vs) :=
  normalized _ h _ _ _ (scheduleSum _ _ _ _ _ _ _ s).2

#print axioms scheduleSum
#print axioms normalizedSum
end Graph.Paths


namespace Graph.Slices
open Lean.Grind Lean.Grind.Semiring
variable {A : Type} [Ring A]

def tail (u : Nat → A) := fun n => u (n+1)

def dot (a u : Nat → A) : Nat → A
  | 0 => a 0 * u 0
  | n+1 => a (n+1)*u 0 + dot a (tail u) n

def push (x z : A) (u : Nat → A) : Nat → A
  | 0 => u 0 + x*z
  | n+1 => u (n+1) + x*u n

def pull (x : A) (u : Nat → A) : Nat → A
  | 0 => u 0
  | n+1 => u (n+1) - x*pull x u n

theorem cancel (x : A) (u : Nat → A) : push x 0 (pull x u) = u := by
  funext n
  cases n with
  | zero => rw [push,pull]; grind
  | succ n => rw [push,pull]; grind

theorem carry (x z : A) (a u : Nat → A) (n : Nat) :
    dot (sweep x a) (push x z u) n =
      push x 0 (dot a u) n + sweep x a n * (x*z) := by
  induction n generalizing z u with
  | zero => rw [dot,push,push,dot,sweep]; grind
  | succ n ih =>
    have et : tail (push x z u) = push x (u 0) (tail u) := by
      funext j
      cases j <;> rfl
    rw [dot,et,ih,push,push,dot,sweep]
    have h : dot a u n = a n*u 0 + (match n with
        | 0 => 0
        | j+1 => dot a (tail u) j) := by
      cases n <;> simp only [dot,AddCommMonoid.add_zero]
    rw [h]
    cases n <;> simp only [push] <;> grind

theorem two_pass (x : A) (a u : Nat → A) (n : Nat) :
    push x 0 (dot a (pull x u)) n = dot (sweep x a) u n := by
  have c := carry x 0 a (pull x u) n
  rw [cancel,mul_zero,mul_zero,AddCommMonoid.add_zero] at c
  exact c.symm

def applyLayers (m : A) (link : Nat → A) : Nat → (Nat → A) → Nat → A
  | 0, u => fun j => m*u j
  | d+1, u => push (link d) 0 (applyLayers m link d (pull (link d) u))

theorem passes (m : A) (link : Nat → A) (d : Nat) (u : Nat → A) :
    applyLayers m link d u = dot (levels m link d) u := by
  induction d generalizing u with
  | zero =>
    funext n
    induction n generalizing u with
    | zero => rfl
    | succ n ih =>
      rw [dot,← ih]
      simp only [levels, Nat.succ_ne_zero, ↓reduceIte,zero_mul,AddCommMonoid.zero_add]
      rfl
  | succ d ih =>
    funext j
    rw [applyLayers,ih,two_pass,levels]

def pulse (j : Nat) (x : A) := fun k => if k = j then x else 0

theorem pulseTail (j : Nat) (x : A) : tail (pulse (j+1) x) = pulse j x := by
  funext k
  simp [tail,pulse]

theorem dot_zero (a : Nat → A) (n : Nat) : dot a (fun _ => 0) n = 0 := by
  induction n with
  | zero => rw [dot,mul_zero]
  | succ n ih => rw [dot,show tail (fun _ => (0:A)) = (fun _ => 0) from rfl,ih,mul_zero];grind

theorem impulse (a : Nat → A) (j : Nat) (x : A) (n : Nat) :
    dot a (pulse j x) n = if n < j then 0 else a (n-j)*x := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp [dot,pulse,mul_zero]
  | succ n ih =>
    cases j with
    | zero =>
      have t : tail (pulse 0 x) = fun _ => 0 := by funext k; simp [tail,pulse]
      rw [dot,t,dot_zero]
      simp [pulse,AddCommMonoid.add_zero]
    | succ j =>
      rw [dot,pulseTail,ih]
      simp [pulse,mul_zero,AddCommMonoid.zero_add]

def bracket (m : A) (link : Nat → A) (d : Nat) (finish : A) (u : Nat → A) (n : Nat) :=
  finish * applyLayers m link d u n - applyLayers m link d (fun i => finish*u i) n

theorem entry (m : A) (link : Nat → A) (d : Nat) (f : A) (j : Nat) (x : A) (n : Nat) :
    bracket m link d f (pulse j x) n =
      if n < j then 0 else ad f (levels m link d (n-j))*x := by
  have h : (fun i => f*pulse j x i) = pulse j (f*x) := by
    funext i
    unfold pulse
    split <;> simp [mul_zero]
  rw [bracket,h,passes,passes,impulse,impulse]
  unfold ad
  split <;> grind

#print axioms passes
#print axioms entry

theorem finite_read (m : A) (link : Nat → A) (d : Nat) (u v : Nat → A) (n : Nat)
    (same : ∀ i, i ≤ n → u i = v i) :
    applyLayers m link d u n = applyLayers m link d v n := by
  rw [passes,passes]
  induction n generalizing u v with
  | zero => rw [dot,dot,same 0 (by omega)]
  | succ n ih =>
    rw [dot,dot,same 0 (by omega)]
    congr 1
    exact ih _ _ (fun i hi => same (i+1) (by omega))

open Graph.Paths
variable {V : Type} [DecidableEq V]

theorem normalized_right (half y x : A) (k : Nat) :
    normalize half k (y*x) = normalize half k y * x := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [normalize,normalize,← mul_assoc,ih]

theorem retained (g a b : V → A) (us : List (V × A)) (es : Nat → List (Edge V A))
    (vs : List (V × A)) (d : Nat) (s : Schedule g a b us es vs d)
    (half : A) (h : half+half = 1) (j : Nat) (x : A) :
    let out := bracket (M g a us) (Xk g es) d (J g b vs) (pulse j x)
    (∀ i, i < j → out (d+i) = 0) ∧
    normalize half (d+1) (out (d+j)) = total (result b) (complete us es d vs)*x := by
  dsimp only
  constructor
  · intro i hi
    rw [entry]
    split
    · rfl
    · rw [(scheduleSum _ _ _ _ _ _ _ s).1 (d+i-j) (by omega),zero_mul]
  · rw [entry, ite_eq_right (show ¬ d+j < j by omega), Nat.add_sub_cancel, normalized_right,
        normalizedSum _ _ _ _ _ _ _ s half h]

#print axioms finite_read
#print axioms retained
end Graph.Slices

namespace Graph.Signed
open Lean.Grind Lean.Grind.Semiring Graph.Paths
abbrev V (m : Nat) := Nat × Fin m
abbrev Index (X : Type) := (Nat → Bits.Word) × Bits.Word × X
variable {K X : Type} [Ring K] {m : Nat}

def twist (b : Bool) (k : K) := if b then -k else k

theorem twice (b : Bool) (k : K) : twist b (twist b k) = k := by
  cases b <;> simp only [twist,ite_true,Bool.false_eq_true,ite_false] <;> grind

theorem swap (a b : Bool) (k : K) : twist a (twist b k) = twist b (twist a k) := by
  cases a <;> cases b <;> rfl

theorem flip (b : Bool) (k : K) : twist (!b) k = -twist b k := by
  cases b <;> simp only [twist,Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,ite_false] <;> grind

def mark (v : V m) (x : Nat → Bits.Word) : Nat → Bits.Word :=
  fun i => if i = v.1 then Bits.flip (x i) v.2.val else x i

theorem same (v : V m) (x : Nat → Bits.Word) :
    mark v (mark v x) = x := by
  funext i
  simp only [mark]
  split <;> simp only [Bits.twice]

theorem order (v w : V m) (x : Nat → Bits.Word) :
    mark w (mark v x) = mark v (mark w x) := by
  funext i
  simp only [mark]
  split <;> split <;> simp only [Bits.swap]

def g (v : V m) : Op K (Index X) where
  app f x := twist (Bits.beforeBit (x.1 v.1) v.2.val) (f (mark v x.1,x.2))
  linear _ _ _ := by unfold twist; split <;> grind

inductive Mode where | forward | decoder

def a (s : Mode) (v : V m) : Op K (Index X) where
  app f x := match s with
    | .forward => twist (x.2.1 v.1) (f x)
    | .decoder => f x
  linear _ _ _ := by cases s <;> simp only [twist] <;> first | rfl | split <;> grind

def b (s : Mode) (v : V m) : Op K (Index X) where
  app f x := match s with
    | .forward => if x.2.1 v.1 then f (x.1,Bits.flip x.2.1 v.1,x.2.2) else 0
    | .decoder => twist (Bits.beforeBit (x.1 v.1) m) (f x)
  linear _ _ _ := by cases s <;> simp only [twist] <;> split <;> grind

abbrev A (K X : Type) [Ring K] := Op K (Index X)

theorem sq (v : V m) : g v * g v = (1 : A K X) := by
  apply Op.point; intro f x
  simp only [Op.mul_apply,Op.one_apply,g]
  rw [same,show mark v x.1 v.1 = Bits.flip (x.1 v.1) v.2.val by simp [mark],
    Bits.beforeBit_flip,ite_eq_right (Nat.lt_irrefl _),twice]

theorem alt (v w : V m) (h : v.1 = w.1) (ne : v ≠ w) :
    g v * g w = -(g w * g v : A K X) := by
  apply Op.point; intro f x
  simp only [Op.mul_apply,Op.neg_apply,g]
  have hn : v.2.val ≠ w.2.val := fun c => ne (Prod.ext h (Fin.ext c))
  rw [order,show mark v x.1 w.1 = Bits.flip (x.1 w.1) v.2.val by simp [mark,h],
      show mark w x.1 v.1 = Bits.flip (x.1 v.1) w.2.val by simp [mark,h],
      Bits.beforeBit_flip,Bits.beforeBit_flip]
  by_cases lt : v.2.val < w.2.val
  · rw [ite_eq_left lt,ite_eq_right (by omega),swap,flip]
  · rw [ite_eq_right lt,ite_eq_left (by omega)]
    rw [swap _ (!_),flip]; grind

theorem apart (v w : V m) (h : v.1 ≠ w.1) :
    g v * g w = (g w * g v : A K X) := by
  apply Op.point; intro f x
  simp only [Op.mul_apply,g]
  rw [order,show mark v x.1 w.1 = x.1 w.1 by simp [mark,Ne.symm h],
      show mark w x.1 v.1 = x.1 v.1 by simp [mark,h],swap]

theorem ga (s : Mode) (v w : V m) : g v * a s w = (a s w * g v : A K X) := by
  apply Op.point; intro f x
  cases s <;> simp only [Op.mul_apply,a,g]
  exact swap ..

theorem right (s : Mode) (t v : V m) (h : t.1 = v.1) :
    b s t * a s v = (b s t : A K X) := by
  apply Op.point; intro f x
  cases s <;> simp [a,b,h,Bits.flip,twist]
  split <;> simp_all

theorem sign (s : Mode) (t v : V m) (h : t.1 = v.1) :
    g v * (a s v*b s t) = -(b s t * g v : A K X) := by
  apply Op.point; intro f x
  cases s <;> simp only [Op.mul_apply,Op.neg_apply,a,b,g,h]
  · cases x.2.1 v.1 <;> simp [twist] <;> grind
  · rw [show mark v x.1 v.1 = Bits.flip (x.1 v.1) v.2.val by simp [mark],
      Bits.beforeBit_flip,ite_eq_left v.2.isLt,swap,flip]

theorem gb (s : Mode) (v w : V m) (h : v.1 ≠ w.1) :
    g v * b s w = (b s w * g v : A K X) := by
  apply Op.point; intro f x
  cases s <;> simp only [Op.mul_apply,g,b]
  · split
    · rfl
    · simp [twist]; grind
  · rw [show mark v x.1 w.1 = x.1 w.1 by simp [mark,Ne.symm h],swap]

theorem ab (s : Mode) (v w : V m) (h : v.1 ≠ w.1) :
    a s v * b s w = (b s w * a s v : A K X) := by
  apply Op.point; intro f x
  cases s <;> simp only [Op.mul_apply,a,b]
  · split
    · simp [Bits.flip,h]
    · simp [twist]; grind

#print axioms sign
#print axioms alt
end Graph.Signed

namespace Graph.Signed
open Lean.Grind Lean.Grind.Semiring Graph.Paths
variable {K X : Type} [Ring K] {m : Nat}

section
variable {R : Type} [Ring R] {x y z : R}

theorem prod (h : x*y = y*x) (j : x*z = z*x) :
    x*(y*z) = y*z*x := by rw [← mul_assoc,h,mul_assoc,j,mul_assoc]

theorem double (h : x*y = -(y*x)) (j : x*z = -(z*x)) :
    x*(y*z) = y*z*x := by
  rw [← mul_assoc,h,Ring.neg_mul,mul_assoc,j,Ring.mul_neg,mul_assoc]; grind

theorem ofZero (h : ad x y = 0) : y*x = x*y := by unfold ad at h; grind

end

theorem endRule (s : Mode) (t v : V m) :
    EndRule (g : V m → A K X) (a s) (b s) t v := by
  constructor
  · intro h; subst v
    exact ⟨sign s t t rfl,right s t t rfl,ga s t t,sq t⟩
  · intro ne
    by_cases h : t.1 = v.1
    · exact .inl ⟨sign s t v h,right s t v h,ga s t v,ga s v v,alt _ _ h ne⟩
    · right
      exact (prod (prod ((gb s _ _ (Ne.symm h)).symm)
        ((ab s _ _ (Ne.symm h)).symm) |>.symm)
        ((prod (apart t v h) (ga s t v)).symm))

abbrev E (K X : Type) [Ring K] (m : Nat) := Edge (V m) (A K X)
abbrev U (K X : Type) [Ring K] (m : Nat) := V m × A K X

theorem g_pair (e : E K X m) (home : e.src.1 = e.dst.1) (v : V m)
    (h : v ≠ e.src) (j : v ≠ e.dst) :
    g v * pair g e = pair g e * g v := by
  by_cases eq : v.1 = e.src.1
  · exact double (alt v _ (eq.trans home) j) (alt v _ eq h)
  · exact prod (apart _ _ (fun c => eq (c.trans home.symm))) (apart _ _ eq)

theorem a_pair (s : Mode) (e : E K X m) (v : V m) :
    a s v * pair g e = pair g e * a s v :=
  prod (ga s _ _).symm (ga s _ _).symm

theorem b_pair (s : Mode) (e : E K X m) (home : e.src.1 = e.dst.1) (v : V m) :
    b s v * pair g e = pair g e * b s v := by
  cases s with
  | forward =>
    suffices h : ∀ w : V m, b .forward v * g w = g w * (b .forward v : A K X) from
      prod (h _) (h _)
    intro w
    apply Op.point; intro f x
    simp only [Op.mul_apply,b,g]
    split
    · rfl
    · simp [twist]; grind
  | decoder =>
    by_cases eq : e.src.1 = v.1
    · have skew (w : V m) (hw : v.1 = w.1) :
          (b .decoder v : A K X) * g w = -(g w * b .decoder v) := by
        have e' := sign (K:=K) (X:=X) .decoder v w hw
        have i : a .decoder w = (1 : A K X) := Op.point fun _ _ => (Op.one_apply ..).symm
        rw [i,one_mul] at e'
        rw [e']; grind
      exact double (skew _ (eq.symm.trans home)) (skew _ eq.symm)
    · exact prod (gb _ _ _ (fun c => eq (home.trans c))).symm (gb _ _ _ eq).symm

theorem linkRule (s : Mode) (e : E K X m) (home : e.src.1 = e.dst.1)
    (v : V m) (j : v ≠ e.dst) : LinkRule g (a s) e v := by
  refine ⟨a_pair _ _ _,?_,fun h => .inr (g_pair e home v (Ne.symm h) j)⟩
  intro h; subst v
  refine ⟨sq _,alt _ _ home j,?_⟩
  apply Op.point; intro f x
  simp [a,home]

structure Bare (m : Nat) (s : Mode) (w : A K X) : Prop where
  marker : ∀ v : V m, w*g v = g v*w
  start : ∀ v : V m, w*a s v = a s v*w
  finish : ∀ v : V m, w*b s v = b s v*w

variable {s : Mode} {w : A K X}
theorem Bare.beginning (h : Bare m s w) (v : V m) :
    w * carrier g (a s) v = carrier g (a s) v * w :=
  prod (h.marker v) (h.start v)
theorem Bare.ending (h : Bare m s w) (v : V m) :
    w * (b s v*g v) = b s v*g v*w :=
  prod (h.finish v) (h.marker v)
theorem Bare.middle (h : Bare m s w) (e : E K X m) :
    w * pair g e = pair g e * w :=
  prod (h.marker _) (h.marker _)

structure Ordered (q : V m → Nat) (s : Mode)
    (us : List (U K X m)) (es : Nat → List (E K X m)) (vs : List (U K X m)) (d : Nat) : Prop where
  first : ∀ u ∈ us, q u.1 = 0 ∧ Bare m s u.2
  mid : ∀ k, k < d → ∀ e ∈ es k, q e.src = k ∧ q e.dst = k+1 ∧ e.src.1 = e.dst.1 ∧
    Bare m s e.weight ∧ (∀ u ∈ us, u.2*e.weight = e.weight*u.2) ∧
      ∀ i, i < k → ∀ f ∈ es i, f.weight*e.weight = e.weight*f.weight
  last : ∀ u ∈ vs, q u.1 = d ∧ Bare m s u.2 ∧ (∀ v ∈ us, v.2*u.2 = u.2*v.2) ∧
    ∀ i, i < d → ∀ f ∈ es i, f.weight*u.2 = u.2*f.weight

variable {q : V m → Nat} {us : List (U K X m)} {es : Nat → List (E K X m)}
    {vs : List (U K X m)} {d : Nat}

theorem Ordered.tip (o : Ordered q s us es vs d) (k : Nat) (hk : k ≤ d)
    (v : V m) (hv : v ∈ layer us es k) : q v = k := by
  cases k with
  | zero =>
    rw [layer,List.mem_map] at hv
    obtain ⟨u,hu,rfl⟩ := hv
    exact (o.first _ hu).1
  | succ k =>
    rw [layer,List.mem_map] at hv
    obtain ⟨e,he,rfl⟩ := hv
    exact (o.mid k hk e he).2.1

theorem Ordered.schedule (o : Ordered q s us es vs d) :
    Schedule g (a s) (b s) us es vs d := by
  constructor
  · intro k hk e he
    obtain ⟨_,hd,h,w,hs,hi⟩ := o.mid k hk e he
    constructor
    · intro v hv
      have f := o.tip k (by omega) v hv
      exact ⟨linkRule s e h v (by intro eq; subst v; omega), w.beginning v⟩
    · exact fun u hu => ⟨(o.first u hu).2.middle e,hs u hu⟩
    · exact fun i hi' f hf => ⟨(o.mid i (by omega) f hf).2.2.2.1.middle e,hi i hi' f hf⟩
  · intro u hu
    obtain ⟨_,w,hs,hi⟩ := o.last u hu
    exact ⟨fun v _ => ⟨endRule s _ _,w.beginning v⟩,
      fun v hv => ⟨(o.first v hv).2.ending _,hs v hv⟩,
      fun i hi' f hf => ⟨(o.mid i hi' f hf).2.2.2.1.ending _,hi i hi' f hf⟩⟩
  · intro k hk h e he u hu
    obtain ⟨hs,hd,home,w,_⟩ := o.mid k hk e he
    have hi := (o.first u hu).1
    exact ⟨prod (g_pair e home u.1 (by grind) (by grind)).symm
      (a_pair s e _).symm,w.beginning _⟩
  · intro i k hk h e he f hf
    obtain ⟨hs,hd,home,w,_⟩ := o.mid k hk e he
    obtain ⟨is,id,_⟩ := o.mid i (by omega) f hf
    exact ⟨prod (g_pair e home f.dst (by grind) (by grind)).symm
      (g_pair e home f.src (by grind) (by grind)).symm,w.middle _⟩
  · intro h u hu v hv
    obtain ⟨hd,w,_⟩ := o.last u hu
    have hi := (o.first v hv).1
    have e := endAd _ _ _ _ _ (endRule (K:=K) (X:=X) s u.1 v.1)
    rw [ite_eq_right (show u.1 ≠ v.1 by grind)] at e
    exact ⟨(ofZero e).symm,w.beginning _⟩
  · intro i h u hu f hf
    obtain ⟨hd,w,_⟩ := o.last u hu
    obtain ⟨is,id,home,_⟩ := o.mid i (by omega) f hf
    exact ⟨(prod (b_pair s f home u.1).symm
      (g_pair f home u.1 (by grind) (by grind)).symm).symm,w.middle _⟩

theorem Ordered.retained (o : Ordered q s us es vs d) (c : K) (hc : c+c=1)
    (j : Nat) :
    let out := Slices.bracket (M g (a s) us) (Xk g es) d (J g (b s) vs) (Slices.pulse j 1)
    (∀ i, i < j → out (d+i) = 0) ∧
    normalize (Op.scalar c) (d+1) (out (d+j)) = total (result (b s)) (complete us es d vs) := by
  simpa only [mul_one] using Slices.retained _ _ _ _ _ _ _ o.schedule
    (Op.scalar c) (Op.half hc) j 1

#print axioms Ordered.retained
end Graph.Signed



namespace Graph.Signed
open Lean.Grind Lean.Grind.Semiring Graph.Paths

abbrev Reg := Nat → Nat
abbrev Data := Reg × Nat

structure Edit (K C : Type) where
  src : C → C
  c : C → K
  mask : C → Nat

abbrev Atom (K : Type) := Edit K Reg
variable {K : Type} [CommRing K] {m : Nat}

def put (x : Reg) (i v : Nat) : Reg := fun j => if j = i then v else x j

def localEdit (i : Nat) (pull : Nat → Nat) (cost : Nat → K) (offset : Nat → Nat) :
    Atom K := ⟨fun x => put x i (pull (x i)),fun x => cost (x i),fun x => offset (x i)⟩

def unit (i src dst : Nat) (k : K) : Atom K :=
  localEdit i (fun _ => src) (fun u => if u = dst then k else 0) (fun _ => 0)

def Uses (p : Atom K) (S : Nat → Prop) : Prop :=
  (∀ x i, ¬ S i → p.src x i = x i) ∧
  ∀ x y, (∀ i, S i → x i = y i) →
    p.c x = p.c y ∧ p.mask x = p.mask y ∧ ∀ i, S i → p.src x i = p.src y i

def Guard (p : Atom K) (i : Nat) : Prop :=
  ∀ x, p.c x ≠ 0 → x i = 1 ∧ p.src x i = 0

def Compatible (p q : Atom K) : Prop :=
  (∃ S T, Uses p S ∧ Uses q T ∧ ∀ i, S i → ¬ T i) ∨ ∃ i, Guard p i ∧ Guard q i

omit [CommRing K] in
theorem oneSite (i : Nat) (pull : Nat → Nat) (cost : Nat → K) (offset : Nat → Nat) :
    Uses (localEdit i pull cost offset) (· = i) := by
  constructor
  · intro x j h
    simp [localEdit,put,h]
  · intro x y h
    have eq := h i rfl
    refine ⟨congrArg cost eq,congrArg offset eq,?_⟩
    intro j hj; subst j
    simp [localEdit,put,eq]

theorem guardUnit (i : Nat) (k : K) : Guard (unit i 0 1 k) i := by
  intro x h
  simp [unit,localEdit,put] at *
  grind

theorem sites {i j : Nat} (ne : i ≠ j) (f g : Nat → Nat)
    (a b : Nat → K) (u v : Nat → Nat) :
    Compatible (localEdit i f a u) (localEdit j g b v) :=
  .inl ⟨_,_,oneSite ..,oneSite ..,fun _ hi hj => ne (hi.symm.trans hj)⟩

def act (p : Atom K) : A K Data where
  app f x := p.c x.2.2.1 * f (x.1,x.2.1,p.src x.2.2.1,x.2.2.2 ^^^ p.mask x.2.2.1)
  linear _ _ _ := left_distrib ..

omit [CommRing K] in
theorem crossed {p q : Atom K} {S T : Nat → Prop}
    (u : Uses p S) (v : Uses q T) (h : ∀ i, S i → ¬ T i) (x : Reg) :
    p.c (q.src x) = p.c x ∧ p.mask (q.src x) = p.mask x ∧
    q.c (p.src x) = q.c x ∧ q.mask (p.src x) = q.mask x ∧
    p.src (q.src x) = q.src (p.src x) := by
  obtain ⟨a,b,c⟩ := u.2 (q.src x) x (fun i hi => v.1 x i (h i hi))
  obtain ⟨d,e,f⟩ := v.2 (p.src x) x (fun i hi => u.1 x i (fun s => h i s hi))
  refine ⟨a,b,d,e,?_⟩
  funext i
  by_cases hi : S i
  · rw [c i hi,v.1 _ _ (h i hi)]
  · rw [u.1 _ i hi]
    by_cases hj : T i
    · rw [f i hj]
    · rw [v.1 _ _ hj,v.1 _ _ hj,u.1 _ _ hi]

theorem killed {p q : Atom K} {i : Nat} (u : Guard p i) (v : Guard q i) :
    act p * act q = 0 := by
  apply Op.point
  intro f x
  simp only [Op.mul_apply,Op.zero_apply,act]
  by_cases h : p.c x.2.2.1 = 0
  · rw [h,zero_mul]
  · have k : q.c (p.src x.2.2.1) = 0 := by
      apply Classical.byContradiction; intro z
      have a' := (u _ h).2
      have b' := (v _ z).1
      omega
    rw [k,zero_mul,mul_zero]

theorem Compatible.comm {p q : Atom K} (h : Compatible p q) :
    act p * act q = act q * act p := by
  rcases h with ⟨S,T,u,v,d⟩|⟨i,u,v⟩
  · apply Op.point
    intro f x
    obtain ⟨a,b,c,e,t⟩ := crossed u v d x.2.2.1
    simp only [Op.mul_apply,act,a,b,c,e,t,Nat.xor_assoc]
    rw [Nat.xor_comm (p.mask _) (q.mask _),← mul_assoc,← mul_assoc,CommRing.mul_comm (p.c _)]
  · rw [killed u v,killed v u]

theorem twist_mul (e : Bool) (a x : K) : a * twist e x = twist e (a*x) := by
  cases e <;> simp [twist,Ring.mul_neg]

theorem direct (p : Atom K) (s : Mode) : Bare m s (act p) := by
  constructor <;> intro v <;> apply Op.point <;> intro f x
  · exact twist_mul ..
  · cases s with
    | forward => exact twist_mul ..
    | decoder => rfl
  · cases s with
    | forward =>
      simp only [Op.mul_apply,act,b]
      split
      · rfl
      · rw [mul_zero]
    | decoder => exact twist_mul ..

abbrev Payload (K : Type) := List (Atom K)
def weight (w : Payload K) := total act w

def Separated (u v : Payload K) : Prop := ∀ p ∈ u, ∀ q ∈ v, Compatible p q

theorem Separated.comm {u v : Payload K} (h : Separated u v) :
    weight u * weight v = weight v * weight u :=
  commuteLists _ _ _ _ (fun p hp q hq => (h p hp q hq).comm)

theorem bare (s : Mode) (w : Payload K) : Bare m s (weight w) := by
  constructor <;> intro v <;> symm <;> apply commuteTotal <;> intro p _
  · exact ((direct p s).marker v).symm
  · exact ((direct p s).start v).symm
  · exact ((direct p s).finish v).symm

abbrev Pin (K : Type) (m : Nat) := V m × Payload K
abbrev Move (K : Type) (m : Nat) := Edge (V m) (Payload K)

def endPos (u : Pin K m) : U K Data m := (u.1,weight u.2)
def stepPos (e : Move K m) : E K Data m := ⟨e.src,e.dst,weight e.weight⟩

structure Plan (K : Type) (m : Nat) where
  depth : Nat
  first : List (Pin K m)
  moves : Nat → List (Move K m)
  last : List (Pin K m)

namespace Plan
variable (P : Plan K m)
def us := P.first.map endPos
def es (i : Nat) := (P.moves i).map stepPos
def vs := P.last.map endPos

structure Check (q : V m → Nat) : Prop where
  start : ∀ u ∈ P.first, q u.1 = 0
  mid : ∀ k, k < P.depth → ∀ e ∈ P.moves k,
    q e.src = k ∧ q e.dst = k+1 ∧ e.src.1 = e.dst.1 ∧
    (∀ u ∈ P.first, Separated u.2 e.weight) ∧
    ∀ i, i < k → ∀ f ∈ P.moves i, Separated f.weight e.weight
  finish : ∀ u ∈ P.last, q u.1 = P.depth ∧
    (∀ v ∈ P.first, Separated v.2 u.2) ∧
    ∀ i, i < P.depth → ∀ f ∈ P.moves i, Separated f.weight u.2

theorem ordered {q : V m → Nat} (c : P.Check q) (s : Mode) :
    Ordered q s P.us P.es P.vs P.depth := by
  constructor
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact ⟨c.start v hv,bare s _⟩
  · intro k hk e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    obtain ⟨a,b,h,r,t⟩ := c.mid k hk f hf
    refine ⟨a,b,h,bare s _,?_,?_⟩
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact (r v hv).comm
    · intro i hi u hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact (t i hi v hv).comm
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    obtain ⟨d,r,t⟩ := c.finish v hv
    refine ⟨d,bare s _,?_,?_⟩
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact (r w hw).comm
    · intro i hi z hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact (t i hi w hw).comm

theorem retained {q : V m → Nat} (c : P.Check q) (s : Mode) (t : K) (ht : t+t=1)
    (j : Nat) :
    let out := Slices.bracket (M g (a s) P.us) (Xk g P.es) P.depth (J g (b s) P.vs)
      (Slices.pulse j 1)
    (∀ i, i < j → out (P.depth+i) = 0) ∧
    normalize (Op.scalar t) (P.depth+1) (out (P.depth+j)) =
      total (result (b s)) (complete P.us P.es P.depth P.vs) :=
  (P.ordered c s).retained _ ht j

#print axioms retained
end Plan
end Graph.Signed

namespace Graph.Signed
open Lean.Grind Lean.Grind.Semiring Graph.Paths
abbrev Control := Index Reg
abbrev Line (K : Type) := Edit K Control
abbrev Table (K : Type) := List (Line K)
variable {K : Type} [CommRing K] {m : Nat}

def bundle (r : Control) (d : Nat) : Index Data := (r.1,r.2.1,r.2.2,d)
def index (x : Index Data) : Control := (x.1,x.2.1,x.2.2.1)
def execute (p : Line K) : A K Data where
  app f x := p.c (index x) * f (bundle (p.src (index x)) (x.2.2.2 ^^^ p.mask (index x)))
  linear _ _ _ := left_distrib ..

def after (p q : Line K) : Line K :=
  ⟨fun x => q.src (p.src x), fun x => p.c x * q.c (p.src x),
    fun x => p.mask x ^^^ q.mask (p.src x)⟩

theorem chain (p q : Line K) : execute (after p q) = execute p * execute q := by
  apply Op.point
  intro f x
  simp only [Op.mul_apply,execute,after,index,bundle,mul_assoc,Nat.xor_assoc]

def run (t : Table K) := total execute t
def times (t u : Table K) := t.flatMap (fun p => u.map (after p))

theorem append (t u : Table K) : run (t++u) = run t + run u := total_append ..

theorem cons (p : Line K) (t : Table K) : run (p::t) = execute p + run t := rfl

theorem distribute (p : Line K) (u : Table K) :
    run (u.map (after p)) = execute p * run u := by
  induction u with
  | nil => exact (mul_zero _).symm
  | cons q u ih => rw [List.map_cons,cons,chain,ih,cons,left_distrib]

theorem times_run (t u : Table K) : run (times t u) = run t * run u := by
  unfold times
  induction t with
  | nil => exact (zero_mul _).symm
  | cons p t ih => rw [List.flatMap_cons,append,distribute,ih,cons,right_distrib]

def pure (p : Line K) := [p]
theorem pure_run (p : Line K) : run (pure p) = execute p :=
  add_zero _

def lift (p : Atom K) : Line K :=
  ⟨fun x => (x.1,x.2.1,p.src x.2.2),fun x => p.c x.2.2,fun x => p.mask x.2.2⟩

theorem payload (w : Payload K) : run (w.map lift) = weight w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [List.map_cons,cons,ih]
    rfl

def G (v : V m) : Line K :=
  ⟨fun x => (mark v x.1,x.2),fun x => twist (Bits.beforeBit (x.1 v.1) v.2.val) 1,fun _ => 0⟩

def S (s : Mode) (v : V m) : Line K :=
  ⟨id,fun x => match s with
    | .forward => twist (x.2.1 v.1) 1
    | .decoder => 1,fun _ => 0⟩

def B (s : Mode) (v : V m) : Line K :=
  match s with
  | .forward => ⟨fun x => (x.1,Bits.flip x.2.1 v.1,x.2.2),
      fun x => if x.2.1 v.1 then 1 else 0,fun _ => 0⟩
  | .decoder => ⟨id,fun x => twist (Bits.beforeBit (x.1 v.1) m) 1,fun _ => 0⟩

theorem sign_one (e : Bool) (x : K) : twist e 1 * x = twist e x := by
  cases e <;> simp [twist,Ring.neg_mul,one_mul]

theorem G_eq (v : V m) : execute (G v) = (g v : A K Data) := by
  apply Op.point; intro f x
  simp [execute,G,g,index,bundle,sign_one]

theorem S_eq (s : Mode) (v : V m) : execute (S s v) = (a s v : A K Data) := by
  apply Op.point; intro f x
  cases s <;> simp [execute,S,a,index,bundle,sign_one,one_mul]

theorem B_eq (s : Mode) (v : V m) : execute (B s v) = (b s v : A K Data) := by
  apply Op.point; intro f x
  cases s <;> simp [execute,B,b,index,bundle,sign_one]
  split <;> simp [one_mul,zero_mul]

def beginTable (s : Mode) (u : Pin K m) :=
  times (pure (after (G u.1) (S s u.1))) (u.2.map lift)
def stepTable (e : Move K m) :=
  times (pure (after (G e.dst) (G e.src))) (e.weight.map lift)
def endTable (s : Mode) (u : Pin K m) :=
  times (pure (after (B s u.1) (G u.1))) (u.2.map lift)

theorem starts (s : Mode) (u : Pin K m) :
    run (beginTable s u) = startOp g (a s) (endPos u) := by
  rw [beginTable,times_run,pure_run,chain,G_eq,S_eq,payload]; rfl
theorem steps (e : Move K m) : run (stepTable e) = linkOp g (stepPos e) := by
  rw [stepTable,times_run,pure_run,chain,G_eq,G_eq,payload]; rfl
theorem ends (s : Mode) (u : Pin K m) :
    run (endTable s u) = endOp g (b s) (endPos u) := by
  rw [endTable,times_run,pure_run,chain,B_eq,G_eq,payload]; rfl

theorem batch {I J : Type} (xs : List I) (f : I → Table K) (p : I → J)
    (r : J → A K Data) (h : ∀ i, run (f i) = r (p i)) :
    run (xs.flatMap f) = total r (xs.map p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,append,h,ih,List.map_cons,total]

namespace Plan
variable (P : Plan K m)

def init (s : Mode) := P.first.flatMap (beginTable s)
def link (i : Nat) := (P.moves i).flatMap stepTable
def exit (s : Mode) := P.last.flatMap (endTable s)

theorem init_eq (s : Mode) : run (P.init s) = M g (a s) P.us :=
  batch _ _ endPos _ (starts s)

theorem link_eq (i : Nat) : run (P.link i) = Xk g P.es i :=
  batch _ _ stepPos _ steps

theorem exit_eq (s : Mode) : run (P.exit s) = J g (b s) P.vs :=
  batch _ _ endPos _ (ends s)

theorem tables {q : V m → Nat} (c : P.Check q) (s : Mode) (t : K) (ht : t+t=1)
    (j : Nat) :
    let out := Slices.bracket (run (P.init s)) (fun i => run (P.link i))
      P.depth (run (P.exit s)) (Slices.pulse j 1)
    (∀ i, i < j → out (P.depth+i) = 0) ∧
    normalize (Op.scalar t) (P.depth+1) (out (P.depth+j)) =
      total (result (b s)) (complete P.us P.es P.depth P.vs) := by
  rw [init_eq,exit_eq,funext P.link_eq]
  exact P.retained c s t ht j

#print axioms tables
end Plan
end Graph.Signed
end
