
set_option autoImplicit true
set_option maxHeartbeats 800000

section
/-!
# `LinCert`: compact reflective certificates for linear ℕ/ℤ arithmetic

A contradiction among linear (in)equalities is proved by one application of `LinCert.unsat`:
the hypotheses are passed unchanged (their types are definitionally `C.denote` of reified data),
and a Farkas certificate (natural multipliers) is checked by evaluation (`Eq.refl true`).
Proof size is linear in the size of the hypotheses used, instead of omega's
normalisation-chain certificates.
-/

namespace LinCert

/-- ℕ-valued linear expressions over ℕ atoms. -/
inductive N where
  | atom (i : Nat)
  | lit (k : Nat)
  | add (a b : N)
  | mul (k : Nat) (a : N)
  | mulR (a : N) (k : Nat)

/-- ℤ-valued linear expressions over ℤ atoms and casts of ℕ expressions. -/
inductive Z where
  | atom (i : Nat)
  | lit (k : Int)
  | add (a b : Z)
  | sub (a b : Z)
  | neg (a : Z)
  | mul (k : Int) (a : Z)
  | mulR (a : Z) (k : Int)
  | cast (a : N)

def N.denote (ρ : List Nat) : N → Nat
  | .atom i => ρ.getD i 0
  | .lit k => k
  | .add a b => a.denote ρ + b.denote ρ
  | .mul k a => k * a.denote ρ
  | .mulR a k => a.denote ρ * k

def Z.denote (σ : List Int) (ρ : List Nat) : Z → Int
  | .atom i => σ.getD i 0
  | .lit k => k
  | .add a b => a.denote σ ρ + b.denote σ ρ
  | .sub a b => a.denote σ ρ - b.denote σ ρ
  | .neg a => -a.denote σ ρ
  | .mul k a => k * a.denote σ ρ
  | .mulR a k => a.denote σ ρ * k
  | .cast a => ((a.denote ρ : Nat) : Int)

/-- Atomic facts. -/
inductive C where
  | zle (a b : Z) | zlt (a b : Z) | zeq (a b : Z) | znle (a b : Z) | znlt (a b : Z)
  | nle (a b : N) | nlt (a b : N) | neq (a b : N) | nnle (a b : N) | nnlt (a b : N)

def C.denote (σ : List Int) (ρ : List Nat) : C → Prop
  | .zle a b => a.denote σ ρ ≤ b.denote σ ρ
  | .zlt a b => a.denote σ ρ < b.denote σ ρ
  | .zeq a b => a.denote σ ρ = b.denote σ ρ
  | .znle a b => ¬ a.denote σ ρ ≤ b.denote σ ρ
  | .znlt a b => ¬ a.denote σ ρ < b.denote σ ρ
  | .nle a b => a.denote ρ ≤ b.denote ρ
  | .nlt a b => a.denote ρ < b.denote ρ
  | .neq a b => a.denote ρ = b.denote ρ
  | .nnle a b => ¬ a.denote ρ ≤ b.denote ρ
  | .nnlt a b => ¬ a.denote ρ < b.denote ρ

def All (σ : List Int) (ρ : List Nat) : List C → Prop
  | [] => True
  | c :: cs => c.denote σ ρ ∧ All σ ρ cs

/-! ## Nat-only checker

Linear forms have natural coefficients; subtraction and negation are handled by keeping a
positive and a negative form (`S`), so the kernel evaluates `check` with `Nat.add`, `Nat.mul`,
`Nat.ble`, `Nat.beq` on literals only (GMP-accelerated), never with `Int` or `Decidable` instances. -/

def ladd : List Nat → List Nat → List Nat
  | [], l => l
  | a :: as, [] => a :: as
  | a :: as, b :: bs => Nat.add a b :: ladd as bs

def lscale (k : Nat) : List Nat → List Nat
  | [] => []
  | a :: as => Nat.mul k a :: lscale k as

def dot : List Nat → List Int → Int
  | a :: as, x :: xs => (a : Int) * x + dot as xs
  | _, _ => 0

def single : Nat → Nat → List Nat
  | 0, c => [c]
  | Nat.succ i, c => 0 :: single i c

/-- `a ≤ b` coefficientwise (missing entries are `0`). -/
def lle : List Nat → List Nat → Bool
  | [], _ => true
  | a :: as, [] => Nat.beq a 0 && lle as []
  | a :: as, b :: bs => Nat.ble a b && lle as bs

def allz : List Nat → Bool
  | [] => true
  | b :: bs => Nat.beq b 0 && allz bs

/-- equality of coefficient lists (missing entries are `0`). -/
def lbeq : List Nat → List Nat → Bool
  | [], bs => allz bs
  | a :: as, [] => Nat.beq a 0 && lbeq as []
  | a :: as, b :: bs => Nat.beq a b && lbeq as bs

theorem dot_nil_left (xs : List Int) : dot [] xs = 0 := by cases xs <;> rfl

theorem dot_nil_right : ∀ (p : List Nat), dot p [] = 0
  | [] => rfl
  | _ :: _ => rfl

theorem dot_ladd : ∀ (p q : List Nat) (xs : List Int), dot (ladd p q) xs = dot p xs + dot q xs
  | [], q, xs => by simp [ladd, dot_nil_left]
  | a :: as, [], xs => by simp [ladd, dot_nil_left]
  | a :: as, b :: bs, [] => by simp [ladd, dot]
  | a :: as, b :: bs, x :: xs => by
    simp only [ladd, dot, dot_ladd as bs xs, Nat.add_eq, Int.natCast_add, Int.add_mul]; omega

theorem dot_lscale : ∀ (k : Nat) (p : List Nat) (xs : List Int), dot (lscale k p) xs = (k : Int) * dot p xs
  | k, [], xs => by simp [lscale, dot_nil_left]
  | k, a :: as, [] => by simp [lscale, dot]
  | k, a :: as, x :: xs => by
    simp only [lscale, dot, dot_lscale k as xs, Nat.mul_eq, Int.natCast_mul, Int.mul_add, Int.mul_assoc]

theorem dot_single : ∀ (i c : Nat) (xs : List Int), dot (single i c) xs = (c : Int) * xs.getD i 0
  | 0, c, [] => by simp [single, dot]
  | 0, c, x :: xs => by simp [single, dot]
  | i + 1, c, [] => by simp [single, dot]
  | i + 1, c, x :: xs => by simp [single, dot, dot_single i c xs]

theorem dot_nonneg : ∀ (p : List Nat) (xs : List Int), (∀ x ∈ xs, 0 ≤ x) → 0 ≤ dot p xs
  | [], xs, _ => by rw [dot_nil_left]; exact Int.le_refl 0
  | a :: as, [], _ => Int.le_refl 0
  | a :: as, x :: xs, hx => by
    have h1 := Int.mul_nonneg (Int.natCast_nonneg a) (hx x (List.mem_cons_self ..))
    have h2 := dot_nonneg as xs (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    simp only [dot]; omega

theorem allz_dot : ∀ (p : List Nat) (xs : List Int), allz p = true → dot p xs = 0
  | [], xs, _ => dot_nil_left xs
  | b :: bs, [], _ => rfl
  | b :: bs, x :: xs, h => by
    simp only [allz, Bool.and_eq_true] at h
    have hb := Nat.eq_of_beq_eq_true h.1
    have := allz_dot bs xs h.2
    simp only [dot, hb, this]; simp

theorem lbeq_dot : ∀ (a b : List Nat) (xs : List Int), lbeq a b = true → dot a xs = dot b xs
  | [], bs, xs, h => by rw [dot_nil_left, allz_dot bs xs h]
  | a :: as, [], [], h => rfl
  | a :: as, [], x :: xs, h => by
    simp only [lbeq, Bool.and_eq_true] at h
    have ha := Nat.eq_of_beq_eq_true h.1
    have := lbeq_dot as [] xs h.2
    simp only [dot, ha] at this ⊢; omega
  | a :: as, b :: bs, [], h => rfl
  | a :: as, b :: bs, x :: xs, h => by
    simp only [lbeq, Bool.and_eq_true] at h
    have hab := Nat.eq_of_beq_eq_true h.1
    have := lbeq_dot as bs xs h.2
    simp only [dot, hab] at this ⊢; omega

theorem lle_dot : ∀ (a b : List Nat) (xs : List Int), lle a b = true → (∀ x ∈ xs, 0 ≤ x) →
    dot a xs ≤ dot b xs
  | [], b, xs, _, hx => by rw [dot_nil_left]; exact dot_nonneg b xs hx
  | a :: as, [], [], h, hx => Int.le_refl _
  | a :: as, [], x :: xs, h, hx => by
    simp only [lle, Bool.and_eq_true] at h
    have ha := Nat.eq_of_beq_eq_true h.1
    have := lle_dot as [] xs h.2 (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    simp only [dot, ha] at this ⊢; omega
  | a :: as, b :: bs, [], h, hx => Int.le_refl _
  | a :: as, b :: bs, x :: xs, h, hx => by
    simp only [lle, Bool.and_eq_true] at h
    have hab := Nat.le_of_ble_eq_true h.1
    have := lle_dot as bs xs h.2 (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    have h1 : (a : Int) * x ≤ (b : Int) * x :=
      Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hab) (hx x (List.mem_cons_self ..))
    simp only [dot] at this ⊢; omega

/-- natural-coefficient form `c + z·σ + n·ρ`. -/
structure V where
  c : Nat
  z : List Nat
  n : List Nat

def V.zero : V := ⟨0, [], []⟩
def V.add (p q : V) : V := ⟨Nat.add p.c q.c, ladd p.z q.z, ladd p.n q.n⟩
def V.scale (k : Nat) (p : V) : V := ⟨Nat.mul k p.c, lscale k p.z, lscale k p.n⟩
def V.eval (σ : List Int) (ρ : List Nat) (p : V) : Int :=
  (p.c : Int) + dot p.z σ + dot p.n (ρ.map (fun x : Nat => (x : Int)))

theorem V.eval_zero (σ ρ) : V.zero.eval σ ρ = 0 := by
  simp [V.eval, V.zero, dot_nil_left]

theorem V.eval_add (σ ρ) (p q : V) : (p.add q).eval σ ρ = p.eval σ ρ + q.eval σ ρ := by
  simp only [V.eval, V.add, dot_ladd, Nat.add_eq, Int.natCast_add]; omega

theorem V.eval_scale (σ ρ) (k : Nat) (p : V) : (p.scale k).eval σ ρ = (k : Int) * p.eval σ ρ := by
  simp only [V.eval, V.scale, dot_lscale, Nat.mul_eq, Int.natCast_mul, Int.mul_add]

theorem getD_map_cast : ∀ (ρ : List Nat) (i : Nat),
    (ρ.map (fun x : Nat => (x : Int))).getD i 0 = ((ρ.getD i 0 : Nat) : Int)
  | [], i => by simp only [List.map_nil, List.getD_nil]; rfl
  | x :: xs, 0 => rfl
  | x :: xs, i + 1 => getD_map_cast xs i

def N.toV : N → V
  | .atom i => ⟨0, [], single i 1⟩
  | .lit k => ⟨k, [], []⟩
  | .add a b => a.toV.add b.toV
  | .mul k a => a.toV.scale k
  | .mulR a k => a.toV.scale k

theorem N.eval_toV (σ ρ) : ∀ a : N, a.toV.eval σ ρ = ((a.denote ρ : Nat) : Int)
  | .atom i => by
    simp only [N.toV, V.eval, dot_nil_left, dot_single, N.denote]; rw [getD_map_cast]; omega
  | .lit k => by simp [N.toV, V.eval, dot_nil_left, N.denote]
  | .add a b => by simp [N.toV, V.eval_add, N.eval_toV σ ρ a, N.eval_toV σ ρ b, N.denote]
  | .mul k a => by simp [N.toV, V.eval_scale, N.eval_toV σ ρ a, N.denote]
  | .mulR a k => by simp [N.toV, V.eval_scale, N.eval_toV σ ρ a, N.denote, Int.mul_comm]

/-- a signed form: value `p - q`. -/
structure S where
  p : V
  q : V

def S.val (σ : List Int) (ρ : List Nat) (s : S) : Int := s.p.eval σ ρ - s.q.eval σ ρ

def scaleZ (k : Int) (x : S) : S :=
  match k with
  | .ofNat m => ⟨x.p.scale m, x.q.scale m⟩
  | .negSucc m => ⟨x.q.scale (Nat.succ m), x.p.scale (Nat.succ m)⟩

theorem scaleZ_val (σ ρ) (k : Int) (x : S) : (scaleZ k x).val σ ρ = k * x.val σ ρ := by
  cases k with
  | ofNat m => simp only [scaleZ, S.val, V.eval_scale, Int.ofNat_eq_natCast]; rw [Int.mul_sub]
  | negSucc m =>
    simp only [scaleZ, S.val, V.eval_scale, Int.negSucc_eq, Int.natCast_succ, Int.neg_mul,
      Int.add_mul, Int.mul_sub, Int.one_mul]; omega

def N.toS (a : N) : S := ⟨a.toV, V.zero⟩

def Z.toS : Z → S
  | .atom i => ⟨⟨0, single i 1, []⟩, V.zero⟩
  | .lit k =>
    match k with
    | .ofNat m => ⟨⟨m, [], []⟩, V.zero⟩
    | .negSucc m => ⟨V.zero, ⟨Nat.succ m, [], []⟩⟩
  | .add a b => ⟨a.toS.p.add b.toS.p, a.toS.q.add b.toS.q⟩
  | .sub a b => ⟨a.toS.p.add b.toS.q, a.toS.q.add b.toS.p⟩
  | .neg a => ⟨a.toS.q, a.toS.p⟩
  | .mul k a => scaleZ k a.toS
  | .mulR a k => scaleZ k a.toS
  | .cast a => a.toS

theorem N.val_toS (σ ρ) (a : N) : a.toS.val σ ρ = ((a.denote ρ : Nat) : Int) := by
  simp only [N.toS, S.val, V.eval_zero, N.eval_toV]; omega

theorem Z.val_toS (σ ρ) : ∀ a : Z, a.toS.val σ ρ = a.denote σ ρ
  | .atom i => by simp [Z.toS, S.val, V.eval, V.zero, dot_nil_left, dot_single, Z.denote]
  | .lit k => by
    cases k with
    | ofNat m => simp [Z.toS, S.val, V.eval, V.zero, dot_nil_left, Z.denote]
    | negSucc m =>
      simp [Z.toS, S.val, V.eval, V.zero, dot_nil_left, Z.denote, Int.negSucc_eq]
  | .add a b => by
    simp only [Z.toS, S.val, V.eval_add, Z.denote]
    have h1 := Z.val_toS σ ρ a; have h2 := Z.val_toS σ ρ b; simp only [S.val] at h1 h2; omega
  | .sub a b => by
    simp only [Z.toS, S.val, V.eval_add, Z.denote]
    have h1 := Z.val_toS σ ρ a; have h2 := Z.val_toS σ ρ b; simp only [S.val] at h1 h2; omega
  | .neg a => by
    simp only [Z.toS, S.val, Z.denote]
    have h1 := Z.val_toS σ ρ a; simp only [S.val] at h1; omega
  | .mul k a => by simp only [Z.toS, scaleZ_val, Z.val_toS σ ρ a, Z.denote]
  | .mulR a k => by simp only [Z.toS, scaleZ_val, Z.val_toS σ ρ a, Z.denote, Int.mul_comm]
  | .cast a => by simp only [Z.toS, N.val_toS, Z.denote]

/-- `l ≤ r` -/
structure I where
  l : V
  r : V

def I.holds (σ : List Int) (ρ : List Nat) (q : I) : Prop := q.l.eval σ ρ ≤ q.r.eval σ ρ

def V.one : V := ⟨1, [], []⟩

/-- `a ≤ b` -/
def S.le (a b : S) : I := ⟨a.p.add b.q, b.p.add a.q⟩
/-- `a < b` -/
def S.lt (a b : S) : I := ⟨(a.p.add b.q).add V.one, b.p.add a.q⟩

theorem S.le_sound (σ ρ) (a b : S) (h : a.val σ ρ ≤ b.val σ ρ) : (a.le b).holds σ ρ := by
  simp only [S.le, I.holds, V.eval_add]; simp only [S.val] at h; omega

theorem S.lt_sound (σ ρ) (a b : S) (h : a.val σ ρ < b.val σ ρ) : (a.lt b).holds σ ρ := by
  have h1 : V.one.eval σ ρ = 1 := by simp [V.eval, V.one, dot_nil_left]
  simp only [S.lt, I.holds, V.eval_add, h1]; simp only [S.val] at h; omega

/-- each fact as a list of inequalities `l ≤ r`. -/
def C.ineqs : C → List I
  | .zle a b => [a.toS.le b.toS]
  | .zlt a b => [a.toS.lt b.toS]
  | .zeq a b => [a.toS.le b.toS, b.toS.le a.toS]
  | .znle a b => [b.toS.lt a.toS]
  | .znlt a b => [b.toS.le a.toS]
  | .nle a b => [a.toS.le b.toS]
  | .nlt a b => [a.toS.lt b.toS]
  | .neq a b => [a.toS.le b.toS, b.toS.le a.toS]
  | .nnle a b => [b.toS.lt a.toS]
  | .nnlt a b => [b.toS.le a.toS]

theorem C.sound (σ ρ) (c : C) (h : c.denote σ ρ) : ∀ q ∈ c.ineqs, q.holds σ ρ := by
  intro q hq
  cases c <;> simp only [C.ineqs, List.mem_cons, List.mem_nil_iff, or_false] at hq <;>
    simp only [C.denote] at h
  all_goals first
    | (subst hq; first
        | exact S.le_sound σ ρ _ _ (by simp only [Z.val_toS, N.val_toS]; omega)
        | exact S.lt_sound σ ρ _ _ (by simp only [Z.val_toS, N.val_toS]; omega))
    | (rcases hq with hq | hq <;> subst hq <;>
        first
        | exact S.le_sound σ ρ _ _ (by simp only [Z.val_toS, N.val_toS]; omega)
        | exact S.lt_sound σ ρ _ _ (by simp only [Z.val_toS, N.val_toS]; omega))

def ineqsOf : List C → List I
  | [] => []
  | c :: cs => c.ineqs ++ ineqsOf cs

theorem All.sound (σ ρ) : ∀ cs : List C, All σ ρ cs → ∀ q ∈ ineqsOf cs, q.holds σ ρ
  | [], _, q, hq => by simp [ineqsOf] at hq
  | c :: cs, ⟨hc, hcs⟩, q, hq => by
    simp only [ineqsOf, List.mem_append] at hq
    rcases hq with hq | hq
    · exact C.sound σ ρ c hc q hq
    · exact All.sound σ ρ cs hcs q hq

def comb : List I → List Nat → I
  | q :: qs, m :: ms => ⟨(q.l.scale m).add (comb qs ms).l, (q.r.scale m).add (comb qs ms).r⟩
  | _, _ => ⟨V.zero, V.zero⟩

theorem comb_le (σ ρ) : ∀ (qs : List I) (ms : List Nat), (∀ q ∈ qs, q.holds σ ρ) →
    (comb qs ms).holds σ ρ
  | [], ms, _ => by cases ms <;> simp [comb, I.holds, V.eval_zero]
  | q :: qs, [], _ => by simp [comb, I.holds, V.eval_zero]
  | q :: qs, m :: ms, h => by
    simp only [comb, I.holds, V.eval_add, V.eval_scale]
    have h1 := h q (List.mem_cons_self ..)
    have h2 := comb_le σ ρ qs ms (fun q' hq => h q' (List.mem_cons_of_mem _ hq))
    simp only [I.holds] at h1 h2
    have h3 : (m : Int) * q.l.eval σ ρ ≤ (m : Int) * q.r.eval σ ρ :=
      Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg m)
    omega

def good (q : I) : Bool :=
  Nat.ble (Nat.succ q.r.c) q.l.c && lbeq q.l.z q.r.z && lle q.r.n q.l.n

def check (cs : List C) (cert : List Nat) : Bool := good (comb (ineqsOf cs) cert)

theorem good_lt (σ ρ) (q : I) (h : good q = true) : q.r.eval σ ρ < q.l.eval σ ρ := by
  simp only [good, Bool.and_eq_true] at h
  have h0 := Nat.le_of_ble_eq_true h.1.1
  have h1 := lbeq_dot _ _ σ h.1.2
  have h2 := lle_dot _ _ (ρ.map (fun x : Nat => (x : Int))) h.2 (by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨y, -, rfl⟩ := hx; exact Int.natCast_nonneg y)
  have h3 : (q.r.c : Int) + 1 ≤ q.l.c := by exact_mod_cast h0
  simp only [V.eval]; omega

theorem unsat (σ : List Int) (ρ : List Nat) (cs : List C) (cert : List Nat)
    (h : All σ ρ cs) (hc : check cs cert = true) : False := by
  have h1 := comb_le σ ρ (ineqsOf cs) cert (All.sound σ ρ cs h)
  have h2 := good_lt σ ρ _ hc
  simp only [I.holds] at h1; omega

end LinCert

namespace LinCert
/-! ## Side facts for non-linear atoms (introduced on demand by the tactic) -/
theorem sub_cases (a b : Nat) : (b ≤ a ∧ a - b + b = a) ∨ (a < b ∧ a - b = 0) := by
  by_cases h : b ≤ a
  · exact Or.inl ⟨h, Nat.sub_add_cancel h⟩
  · exact Or.inr ⟨Nat.lt_of_not_le h, Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_le h))⟩
theorem sub_ge (a b : Nat) : a ≤ a - b + b := by omega
theorem sub_le (a b : Nat) : a - b ≤ a := by omega
theorem toNat_ge (x : Int) : x ≤ ((x.toNat : Nat) : Int) := Int.self_le_toNat x
theorem div_lb (x k : Nat) : k * (x / k) ≤ x := Nat.mul_div_le x k
theorem div_ub (x k : Nat) (h : 0 < k) : x < k * (x / k) + k := by
  have := Nat.div_add_mod x k; have := Nat.mod_lt x h; omega
theorem mod_eq (x k : Nat) : x % k + k * (x / k) = x := Nat.mod_add_div x k
theorem mod_lt (x k : Nat) (h : 0 < k) : x % k < k := Nat.mod_lt x h
theorem min_cases (a b : Nat) : (min a b = a ∧ a ≤ b) ∨ (min a b = b ∧ b ≤ a) := by omega
theorem max_cases (a b : Nat) : (max a b = a ∧ b ≤ a) ∨ (max a b = b ∧ a ≤ b) := by omega
theorem zmin_cases (a b : Int) : (min a b = a ∧ a ≤ b) ∨ (min a b = b ∧ b ≤ a) := by omega
theorem zmax_cases (a b : Int) : (max a b = a ∧ b ≤ a) ∨ (max a b = b ∧ a ≤ b) := by omega
theorem toNat_cases (x : Int) : (((x.toNat : Nat) : Int) = x ∧ 0 ≤ x) ∨ (x < 0 ∧ x.toNat = 0) := by omega
theorem emod_eq (x k : Int) : x % k + k * (x / k) = x := by have := Int.emod_add_mul_ediv x k; omega
theorem emod_nonneg (x k : Int) (h : 0 < k) : 0 ≤ x % k := Int.emod_nonneg x (by omega)
theorem emod_lt (x k : Int) (h : 0 < k) : x % k < k := Int.emod_lt_of_pos x h
end LinCert

end
