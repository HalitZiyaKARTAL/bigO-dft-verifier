import Submission.Sharp.CShareSpace

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 2048

/-! # Solving the call-count recurrence -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {Y : Type} {n p q d : ℕ}
variable [Fintype Y] {u v : ℕ}
attribute [local irreducible] digit rounds count

def fee (Y : Type) [Fintype Y] := 256 * (coeff Y + 4)

def profile (q n : ℕ) := 2*65536^n + q*2048^n

theorem increment_le (d : ℕ) (h : p ≤ u+1) :
    increment Y p d ≤ fee Y*(u+1) + 2048*d := by
  rw [increment,joined,fee]
  have t := Nat.mul_le_mul_left (coeff Y) h
  nlinarith

theorem profile_step (q n : ℕ) :
    65536^(n+1) + 2048*profile q n ≤ profile q (n+1) := by
  simp only [profile,pow_succ]
  rw [←Nat.mul_assoc q (2048^n) 2048]
  omega

theorem geometric_step (n : ℕ) : 1 + 2048*4096^n ≤ 4096^(n+1) := by
  rw [pow_succ]
  have h : 0 < 4096^n := by positivity
  omega

theorem bill_bound (f : ℕ → ℕ) (n : ℕ)
    (base : f q ≤ u*q+v+1)
    (step : ∀ i < n, f (digit^(i+1)) ≤ u*65536^(i+1)+v+1) :
    bill Y q f n ≤ fee Y*u*profile q n + fee Y*(v+1)*4096^n := by
  induction n with
  | zero =>
    refine (increment_le 0 base).trans ?_
    simp only [profile,pow_zero,mul_one,mul_zero]
    nlinarith [Nat.zero_le (fee Y*u)]

  | succ n ih =>
    rw [bill]
    have t := ih (fun i hi => step i (by omega))
    calc
      _ ≤ fee Y*(u*65536^(n+1)+v+1) + 2048 * bill Y q f n :=
        increment_le _ (step n (by omega))
      _ ≤ fee Y*(u*65536^(n+1)+v+1) + 2048 *
          (fee Y*u*profile q n + fee Y*(v+1)*4096^n) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ t) _
      _ = fee Y*u*(65536^(n+1) + 2048*profile q n) +
          fee Y*(v+1)*(1 + 2048*4096^n) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ (profile_step _ _))
        (Nat.mul_le_mul_left _ (geometric_step _))
end
end Sharp.Abel.Shared

/-! # Explicit height estimates for sparse calls and inverse scalars -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {Y : Type} {q b k d m : ℕ}
open Sharp.Abel.Cell Branch
variable {R : Type} [Fintype Y] [Fintype R]
  {M τ x y c : ℕ}
attribute [local irreducible] digit rounds count tower

theorem depth_bound (hq : q+2 ≤ M) (hx : x ≤ M) (ht : τ ≤ M)
    (hh : load Y ≤ q) (hr : Block.price R ≤ q)
    (hm : m ≤ tower 1 M) (hk : k ≤ tower 3 M) :
    depth Y R q (k*m) τ x ≤ tower 60 M := by
  have q0 : q ≤ tower 0 M := (show q ≤ M by omega).trans (tower.input 0 _)
  have a := (show 1 ≤ M by omega).trans (tower.input 0 _)
  have b := (show 2 ≤ M by omega).trans (tower.input 0 _)
  have t := ht.trans (tower.input 0 _)
  have u := hx.trans (tower.input 0 _)
  have g : weightCap q R ≤ tower 38 M := by
    exact tower.add' (tower.add' (tower.mono 36 hq) a)
      (tower.mul' q0 (hr.trans q0))
  have v := tower.mul' hk hm
  have z : budget Y q ≤ tower 5 M := tower.pow' b (tower.mul' (hh.trans q0) q0)
  have w := tower.add' (tower.add' (tower.mul' (tower.mul' q0 q0) (tower.add' v v)) g) g
  have y := tower.add' (tower.add' (tower.add' t w) t) a
  have f := tower.mul' z (tower.add' (tower.mul' u y) a)
  exact (tower.mul' (tower.add' t a) (tower.add' f a)).trans (tower.depth _ (by decide))

theorem lift_depth_bound (hq : q+2 ≤ M) (hx : x ≤ M) (ht : τ ≤ M)
    (hh : load Y ≤ q) (hr : Block.price R ≤ q)
    (hm : m ≤ 2^(q/4)) (hd : d ≤ 2^b) (hb : b ≤ M) (hk : k ≤ tower 3 M) :
    liftDepth Y R q d m τ x k ≤ tower 61 M := by
  have q0 : q ≤ tower 0 M := (show q ≤ M by omega).trans (tower.input 0 _)
  have a := (show 1 ≤ M by omega).trans (tower.input 0 _)
  have m1 : m ≤ tower 1 M := by
    rw [tower_succ,tower_zero]
    exact hm.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have d1 : d ≤ tower 1 M := by
    rw [tower_succ,tower_zero]
    exact hd.trans (Nat.pow_le_pow_right (by decide) hb)
  have g := depth_bound hq hx ht hh hr m1 hk
  have w := tower.add' (tower.mul' (tower.mul' q0 q0) (tower.pow' d1 hk)) a
  exact tower.add' g w

theorem total_depth (hq : 4096 ≤ q) (hg : digit ≤ q) (he : fee Y ≤ q)
    (hh : load Y ≤ q) (hr : Block.price R ≤ q) (hm : m ≤ 2^(q/4)) (hd : d ≤ 2^b)
    (hc : 80 ≤ c) :
    bill Y q (liftDepth Y R q d m τ x) (rounds q) ≤ ceiling c q b x y τ := by
  let M := q+b+x+y+τ+2
  have h : q+2 ≤ M := by unfold M;omega
  have q0 : q ≤ tower 0 M := (show q ≤ M by omega).trans (tower.input 0 _)
  have a := (show 1 ≤ M by omega).trans (tower.input 0 _)
  have u (k : ℕ) (e : k ≤ tower 3 M) :
      liftDepth Y R q d m τ x k ≤ tower 61 M :=
    lift_depth_bound h (by unfold M;omega) (by unfold M;omega) hh hr hm hd
      (by unfold M;omega) e
  have r := rounds_bound (q:=q) (by omega)
  have t := u q (q0.trans (tower.depth _ (by decide)))
  have s (i : ℕ) (hi : i < rounds q) :=
    u (digit^(i+1)) (tower.pow' (hg.trans q0) ((show i+1 ≤ q by omega).trans q0))

  have w := bill_bound (Y:=Y) (q:=q) (u:=0) (v:=tower 61 M)
    (liftDepth Y R q d m τ x) (rounds q)
    (by rw [zero_mul,zero_add];exact t.trans (Nat.le_succ _))
    (fun i hi => by rw [zero_mul,zero_add];exact (s i hi).trans (Nat.le_succ _))
  rw [mul_zero,zero_mul,zero_add] at w
  have e := tower.pow' (hq.trans q0) ((show rounds q ≤ q by omega).trans q0)
  apply w.trans
  have v := tower.mul' (tower.mul' (he.trans q0) (tower.add' (le_refl (tower 61 M)) a)) e
  exact v.trans (tower.depth M (le_trans (by decide) hc))
end
end Sharp.Abel.Shared

/-! # Root transform and sparse prices -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {Y : Type} {p q b k : ℕ}
variable [Fintype Y] {c L₀ A : ℕ}
attribute [local irreducible] digit rounds count

theorem profile_top (h : 1 ≤ q) :
    profile q (rounds q) ≤ 3*65536^(rounds q) := by
  have a : q * 2048^(rounds q) ≤ 65536^(rounds q) := by
    apply (Nat.mul_le_mul_right _ (rounds_two h)).trans
    rw [←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  rw [profile]
  omega

theorem transform_top (h : 1 ≤ q) (v : 1 ≤ b) (k : 6*fee Y ≤ c) :
    fee Y*(L₀*unitRoot q b)*profile q (rounds q) ≤
      c*(L₀*((width q b 0).sqrt+1)) := by
  have e : width q b 0 = widthAt q b (digit^(rounds q)) := by
    rw [width,count_top,widthAt]
  rw [e]
  calc
    _ ≤ fee Y*(L₀*unitRoot q b)*(3*65536^(rounds q)) :=
      Nat.mul_le_mul_left _ (profile_top h)
    _ = 3*fee Y*(L₀*(unitRoot q b * 65536^(rounds q))) := by ring
    _ ≤ 3*fee Y*(L₀*(2*((widthAt q b (digit^(rounds q))).sqrt+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (width_back h v _))
    _ = 6*fee Y*(L₀*((widthAt q b (digit^(rounds q))).sqrt+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ k

theorem sparse_top (h : 1 ≤ q) (k : fee Y ≤ q) (g : 25 ≤ c) :
    fee Y*(A+1)*4096^(rounds q) ≤ (q+1)^c*(A+1) := by
  have p : 4096^(rounds q) ≤ (q+1)^24 := by
    rw [show (4096:ℕ) = 2^12 from by decide,←pow_mul,Nat.mul_comm 12,pow_mul,
      show (24:ℕ) = 2*12 from rfl,pow_mul]
    exact Nat.pow_le_pow_left (rounds_square h) _
  rw [Nat.mul_right_comm]
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul (k.trans (Nat.le_succ _)) p).trans
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (Nat.succ_pos _) g

theorem top_fare (h : 1 ≤ q) (v : 1 ≤ b) (k : 6*fee Y ≤ c) (g : 25 ≤ c) (l : c ≤ q) :
    bill Y q (fare q b L₀ A) (rounds q) ≤ rate c q b L₀ A := by
  refine (bill_bound (u:=L₀*unitRoot q b) (v:=A) _ _ ?_ ?_).trans
    (Nat.add_le_add (transform_top h v k) (sparse_top h (by omega) g))
  · rw [fare,mul_assoc L₀]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (last_width h)) le_rfl) le_rfl
  · intro i _
    rw [fare,mul_assoc L₀]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (root_width _ _ _)) le_rfl) le_rfl
end
end Sharp.Abel.Shared

/-! # One recursive level with a bounded sparse-call size -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z I J : Type} {n q b k m : ℕ}
open Sharp.Walsh Sharp.Abel.Cell Branch
variable {D N R C T : Type} [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R]
  [AddCommGroup D] [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
  [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] [Fintype N] [DecidableEq N]
  {G : Tone D} {S : Spectrum X} {f : Flag T} {ζ : ℂ} {c A L₀ τ i : ℕ}
  {B : Marker.Family (Rows q) q} {Z₀ : X → Sq C}
attribute [local irreducible] digit dense load tags budget tower count rounds
variable [Fintype J] [Fintype Z] [Nonempty Y] {goal : J → X → ℂ} {child : Z → X → ℂ}
  {P : J → Sq C}

theorem Plan.commit (a : Plan Y R B ζ f S G c b L₀ A m τ)
    (V : Digit.Device Y R) (step : Program q ζ S (G.power (Fin k)) goal child)
    (hi : i ≤ rounds q) (e : count q i = k)
    (r : n = Fintype.card (Layer B Y (Fin k → D) N)) (pn : 0 < Fintype.card N)
    (o : Outlet ζ f Z₀ c q (n * (Fintype.card C * Fintype.card X)) A τ)
    (u : Controls ζ P Z₀)
    (j : Fintype.card J ≤ 2^(tags*q)) (z : Fintype.card Z ≤ 2^(tags*q))
    {cost ht : ℕ}
    (next : ∀ g : Z → Sq (Names Y q), Tags g → (∀ i, CBound ζ (g i) 0) →
      Outlet ζ f (tagged (Names Y q) Z₀) c q
        (Fintype.card N * (Fintype.card (Names Y q × C) * Fintype.card X)) A τ →
      Lifted ζ f N S (tagged (Names Y q) Z₀) (sumOf (labelsOn C g) child) cost ht) :
    Lifted ζ f (Fin n) S Z₀ (sumOf P goal)
      (increment Y (fare q b L₀ A k) cost)
      (increment Y (liftDepth Y R q (Fintype.card D) m τ (Fintype.card X) k) ht) := by

  subst n
  have bnd : ∀ x y, CWeak ζ (k*m) ((G.power (Fin k)).χ x y) := by
    simpa only [Fintype.card_fin] using lifted_bound (I:=Fin k) a.bounds.2
  have t := local_permit (R:=R) o B a.mark le_rfl pn a.budget a.u a.v bnd
    (use_call a.calls hi e)
  have w := o.down (Names Y q) (child_le (Y:=Y) (D:=Fin k → D) (N:=N) (C:=C) (X:=X) B a.mark)
  have g := step.finish B V a.packing a.mark t u j z (by omega)
    (fun h s b => next h s b w)
  rw [cell_depth] at g
  exact g.to_fin rfl
end
end Sharp.Abel.Shared

/-! # The terminal program from character moments -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X J : Type} {p q m : ℕ}
open Moment
variable {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  [Fintype X] [DecidableEq X] {S : Spectrum X} {G : Tone D} {ζ : ℂ}
attribute [local irreducible] tower

def lone (a : Pair S G) (q : ℕ) : Line S G q :=
  fun i => if i.val = 0 then a else .blank S G

theorem value_lone (a : Pair S G) (ξ : X) (h : 0 < q) :
    Line.value (lone a q) ξ = a.value ξ := by
  rw [Line.value,prod_eq_single_of_mem (⟨0,h⟩ : Fin q) (mem_univ _)]
  · simp [lone]
  · intro j _ ne
    have e : j.val ≠ 0 := fun u => ne (Fin.ext u)
    simp [lone,e]

theorem last_program (hq : 128 ≤ q) (hp : 2 ≤ m) (hs : m ≤ 2^(q/4))
    (r : ∀ x y, G.χ x y ^ m = 1) (ζ : ℂ) (v : J → Pair S G) :
    Nonempty (Program q ζ S G (fun j => (v j).value) (fun (_ : Unit) (_ : X) => (1:ℂ))) := by
  obtain ⟨a,w,_,s,h,t⟩ := weights hq hp hs
  refine ⟨{
    line := fun j i => (v j).scale (a i)
    first := fun _ _ => ()
    second := fun _ _ => ()
    phases := fun j _ => lone (v j) q
    keep := Prod.fst
    extra := fun _ => ∅
    alpha := fun z => if z.2=∅ then (w z.1 : ℂ) else 0
    beta := fun e => -(correction w e.val : ℂ)
    wa := ?_
    wb := fun e => (CWeak.rat (correction_height t e.val)).neg
    eq := ?_}⟩

  · intro z
    split
    · exact CWeak.rat ((t _).mono (tower.depth _ (by decide)))
    · exact CWeak.zero
  · intro j ξ H E C hC
    have hpos : 0 < q := by omega
    simp only [Pair.value_scale] at hC
    have p : (v j).value ξ ^ m = 1 := r _ _
    rw [Fintype.sum_prod_type]
    simp only [mul_one,ite_mul,zero_mul,sum_ite_eq',mem_univ,
      ite_eq_left (by trivial : True),value_lone _ _ hpos]
    exact select_terminal s h p H E C hC
end
end Sharp.Abel.Shared

/-! # Induction on the number of remaining list subdivisions -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z I J L : Type} {n p q b k m : ℕ}
open Sharp.Walsh Sharp.Abel.Cell Branch
variable {D N R C T : Type} [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R]
  [AddCommGroup D] [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
  [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] [Fintype N] [DecidableEq N]
  {G : Tone D} {S : Spectrum X} {f : Flag T} {ζ : ℂ} {c A L₀ τ i : ℕ}
  {B : Marker.Family (Rows q) q} {Z₀ : X → Sq C}
attribute [local irreducible] digit dense load tags budget tower count rounds

def Stage (Y R : Type) [Fintype Y] [DecidableEq Y] [Fintype R]
    (B : Marker.Family (Rows q) q) (ζ : ℂ) (f : Flag T) (S : Spectrum X)
    (G : Tone D) (c b L A m τ i n : ℕ) : Prop :=
  ∀ (J C Z : Type) [Fintype J] [Fintype C] [DecidableEq C] [Fintype Z]
    (x : J → Book S (G.power (Fin (digit^n))))
    (z : Z → Label J q i) (Z₀ : X → Sq C) (P : Z → Sq C),
      Fintype.card J ≤ 2^q → Fintype.card Z ≤ 2^(tags*q) → Controls ζ P Z₀ →
      Outlet ζ f Z₀ c q (stock B Y D n * (Fintype.card C * Fintype.card X)) A τ →
      Lifted ζ f (Fin (stock B Y D n)) S Z₀ (sumOf P (fun j => bookValue x (z j)))
        (bill Y q (fare q b L A) n)
        (bill Y q (liftDepth Y R q (Fintype.card D) m τ (Fintype.card X)) n)
variable [Nonempty Y]

theorem Plan.last (a : Plan Y R B ζ f S G c b L₀ A m τ)
    (V : Digit.Device Y R) (e : i+0 = rounds q) :
    Stage Y R B ζ f S G c b L₀ A m τ i 0 := by
  intro J C Z fj fc dc fz x z Z₀ P _ small u o
  have r := lifted_order (G:=G) (I:=Fin q) a.bounds.1
  let v : Z → Pair S (G.power (Fin q)) := fun j => Line.merge (bookLine x (z j))
  obtain ⟨s⟩ := last_program a.big a.exponent a.small r ζ v
  have eq : (fun j : Z => (v j).value) = fun j => bookValue x (z j) :=
    funext fun j => funext fun ξ => Line.merge_value _ _
  rw [eq] at s
  have k : count q i = q := count_at e
  have y : Fintype.card Unit ≤ 2^(tags*q) := by rw [Fintype.card_unit]; exact Nat.one_le_pow _ _ (by decide)
  exact a.commit (k:=q) (N:=Unit) (cost:=0) (ht:=0) V s (by omega) k (stock_zero B)
    Fintype.card_pos o u small y (fun g h b _ => blank_labels f S Z₀ g h b)

theorem Plan.step (a : Plan Y R B ζ f S G c b L₀ A m τ)
    (V : Digit.Device Y R) (e : i+(n+1) = rounds q)
    (ih : Stage Y R B ζ f S G c b L₀ A m τ (i+1) n) :
    Stage Y R B ζ f S G c b L₀ A m τ i (n+1) := by
  intro J C Z fj fc dc fz x z Z₀ P r small u o
  have hq : 3 ≤ q := by have := a.big;omega
  have hi : i < rounds q := by omega
  obtain ⟨s⟩ := next_program hq hi ζ x z
  have k : count q i = digit^(n+1) := count_at e
  have y := label_card (l:=i+1) r (by have := rounds_bound hq;omega)
  have p : 0 < Fintype.card (Fin (stock B Y D n)) := by
    rw [Fintype.card_fin]
    exact stock_pos _ _
  refine a.commit (k:=digit^(n+1)) (N:=Fin (stock B Y D n))
    (cost:=bill Y q (fare q b L₀ A) n)
    (ht:=bill Y q (liftDepth Y R q (Fintype.card D) m τ (Fintype.card X)) n)
    V s hi.le k (stock_succ B n) p o u small y ?_
  intro g h b w
  rw [Fintype.card_fin] at w
  exact ih J (Names Y q × C) (Label J q (i+1)) (fun j => (x j).child)
    id (tagged (Names Y q) Z₀) (labelsOn C g) r y (controls_labels h b Z₀) w

theorem Plan.stages (a : Plan Y R B ζ f S G c b L₀ A m τ)
    (V : Digit.Device Y R) (e : i+n = rounds q) :
    Stage Y R B ζ f S G c b L₀ A m τ i n := by
  induction n generalizing i with
  | zero => exact a.last V e
  | succ n ih => exact a.step V e (ih (by omega))
end
end Sharp.Abel.Shared

/-! # The root request and the exact resource recurrence -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z J : Type} {n q b k m : ℕ}
open Sharp.Walsh Sharp.Abel.Cell Branch
variable {D R C T : Type} [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R]
    [AddCommGroup D] [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T] [Fintype X]
    [DecidableEq X] [Fintype C] [DecidableEq C] {G : Tone D} {S : Spectrum X} {f : Flag T}
    {ζ : ℂ} {c A L₀ τ i : ℕ} {B : Marker.Family (Rows q) q} {Z₀ : X → Sq C}

attribute [local irreducible] digit dense load tags budget tower count rounds
variable [Nonempty Y] [Fintype J] {P : J → Sq C}

theorem Plan.start (a : Plan Y R B ζ f S G c b L₀ A m τ)
    (V : Digit.Device Y R) (e : k = digit^(rounds q))
    (v : J → Line S (G.power (Fin k)) q) (u : Controls ζ P Z₀)
    (r : Fintype.card J ≤ 2^q)
    (o : Outlet ζ f Z₀ c q (stock B Y D (rounds q) * (Fintype.card C * Fintype.card X)) A τ) :
    Lifted ζ f (Fin (stock B Y D (rounds q))) S Z₀ (sumOf P (fun j => Line.value (v j)))
      (bill Y q (fare q b L₀ A) (rounds q))
      (bill Y q (liftDepth Y R q (Fintype.card D) m τ (Fintype.card X)) (rounds q)) := by
  subst k
  have j : Fintype.card J ≤ 2^(tags*q) :=
    r.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ (by unfold tags; omega : 0 < tags)))
  have s := a.stages V (i:=0) (n:=rounds q) (Nat.zero_add _)
  have h := s J C J (fun j => Book.root (v j)) (fun j => (j,top q)) Z₀ P r j u o
  apply h.of_eq
  intro ξ
  simp only [sumOf,bookValue,bookLine,Book.root_value]
omit [DecidableEq C] in
theorem Request.realize (r : Request J S C G q Z₀) :
    S.lift (sumOf r.P r.sign) = r.target := by
  rw [show sumOf r.P r.sign = fun ξ => ∑ j, r.sign j ξ • r.P j from rfl,
    Spectrum.lift_sum (A:=fun j ξ => r.sign j ξ • r.P j)]
  simp only [Spectrum.lift_scaled,Request.target,Request.K]

theorem Plan.run (a : Plan Y R B ζ f S G c b L₀ A m τ)
    (V : Digit.Device Y R) (r : Request J S C (G.power (Fin (count q 0))) q Z₀)
    {Z : X → Sq C} (comm : ∀ j ξ, Commute (r.P j) (Z ξ))
    (v : Fintype.card J ≤ 2^q) (w : ∀ j, CBound ζ (r.P j) 1)
    (o : Outlet ζ f Z c q (stock B Y D (rounds q) * (Fintype.card C * Fintype.card X)) A τ) :
    CPaid ζ f (tag (Fin (stock B Y D (rounds q))) (S.lift Z))
      (tag (Fin (stock B Y D (rounds q))) r.target)
      (bill Y q (fare q b L₀ A) (rounds q))
      (bill Y q (liftDepth Y R q (Fintype.card D) m τ (Fintype.card X)) (rounds q)) := by
  rw [←r.realize]
  exact a.start V (count_top q) r.slots ⟨r.sparse,w,comm⟩ v o
end
end Sharp.Abel.Shared

/-! # Combining the time and coefficient bounds -/
namespace Sharp.Abel.Shared
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {X Y Z J : Type} {q b k m : ℕ}
open Sharp.Walsh Sharp.Abel.Cell Branch
variable {D R C T : Type} [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R]
    [AddCommGroup D] [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T] [Fintype X]
    [DecidableEq X] [Fintype C] [DecidableEq C] {G : Tone D} {S : Spectrum X} {f : Flag T}
    {ζ : ℂ} {c A L₀ τ : ℕ} {B : Marker.Family (Rows q) q} {Z₀ : X → Sq C}

attribute [local irreducible] digit dense load tags budget tower count rounds

structure Large (Y R : Type) [Fintype Y] [Fintype R] (c : ℕ) : Prop where
  basic : 4096 ≤ c
  radix : digit ≤ c
  sum : 6*fee Y ≤ c
  digitIndex : 3*(Fintype.card Y+1) ≤ c
  signs : symbols Y + 5 ≤ c
  length : load Y + 2 ≤ c
  weight : Block.price R ≤ c

theorem large (Y R : Type) [Fintype Y] [Fintype R] : ∃ c, Large Y R c := by
  refine ⟨4096 + digit + 6*fee Y + 3*(Fintype.card Y+1) +
    (symbols Y+5) + (load Y+2) + Block.price R,?_⟩
  constructor <;> omega
variable [Nonempty Y] [Fintype J]

theorem Plan.close (a : Plan Y R B ζ f S G c b L₀ A m τ)
    (V : Digit.Device Y R) (r : Request J S C (G.power (Fin (count q 0))) q Z₀)
    {Z : X → Sq C} (comm : ∀ j ξ, Commute (r.P j) (Z ξ))
    (v : Fintype.card J ≤ 2^q) (w : ∀ j, CBound ζ (r.P j) 1)
    (o : Outlet ζ f Z c q (stock B Y D (rounds q) * (Fintype.card C * Fintype.card X)) A τ)
    (k : Large Y R c) (l : c ≤ q) (h : 1 ≤ b) (s : Fintype.card D ≤ 2^b) :
    CPaid ζ f (tag (Fin (stock B Y D (rounds q))) (S.lift Z))
      (tag (Fin (stock B Y D (rounds q))) r.target)
      (rate c q b L₀ A) (ceiling c q b (Fintype.card X) (Fintype.card C) τ) := by

  have hq := k.basic
  have u := k.sum
  have g := k.length
  have t := a.run V r comm v w o
  exact (t.mono (top_fare (by omega) h k.sum (by omega) l)).grow
    (total_depth (by omega) (k.radix.trans l) (by omega) (by omega) (k.weight.trans l)
      a.small s (by omega))
end
end Sharp.Abel.Shared
