import Submission.Sharp.CClosureLadder

set_option autoImplicit false

/-! # A bounded number of compression steps yields the small-order circuit -/
namespace Sharp.Abel.Product.Plan
open Sharp.Abel.Shared Filter
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
variable {C M n r g t j L τ : ℕ} {exact : Bool}
open Sharp.Dyadic
variable {J k d B : ℕ}

theorem descend (s : Step C) (a : Saves (slack (4*powerD C) (4*powerD C+k)) (logarithm B)) :
    Saves (slack (4*powerD C) (4*powerD C-1)) (fun _ => 1) := by
  induction k generalizing B with
  | zero =>
    obtain ⟨A,h⟩ := narrow C B true (d:=4*powerD C) le_rfl
    exact a.shrink s (mslack ..) (mlog _) (capped_poly (pslack ..))
      (capped_poly (pLog _).from_log) h
  | succ k ih =>
    obtain ⟨A,h⟩ := narrow C B false (d:=4*powerD C+(k+1)) (Nat.le_add_right ..)
    exact ih (a.shrink s (mslack ..) (mlog _) (capped_poly (pslack ..))
      (capped_poly (pLog _).from_log) h)

theorem balanced (a : Initial) (s : Step C) : Saves (fun n => n/4) (fun _ => 1) := by
  obtain ⟨k,B,x⟩ := polynomial a s
  let J := 4*powerD C
  have p : 1 ≤ J := by have := pd C; unfold J;omega
  have e : Saves (slack J (J+J*(2*k))) (logarithm B) := by
    apply x.mono
    filter_upwards [eventually_ge_atTop 2] with n hn
    refine ⟨?_,le_rfl⟩
    have l : n+2 ≤ (roof J n)^(J*2) := by
      rw [pow_mul]
      exact le_trans (show n+2 ≤ n^2 by nlinarith) (Nat.pow_le_pow_left (high p n) 2)
    apply (Nat.pow_le_pow_left l k).trans
    rw [←pow_mul,mul_assoc J]
    exact Nat.pow_le_pow_right (hroof ..) (Nat.le_add_left ..)
  apply (descend s e).mono
  filter_upwards [squeeze p 4] with n h
  exact ⟨(Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr ((mul_comm ..).le.trans h),le_rfl⟩

/-- Splitting almost evenly is sufficient because the final exact batch uses
at most a quarter of the bits of either transform. -/
theorem halves (v : Profile M) (l : bits v ≤ n) (u : n ≤ 2*bits v) (b : 48*M^2 ≤ n) :
    ∃ x y : Profile M, v = x+y ∧ n ≤ 6*bits x ∧ n ≤ 6*bits y ∧
      bits x ≤ n ∧ bits y ≤ n ∧ bits x/4 ≤ bits y ∧ bits y/4 ≤ bits x := by
  obtain ⟨x,w,t,k⟩ := Product.split v 2 (by decide)
  rw [t,bits_add,bits_scale] at l u
  have a : 12*bits w ≤ n := by linarith only [k,b]
  refine ⟨x,x+w,?_,?_⟩
  · rw [t,two_smul,add_assoc]
  · rw [bits_add]
    omega

theorem leaf (s : Saves (fun n => n/4) (fun _ => 1)) :
    ∃ A h j N₀, Cyclic.Leaf A h j N₀ := by
  obtain ⟨L,j,τ,_,b⟩ := s
  obtain ⟨n₀,h⟩ := eventually_atTop.mp b
  have w := ((Poly.const Nat.log2 48).mul ((Poly.self Nat.log2).pow 2)).small
  have d := ((Poly.const Nat.log2 6).mul (Poly.self Nat.log2)).small
  obtain ⟨N,p⟩ := eventually_atTop.mp (logTop.eventually
    (w.and (d.and (eventually_ge_atTop (6*n₀)))))
  refine ⟨4*L,τ+1,j+1,N,?_⟩
  intro a M pm rad large sm
  obtain ⟨v,r⟩ := shape a rad
  obtain ⟨l,u⟩ := shape_size a r
  obtain ⟨small,lg,sz⟩ := p a.N large
  have m := sm.trans (logsle j _)
  obtain ⟨x,y,e,px,py,sx,sy,hx,hy⟩ := halves v l u
    ((Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left m 2)).trans small)
  have ax : a.N.log2.log2 ≤ bits x := by omega
  have ay : a.N.log2.log2 ≤ bits y := by omega
  have bx := h (bits x) (by omega) M x rfl pm (sm.trans (logsm j ax))
  have byy := h (bits y) (by omega) M y rfl pm (sm.trans (logsm j ay))
  have combined := bx.combine byy
    ((Nat.pow_le_pow_right (by decide : 0 < 2) hx).trans (size_lower y))
    ((Nat.pow_le_pow_right (by decide : 0 < 2) hy).trans (size_lower x))
  have rep := ((standard x).kron (standard y)).eq e.symm
  have g := CRate.asUnit.mp (rep.transport r combined)
  rw [Fintype.card_fin] at g
  apply (g.grow (tower.add (tower.mono τ (Nat.add_le_add_right sx 2))
    (tower.mono τ (Nat.add_le_add_right sy 2)))).mono
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  apply (Nat.add_le_add
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left L (Nat.add_le_add_right (Nat.sqrt_le_sqrt sx) 1)))
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left L (Nat.add_le_add_right (Nat.sqrt_le_sqrt sy) 1)))).trans
  exact le_of_eq (by ring)

/-- Small-order closure with a constant number of logarithmic and dyadic steps. -/
theorem closure : Closure := by
  rintro a ⟨C,_,s⟩
  exact leaf (balanced a s)
end
end Sharp.Abel.Product.Plan
