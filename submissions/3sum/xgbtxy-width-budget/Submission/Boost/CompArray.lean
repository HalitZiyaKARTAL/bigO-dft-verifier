/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CompIter

namespace Boost.RAM

variable {B n r len base j t : ℕ} {p q : Cmd} {H : Holes} {s v origin : State} {e : Val}
  {cost key : Fin len → ℕ} {out : Fin len → Val} {cell : ℕ → ℕ → Val}

def reserve (H : Holes) (base B : ℕ) : Holes := fun a => H a ∨ base ≤ a ∧ a < base+B

structure Cells (B r base : ℕ) (H : Holes) (vals : ℕ → Val) (s : State) : Prop where
  ptr : s.reg r = base
  bound : base+B ≤ s.hp
  items : ∀ j, j < B → Rep B H s (s.mem (base+j)) (vals j)

theorem Cells.next {vals : ℕ → Val} {k : ℕ} (h : Cells B r base H vals s)
    (f : Frame k s v) (hk : r < k) : Cells B r base H vals v := by
  refine ⟨(f.reg _ hk).trans h.ptr,h.bound.trans f.le,?_⟩
  intro j hj
  rw [f.mem _ (lt_of_lt_of_le (Nat.add_lt_add_left hj _) h.bound)]
  exact (h.items _ hj).next f

theorem reserve_init (B : ℕ) (hs : Good n H s) (fv : Frame r s v)
    (he : Rep B H v (v.reg (r+1)) e) (hl : v.reg (r+2) = len)
    (h0 : ∀ j, cell 0 j = .num 0) :
    ∃ z, Runs B (.alloc r) v z 2 ∧ Ctx B n r len (reserve H v.hp B) s e z ∧
      Cells B r v.hp (reserve H v.hp B) (cell 0) z := by
  let z := (v.put r v.hp).bump B
  have fz : Frame r v z := Frame.alloc _ _ (le_refl _)
  have hz := (hs.next fv).next fz
  refine ⟨z,.alloc v r,⟨⟨hz.pos,hz.size,hz.free,?_⟩,fv.trans fz,?_,?_⟩,⟨?_,le_refl _,?_⟩⟩
  · rintro a (ha | ha)
    · exact hz.below _ ha
    · exact ha.2
  · change Rep _ _ _ ((v.put r _).reg _) _
    rw [put_other _ _ _ (by omega)]
    exact he.transport fz.le (fun _ hi _ => fz.mem _ hi)
      (fun _ hi hn => fun h => h.elim hn (fun h => (not_le.mpr hi) h.1))
  · change (v.put r _).reg _ = _; rw [put_other _ _ _ (by omega),hl]
  · exact put_self ..
  · intro j _
    change Rep _ _ _ (v.mem _) _
    rw [h0,(hs.next fv).free _ (Nat.le_add_right _ _)]
    exact .num _

theorem Cells.finish {vals : ℕ → Val} (hs : Good n H origin) (hb : origin.hp ≤ base)
    (h : Cells B r base (reserve H base B) vals s) : Rep B H s (s.reg r) (.arr vals) := by
  rw [h.ptr]
  refine .arr h.bound (fun j _ hj => ?_) ?_
  · have := hs.below _ hj; omega
  · intro j hj
    exact (h.items j hj).transport (le_refl _) (fun _ _ _ => rfl)
      (fun _ _ hn h' => hn (.inl h'))

def Patch (B r idx key : ℕ) (out old new : Val) (q : Cmd) (t : ℕ) : Prop :=
  ∀ {H : Holes} {s : State} {base : ℕ}, s.reg r = base → base+B ≤ s.hp → s.reg (r+3) = idx →
    Rep B H s (s.reg (r+5)) out → Rep B H s (s.mem (base+key)) old →
    ∃ v, Runs B q s v t ∧ Frame (r+5) s v ∧ v.reg (r+6) = ↑(base+key : ℕ) ∧
      Rep B H v (v.reg (r+5)) new

theorem Cells.change (i : Fin len) (hs : Good n H origin) (hbase : origin.hp ≤ base)
    (c : Ctx B n r len (reserve H base B) origin e s)
    (h : Cells B r base (reserve H base B) (cell i.val) s)
    (hj : j < B) (ha : s.reg (r+6) = ↑(base+j : ℕ))
    (hv : Rep B (reserve H base B) s (s.reg (r+5)) (cell (i.val+1) j))
    (same : ∀ k, j ≠ k → cell (i.val+1) k = cell i.val k) :
    ∃ z, Runs B (.store (r+6) (r+5)) s z 1 ∧ Ctx B n r len (reserve H base B) origin e z ∧
      Cells B r base (reserve H base B) (cell (i.val+1)) z ∧ z.reg (r+3) = s.reg (r+3) := by
  have hle : base+j < s.hp := (Nat.add_lt_add_left hj _).trans_le h.bound
  have hole : reserve H base B (base+j) := .inr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hj _⟩
  let z := s.write (base+j) (s.reg (r+5))
  have fz : Frame r origin z := c.frame.store _ (by omega) hle
  have gz := hs.next fz
  refine ⟨z,.store _ _ ha hle,⟨⟨gz.pos,gz.size,gz.free,c.good.below⟩,fz,c.env.store _ hole,c.limit⟩,
    ⟨h.ptr,h.bound,?_⟩,rfl⟩
  intro k hk
  by_cases heq : j = k
  · subst k
    change Rep _ _ _ (if base+j = base+j then _ else _) _
    rw [if_pos rfl]; exact hv.store _ hole
  · change Rep _ _ _ (if base+k = base+j then _ else _) _
    rw [if_neg (by omega),same k heq]
    exact (h.items k hk).store _ hole

def Cmd.buildBody (r : ℕ) (p q : Cmd) :=
  .make (r+5) (r+1) (r+3) ;;ₘ p ;;ₘ q ;;ₘ .store (r+6) (r+5)

def Cmd.build (r : ℕ) (p q : Cmd) :=
  .unpack r (r+1) (r+2) (r+3) ;;ₘ .alloc r ;;ₘ .count r (.buildBody r p q)

theorem build_step (hb : 1 < B) (i : Fin len) (hs : Good n H origin) (hbase : origin.hp ≤ base)
    (hk : key i < B) (same : ∀ k, key i ≠ k → cell (i.val+1) k = cell i.val k)
    (body : Eval B n (r+5) (.pair e (.nat i.val)) (out i) p (cost i))
    (patch : Patch B r i.val (key i) (out i) (cell i.val (key i)) (cell (i.val+1) (key i)) q t)
    (c : Ctx B n r len (reserve H base B) origin e s)
    (h : Cells B r base (reserve H base B) (cell i.val) s) (hi : s.reg (r+3) = i.val) :
    ∃ z, Runs B (.buildBody r p q) s z (6 + (cost i + (t + 1))) ∧
      Ctx B n r len (reserve H base B) origin e z ∧
      Cells B r base (reserve H base B) (cell (i.val+1)) z ∧ z.reg (r+3) = i.val := by
  obtain ⟨v,a,fa,hv⟩ := c.arg hb hi
  obtain ⟨w,b,fb,hw⟩ := body (c.good.next fa) hv
  have fw := fa.trans fb
  have cw := h.next fw (by omega)
  obtain ⟨x,l,fl,addr,hx⟩ := patch cw.ptr cw.bound ((fw.reg _ (by omega)).trans hi) hw (cw.items _ hk)
  have fx := fw.trans fl
  obtain ⟨z,m,cz,hz,iz⟩ := Cells.change (cell := cell) i hs hbase (c.next fx (by omega))
    (h.next fx (by omega)) hk addr hx same
  exact ⟨z,a.seq (b.seq (l.seq m)),cz,hz,iz.trans ((fx.reg _ (by omega)).trans hi)⟩

def buildCost (cost : Fin len → ℕ) (t : ℕ) := 4 + (2 + countCost (fun i => 6 + (cost i + (t + 1))))

theorem Eval.build (hb : 1 < B) (hl : len ≤ B) (hk : ∀ i, key i < B)
    (h0 : ∀ j, cell 0 j = .num 0)
    (same : ∀ i : Fin len, ∀ k, key i ≠ k → cell (i.val+1) k = cell i.val k)
    (body : ∀ i : Fin len, Eval B n (r+5) (.pair e (.nat i.val)) (out i) p (cost i))
    (patch : ∀ i : Fin len, Patch B r i.val (key i) (out i)
      (cell i.val (key i)) (cell (i.val+1) (key i)) q t) :
    Eval B n r (.pair e (.nat len)) (.arr (cell len)) (.build r p q) (buildCost cost t) := by
  intro s H hs he
  obtain ⟨v,a,fa,hv,hlim⟩ := unpack_run hb he (i := r+1) (j := r+2) (k := r+3)
    (by omega : r ≤ r+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨w,b,cw,hw⟩ := reserve_init (cell := cell) B hs fa hv hlim.num_eq h0
  obtain ⟨z,l,cz,hz⟩ := count_run (p := .buildBody r p q) hl (fun i => 6 + (cost i + (t + 1)))
    (fun i => Cells B r v.hp (reserve H v.hp B) (cell i))
    (fun _ _ _ h fr => h.next fr (by omega))
    (fun i _ c h hi => build_step (cell := cell) (out := out) (cost := cost) (key := key) hb i hs fa.le
      (hk i) (same i) (body i) (patch i) c h hi) cw hw
  exact ⟨z,a.seq (b.seq l),cz.frame,hz.finish hs fa.le⟩

end Boost.RAM
