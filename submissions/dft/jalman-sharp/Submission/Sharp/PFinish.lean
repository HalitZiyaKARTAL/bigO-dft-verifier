import Submission.Sharp.PUse
import Submission.Sharp.PPeel

set_option autoImplicit false

/-! # The uniform two-round Fourier algorithm on identical factors -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Sharp.Uniform.Zed.Panel

noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 2600

theorem panel_of_shared (top : ∃ c, 1 ≤ c ∧ SharedTop c) :
    ∃ C, 1 ≤ C ∧ Panel C := by
  obtain ⟨c,hc,h⟩ := top
  obtain ⟨K,L,hk,_,find⟩ := Uniform.rich
  obtain ⟨C,u⟩ := Panel.constants K L c hk hc
  have one := hc.trans u.bank
  refine ⟨C,one,?_⟩
  intro ι b D T U _ _ _ _ _ _ _ _ s G t y m q R B ord A pa bs hm hq hr hb ho low room len
    size key root unity regime fit child data
  have shape (i) : Shape C (m i) (q i) (R i) := ⟨low i,room i,len i⟩
  have pos (i) : 1 ≤ q i := one.trans (shape i).seed
  have wide (i) : 1 ≤ B i := by
    rcases regime with z | z
    · exact (Nat.two_pow_pos _).trans_le (z i)
    · exact (Nat.pow_pos (pos i)).trans_le (z i).1
  obtain ⟨r,v,wr,wv,res,pads,last⟩ := divide_twice (t:=t) (y:=y) u hm fit
  have alive (i) : 0 < r i :=
    (Nat.mul_pos (t.positive i) (Nat.two_pow_pos _)).trans_le (res i)
  let _ : ∀ i, Nonempty (Fin (r i)) := fun i => ⟨⟨0,alive i⟩⟩
  let _ : ∀ i, Nonempty (Fin (v i)) := fun i =>
    ⟨⟨0,(Nat.mul_pos (Nat.two_pow_pos _) (alive i)).trans_le (pads i)⟩⟩
  have bank : Bank s G t (Space.fin wr) q B ord
      (fun i => paperBits K (m i) (q i) (B i)) c A := by
    refine ⟨h,pa,hc,bs.group,hq,hb,ho,fun i => u.bank.trans (shape i).seed,wide,
      size,key,root,unity,?_,res,child⟩
    apply regime.imp
    · exact fun z i => (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ u.bank)).trans (z i)
    · exact fun z i => ⟨(Nat.pow_le_pow_right (pos i) u.bank).trans (z i).1,
        (z i).2,paper_cap u (shape i) (z i).2⟩
  have budget : Small b.size (fun i => 2^panelBits C (m i) (q i) (B i)) :=
    y.size.small.mono fun i => (Nat.le_mul_of_pos_left _ (t.positive i)).trans (fit i)
  have sq : Small b.size (fun i => 2^q i) :=
    budget.mono fun i => Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_left _ one).trans (Nat.lt_two_pow_self.le.trans (Nat.le_add_left _ _)))
  have path : Small b.size (fun i => 2^(R i*m i)) :=
    budget.mono fun i => Nat.pow_le_pow_right (by decide) (wide_enough u (shape i))
  have sm : Small b.size (fun i => 2^m i) := path.mono fun i =>
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.lt_of_succ_lt (low i)))
  have tiny : Small b.size (fun i => 2^(2^(L*R i*R i))) :=
    budget.mono fun i => Nat.pow_le_pow_right (by decide) (code_space u (shape i))
  obtain ⟨a,known,valid,ink⟩ := find b R hr (fun i => Nat.lt_of_succ_lt (low i)) tiny
  let deck := Panel.make hm path u.tile low (fun i => (shape i).enough u) hr known valid ink
  have w := count_word hq (fun i => (shape i).large u) sq
  have cap := block_cap (s:=s) (fun i => (shape i).live) data
  have large := wire_cap (s:=s) sm data
  let H := switchSheet hm (Panel.block s w cap) (voice G q) large
  have raw := deck.solve (h':=H) (W:=fun i => bill K c A (m i) (q i) (R i) (B i))
    (y:=Space.fin wv) (bank.bulk (h:=hm) (w:=w) (cap:=cap) (large:=large))
    (fun i => (shape i).short u) (fun i => paper_fit ((s.card i).ge.trans (size i)))
    pads (fun i => invoice (low i))
  have run := Panel.peel (s:=s) (G:=G) (t:=Space.fin wv) (y:=y)
    (h:=hm) (w:=w) (cap:=cap) (large:=large) bs (fun i => (shape i).live)
    (fun i => Abel.Product.Plan.count_pos (pos i) 0) last raw
  obtain ⟨hw,cc,p⟩ := run
  exact ⟨hw,cc,p.mono fun i => Panel.compare u pa⟩
end
end Sharp.Uniform.Zed
