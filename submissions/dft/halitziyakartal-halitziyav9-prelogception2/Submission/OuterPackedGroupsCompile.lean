import Submission.GroupPrefix

section

namespace OAI.PowerSaving.ReelKit
open Reel Stroke Zone Spectral Complex
noncomputable section

namespace PackedReel

def copyIn (u a : Zone) (t : ℂ) : PackedReel :=
  addScaled (a.slim u.wide) u (fun _ => t)

def copyOut (a v : Zone) (t : ℂ) : PackedReel :=
  addScaled v (a.slim v.wide) (fun _ => t)

def paddedConv (d : ℕ) (r : ℂ) (u a b : Zone) (h : Line) : PackedReel :=
  (((copyIn u a 1).stack (cyclicConv d r a b h)).stack (copyIn u a (-1))).stack
    (cyclicConv d r a b (fun i => -h i))

def blockConv (d : ℕ) (r : ℂ) (u v a b : Zone) (h : Line) : PackedReel :=
  (((paddedConv d r u a b h).stack (copyOut b v 1)).stack
    (paddedConv d r u a b (fun i => -h i))).stack (copyOut b v (-1))

def chirpAdd (d : ℕ) (r z c : ℂ) (u v a b : Zone) : PackedReel :=
  ((scaleZones u v (chirp z) (fun i => (chirp z i)⁻¹)).stack
    (blockConv d r u v a b (fun i => c*chirpFilter u.wide (2^d) z i))).stack
      (scaleZones u v (fun i => (chirp z i)⁻¹) (chirp z))

def signedSwap (N : ℕ) (u v : Zone) : PackedReel :=
  pure ((signedSwapReel N u v).atBeat 0) (fun _ => rfl)

def inverseFlip (N : ℕ) (v : Zone) : PackedReel :=
  pure ((inverseFlipReel N v).atBeat 0) (fun _ => rfl)

def pairChirp (N d : ℕ) (r z : ℂ) (u v a b : Zone) : PackedReel :=
  (((signedSwap N u v).stack (chirpAdd d r z 1 v u a b)).stack
    (chirpAdd d r z⁻¹ (-(u.wide:ℂ)⁻¹) u v a b)).stack
      (chirpAdd d r z 1 v u a b)

def pairForward (N d : ℕ) (r z : ℂ) (u v a b : Zone) : PackedReel :=
  (pairChirp N d r z u v a b).stack (inverseFlip N v)

theorem copyIn_go (u a : Zone) (t : ℂ) (x : Line) :
    (copyIn u a t).unfold.go x=(copyInReel u a t).go x :=
  addScaled_go _ _ _ _

theorem copyOut_go (a v : Zone) (t : ℂ) (x : Line) :
    (copyOut a v t).unfold.go x=(copyOutReel a v t).go x :=
  addScaled_go _ _ _ _

theorem paddedConv_go (d : ℕ) (r : ℂ) (u a b : Zone) (h x : Line) :
    (paddedConv d r u a b h).unfold.go x=(paddedConvReel d r u a b h).go x := by
  simp only [paddedConv,paddedConvReel,conjugateReel,stack_go,copyIn_go,
    cyclicConvReel,Reel.go_stack]

theorem blockConv_go (d : ℕ) (r : ℂ) (u v a b : Zone) (h x : Line) :
    (blockConv d r u v a b h).unfold.go x=(blockConvReel d r u v a b h).go x := by
  simp only [blockConv,blockConvReel,conjugateReel,stack_go,paddedConv_go,
    copyOut_go,Reel.go_stack]

theorem signedSwap_go (N : ℕ) (u v : Zone) (x : Line) :
    (signedSwap N u v).unfold.go x=(signedSwapReel N u v).go x :=
  pure_go _ _ _

theorem inverseFlip_go (N : ℕ) (v : Zone) (x : Line) :
    (inverseFlip N v).unfold.go x=(inverseFlipReel N v).go x :=
  pure_go _ _ _

@[simp] theorem body_beats_copyIn (u a : Zone) (t : ℂ) :
    (copyIn u a t).body.beats=3 := body_beats_addScaled ..

@[simp] theorem body_beats_copyOut (a v : Zone) (t : ℂ) :
    (copyOut a v t).body.beats=3 := body_beats_addScaled ..

@[simp] theorem body_beats_cyclicConv (d : ℕ) (r : ℂ) (u v : Zone) (h : Line) :
    (cyclicConv d r u v h).body.beats=2*d+3 := by
  have h := cyclicConv_beats d r u v h
  rw [beats_unfold] at h
  omega

@[simp] theorem body_beats_paddedConv (d : ℕ) (r : ℂ) (u a b : Zone) (h : Line) :
    (paddedConv d r u a b h).body.beats=4*d+12 := by
  simp only [paddedConv,body_beats_stack,body_beats_copyIn,body_beats_cyclicConv]
  omega

@[simp] theorem body_beats_blockConv (d : ℕ) (r : ℂ) (u v a b : Zone) (h : Line) :
    (blockConv d r u v a b h).body.beats=8*d+30 := by
  simp only [blockConv,body_beats_stack,body_beats_paddedConv,body_beats_copyOut]
  omega

@[simp] theorem body_beats_chirpAdd (d : ℕ) (r z c : ℂ) (u v a b : Zone) :
    (chirpAdd d r z c u v a b).body.beats=8*d+30 := by
  simp only [chirpAdd,body_beats_stack,body_beats_blockConv,scaleZones,pure,Reel.wait]
  omega

@[simp] theorem body_beats_pairChirp (N d : ℕ) (r z : ℂ) (u v a b : Zone) :
    (pairChirp N d r z u v a b).body.beats=24*d+90 := by
  simp only [pairChirp,body_beats_stack,body_beats_chirpAdd,signedSwap,pure,Reel.wait]
  omega

@[simp] theorem body_beats_pairForward (N d : ℕ) (r z : ℂ) (u v a b : Zone) :
    (pairForward N d r z u v a b).body.beats=24*d+90 := by
  simp only [pairForward,body_beats_stack,body_beats_pairChirp,inverseFlip,pure,Reel.wait]

theorem sound_copyIn {N : ℕ} {u a : Zone} (hu : u.Fits N) (ha : a.Fits N)
    (sep : u.Sep a) (width : u.wide≤a.wide) (t : ℂ) : (copyIn u a t).Sound N :=
  sound_addScaled (ha.slim width) hu (Sep.slim_left sep.symm width) rfl _

theorem sound_copyOut {N : ℕ} {a v : Zone} (ha : a.Fits N) (hv : v.Fits N)
    (sep : v.Sep a) (width : v.wide≤a.wide) (t : ℂ) : (copyOut a v t).Sound N :=
  sound_addScaled hv (ha.slim width) (Sep.slim_left sep.symm width).symm rfl _

theorem sound_paddedConv {N d : ℕ} {r : ℂ} {u a b : Zone}
    (ha : a.Fits N) (hb : b.Fits N) (haw : a.wide=2^d) (hbw : b.wide=2^d)
    (hab : a.Sep b) (hu : u.Fits N) (hua : u.Sep a) (width : u.wide≤a.wide) (h : Line) :
    (paddedConv d r u a b h).Sound N :=
  (((sound_copyIn hu ha hua width 1).stack (sound_cyclicConv ha hb haw hbw hab h)).stack
    (sound_copyIn hu ha hua width (-1))).stack (sound_cyclicConv ha hb haw hbw hab _)

theorem sound_blockConv {N d : ℕ} {r : ℂ} {u v a b : Zone}
    (ha : a.Fits N) (hb : b.Fits N) (haw : a.wide=2^d) (hbw : b.wide=2^d)
    (hab : a.Sep b) (hu : u.Fits N) (hv : v.Fits N) (hua : u.Sep a)
    (uw : u.wide≤a.wide) (vw : v.wide≤b.wide) (hvb : v.Sep b) (h : Line) :
    (blockConv d r u v a b h).Sound N :=
  (((sound_paddedConv ha hb haw hbw hab hu hua uw h).stack (sound_copyOut hb hv hvb vw 1)).stack
    (sound_paddedConv ha hb haw hbw hab hu hua uw _)).stack (sound_copyOut hb hv hvb vw (-1))

theorem sound_chirpAdd {N d : ℕ} {r z c : ℂ} {u v a b : Zone}
    (he : u.wide=v.wide) (hn : 2*u.wide≤2^d) (haw : a.wide=2^d) (hbw : b.wide=2^d)
    (hu : u.Fits N) (hv : v.Fits N) (ha : a.Fits N) (hb : b.Fits N)
    (hab : a.Sep b) (hua : u.Sep a) (hvb : v.Sep b) :
    (chirpAdd d r z c u v a b).Sound N := by
  exact ((sound_scaleZones hu hv _ _).stack
    (sound_blockConv ha hb haw hbw hab hu hv hua (by omega) (by omega) hvb _)).stack
      (sound_scaleZones hu hv _ _)

theorem sound_signedSwap {N : ℕ} {u v : Zone} (hu : u.Fits N) (hv : v.Fits N)
    (he : u.wide=v.wide) (sep : u.Sep v) : (signedSwap N u v).Sound N :=
  .pure ((signedSwapReel_sound hu hv he sep) 0 (by change 0<1; omega)) _

theorem sound_inverseFlip {N : ℕ} {v : Zone} (hv : v.Fits N) : (inverseFlip N v).Sound N :=
  .pure ((inverseFlipReel_sound hv) 0 (by change 0<1; omega)) _

theorem sound_pairForward {N d n : ℕ} {r z : ℂ} {u v a b : Zone}
    (hu : u.wide=n) (hv : v.wide=n) (hn : 2*n≤2^d) (ha : a.wide=2^d) (hb : b.wide=2^d)
    (hU : u.Fits N) (hV : v.Fits N) (hA : a.Fits N) (hB : b.Fits N)
    (hab : a.Sep b) (hua : u.Sep a) (hub : u.Sep b)
    (hva : v.Sep a) (hvb : v.Sep b) (huv : u.Sep v) :
    (pairForward N d r z u v a b).Sound N := by
  have hf : (chirpAdd d r z 1 v u a b).Sound N :=
    sound_chirpAdd (hv.trans hu.symm) (by rw [hv]; exact hn)
      ha hb hV hU hA hB hab hva hub
  have hg : (chirpAdd d r z⁻¹ (-(u.wide:ℂ)⁻¹) u v a b).Sound N :=
    sound_chirpAdd (hu.trans hv.symm) (by rw [hu]; exact hn)
      ha hb hU hV hA hB hab hua hvb
  exact ((((sound_signedSwap hU hV (hu.trans hv.symm) huv).stack hf).stack hg).stack hf).stack
    (sound_inverseFlip hV)


theorem _root_.OAI.PowerSaving.ReelKit.FiberPair.packed_stack
    {p q : PackedReel} {u v : Zone} {n : ℕ}
    {f g : (Fin n → ℂ) → (Fin n → ℂ) → (Fin n → ℂ) × (Fin n → ℂ)}
    (hp : FiberPair p.unfold u v n f) (hq : FiberPair q.unfold u v n g) :
    FiberPair (p.stack q).unfold u v n (fun x y => g (f x y).1 (f x y).2) := by
  intro x
  simpa only [stack_go,Reel.go_stack] using (hp.stack hq) x

theorem chirpAdd_adds {d : ℕ} {r z c : ℂ} {u v a b : Zone}
    (hr : PrimRoot r (2^d)) (hz : z≠0) (he : u.wide=v.wide)
    (hn : 2*u.wide≤2^d)
    (ha : a.wide=2^d) (hb : b.wide=2^d)
    (hab : a.Sep b) (hua : u.Sep a) (hub : u.Sep b)
    (hvb : v.Sep b) (huv : u.Sep v) :
    Adds (chirpAdd d r z c u v a b).unfold v
      (fun x i => c*freq u.wide (z^2) (u.peek x) i) := by
  intro x j
  let y := (ReelKit.scaleZones u v (chirp z) (fun i => (chirp z i)⁻¹)).go x
  let w := (blockConvReel d r u v a b
    (fun i => c*chirpFilter u.wide (2^d) z i)).go y
  have hpre := scaleZones_pair he huv (chirp z) (fun i => (chirp z i)⁻¹)
  have hpost := scaleZones_pair he huv (fun i => (chirp z i)⁻¹) (chirp z)
  have hyU (k : ℕ) (hk : k<u.wide) :
      y (u.lo+k)=chirp z k*x (u.lo+k) := ((hpre x).1 k hk).1
  have hyV (k : ℕ) (hk : k<u.wide) :
      y (v.lo+k)=(chirp z k)⁻¹*x (v.lo+k) := ((hpre x).1 k hk).2
  have hconv := blockConvReel_acts hr ha hb hab
    (by omega : u.wide≤a.wide) hua hub (by omega : v.wide≤b.wide) hvb huv
      (fun i => c*chirpFilter u.wide (2^d) z i)
  have hw : w=y+lift v (fun t => cyclic (2^d)
      (fun i => c*chirpFilter u.wide (2^d) z i) (pad u.wide (u.peek t))) y :=
    hconv.go y
  have hseed : pad u.wide (u.peek y)=chirpSeed u.wide z (u.peek x) := by
    funext k
    by_cases hk : k<u.wide
    · simp only [pad,chirpSeed,ite_eq_left hk,Zone.peek]
      exact hyU k hk
    · simp only [pad,chirpSeed,ite_eq_right hk]
  have hkernel (i : ℕ) :
      cyclic (2^d) (fun t => c*chirpFilter u.wide (2^d) z t)
        (pad u.wide (u.peek y)) i =
      c*cyclic (2^d) (chirpFilter u.wide (2^d) z) (chirpSeed u.wide z (u.peek x)) i := by
    rw [hseed]
    simp only [cyclic,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hwV (k : ℕ) (hk : k<v.wide) :
      w (v.lo+k)=y (v.lo+k)+c*cyclic (2^d) (chirpFilter u.wide (2^d) z)
        (chirpSeed u.wide z (u.peek x)) k := by
    rw [hw,Pi.add_apply,lift_app,ite_eq_left (has_add hk),Nat.add_sub_cancel_left,hkernel]
  have hwU (k : ℕ) (hk : k<u.wide) : w (u.lo+k)=y (u.lo+k) := by
    rw [hw,Pi.add_apply,lift_app,ite_eq_right (not_has huv.symm hk),add_zero]
  have hcz (k : ℕ) : chirp z k≠0 := pow_ne_zero _ hz
  rw [chirpAdd,stack_go,stack_go,scaleZones_go,blockConv_go,scaleZones_go]
  change (ReelKit.scaleZones u v (fun i => (chirp z i)⁻¹) (chirp z)).go w j=_
  by_cases hd : v.has j
  · rw [ite_eq_left hd]
    obtain ⟨k,hk,rfl⟩ := has_cases hd
    have hkU : k<u.wide := by omega
    rw [((hpost w).1 k hkU).2,hwV k hk,hyV k hkU,Nat.add_sub_cancel_left]
    have hc := chirp_cyclic z hz (u.peek x) hn k hkU
    calc
      _ = (chirp z k*(chirp z k)⁻¹)*x (v.lo+k)+
          c*(chirp z k*cyclic (2^d) (chirpFilter u.wide (2^d) z)
            (chirpSeed u.wide z (u.peek x)) k) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (hcz k),one_mul,hc]
  · rw [ite_eq_right hd]
    by_cases huj : u.has j
    · obtain ⟨k,hk,rfl⟩ := has_cases huj
      rw [((hpost w).1 k hk).1,hwU k hk,hyU k hk]
      dsimp only
      rw [←mul_assoc,inv_mul_cancel₀ (hcz k),one_mul]
    · rw [(hpost w).2 j huj hd,hw,Pi.add_apply,lift_app,ite_eq_right hd,add_zero]
      exact (hpre x).2 j huj hd

variable {N d n : ℕ} {r z : ℂ} {u v a b : Zone}
    (hr : PrimRoot r (2^d)) (hz : z≠0) (hw : PrimRoot (z^2) n)
    (hu : u.wide=n) (hv : v.wide=n) (hn : 2*n≤2^d)
    (ha : a.wide=2^d) (hb : b.wide=2^d)
    (hU : u.Fits N) (hV : v.Fits N) (hA : a.Fits N) (hB : b.Fits N)
    (hab : a.Sep b) (hua : u.Sep a) (hub : u.Sep b)
    (hva : v.Sep a) (hvb : v.Sep b) (huv : u.Sep v)
include hr hz hw hu hv hn ha hb hU hV hab hua hub hva hvb huv in
theorem pairChirp_pair :
    FiberPair (pairChirp N d r z u v a b).unfold u v n
      (fun x y => (fiberFourier n (z^2) 1 x,fiberFourier n (z^2)⁻¹ (n:ℂ)⁻¹ y)) := by
  let F := fiberFourier n (z^2) 1
  let G := fiberFourier n (z^2)⁻¹ (n:ℂ)⁻¹
  have hF := (fiberPair_add hv hu huv.symm
    (chirpAdd_adds (c:=1) hr hz (hv.trans hu.symm) (by rw [hv]; exact hn)
      ha hb hab hva hvb hub huv.symm)).swap
  have hG := fiberPair_add hu hv huv
    (chirpAdd_adds (c:= -(u.wide:ℂ)⁻¹) hr (inv_ne_zero hz)
      (hu.trans hv.symm) (by rw [hu]; exact hn) ha hb hab hua hub hvb huv)
  have hF' : FiberPair (chirpAdd d r z 1 v u a b).unfold u v n
      (fun x y => (x+F y,y)) := hF
  have hG' : FiberPair (chirpAdd d r z⁻¹ (-(u.wide:ℂ)⁻¹) u v a b).unfold u v n
      (fun x y => (x,y-G x)) := by
    apply hG.congr
    intro x y
    apply Prod.ext
    · rfl
    · funext i
      change y i+ (-(u.wide:ℂ)⁻¹)*
        (∑ j : Fin n, (z⁻¹^2)^(i.val*j.val)*x j) =
        y i-(n:ℂ)⁻¹*(∑ j : Fin n, ((z^2)⁻¹)^(i.val*j.val)*x j)
      rw [hu,inv_pow,neg_mul,sub_eq_add_neg]
  have hs : FiberPair (signedSwap N u v).unfold u v n (fun x y => (-y,x)) := by
    simpa only [FiberPair,signedSwap_go] using signedSwapReel_pair hu hv hU hV huv
  have h := ((hs.packed_stack hF').packed_stack hG').packed_stack hF'
  apply h.congr
  intro x y
  change (let a := -y+F x; let b := x-G a; (a+F b,b))=(F x,G y)
  exact pair_three_shears F G
    (fun x => fiberFourier_inverse hw 1 (n:ℂ)⁻¹ (by ring) x)
    (fun x => by
      have h := fiberFourier_inverse hw.inv (n:ℂ)⁻¹ 1 (by ring) x
      simpa only [inv_inv] using h) x y

include hr hz hw hu hv hn ha hb hU hV hab hua hub hva hvb huv in
theorem pairForward_pair :
    FiberPair (pairForward N d r z u v a b).unfold u v n
      (fun x y => (fiberFourier n (z^2) 1 x,fiberFourier n (z^2) 1 y)) := by
  intro x
  let p := (pairChirp N d r z u v a b).unfold
  have hp := pairChirp_pair hr hz hw hu hv hn ha hb hU hV hab hua hub hva hvb huv x
  obtain ⟨hpair, hout⟩ := hp
  simp only [Prod.mk.injEq] at hpair
  have h1 := hpair.1
  have h2 := hpair.2
  have flip (y : Line) (j : ℕ) : (inverseFlipReel N v).go y j=
      if j<N then (if v.has j then (v.wide:ℂ) else 1)*
        y (if v.has j then v.lo+negFiberIndex v.wide (j-v.lo) else j) else y j :=
    plain_send N _ _ y j
  have outside (y : Line) (j : ℕ) (hj : ¬v.has j) :
      (inverseFlipReel N v).go y j=y j := by
    rw [flip]
    by_cases hN : j<N
    · rw [ite_eq_left hN,ite_eq_right hj,one_mul,ite_eq_right hj]
    · rw [ite_eq_right hN]
  have hgo : (pairForward N d r z u v a b).unfold.go x=(inverseFlipReel N v).go (p.go x) := by
    unfold pairForward p
    rw [stack_go,inverseFlip_go]
  refine ⟨Prod.ext ?_ ?_,?_⟩
  · funext i
    rw [hgo]
    have hi : i.val<u.wide := by rw [hu]; exact i.isLt
    have he := congrFun h1 i
    simp only [fiberRead,front,Zone.peek] at he
    simp only [fiberRead,front,Zone.peek]
    rw [outside _ _ (not_has huv.symm hi)]
    exact he
  · funext i
    rw [hgo]
    have hi : i.val<v.wide := by rw [hv]; exact i.isLt
    have hk := negFiberIndex_lt i.isLt
    have he := congrFun h2 (⟨negFiberIndex n i.val,hk⟩ : Fin n)
    simp only [fiberRead] at he
    rw [fiberFourier_read] at he
    simp only [front, Zone.peek] at he
    simp only [fiberRead,front,Zone.peek]
    rw [flip,ite_eq_left (hV _ (has_add hi)),ite_eq_left (has_add hi),Nat.add_sub_cancel_left,
      hv,ite_eq_left (has_add hi),he,freq_inverse_flip hw (v.peek x) _ i.isLt,
      ←mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt i.isLt)),one_mul,
      fiberFourier_read]
    simp [front]
  · intro j hu' hv'
    rw [hgo]
    rw [outside _ _ hv']
    exact hout j hu' hv'


end PackedReel
end
end OAI.PowerSaving.ReelKit



end

section

namespace OAI.PowerSaving.ReelKit
open Reel Stroke Zone Spectral Complex
noncomputable section



namespace PackedReel

def concat (a : ℕ → PackedReel) : ℕ → PackedReel
  | 0 => idle 0
  | k+1 => (concat a k).stack (a k)



theorem body_beats_concat (a : ℕ → PackedReel) (n d : ℕ)
    (same : ∀ j<n,(a j).body.beats=d) : (concat a n).body.beats=n*d := by
  induction n with
  | zero => simp only [concat,idle,Reel.wait,zero_mul]
  | succ n ih =>
    rw [concat,body_beats_stack,ih (fun j hj=>same j (by omega)),same n (by omega),Nat.succ_mul]

theorem sound_concat {a : ℕ → PackedReel} {n N : ℕ}
    (sound : ∀ j<n,(a j).Sound N) : (concat a n).Sound N := by
  induction n with
  | zero => exact ⟨Reel.sound_wait _ _,sound_idStroke _⟩
  | succ n ih => exact (ih fun j hj=>sound j (by omega)).stack (sound n (by omega))

def replicate (p q : ℕ) (a : PackedReel) : PackedReel :=
  ⟨repeatReel p q a.body,repeatStroke p q a.tail,by
    intro i
    simp only [repeatStroke]
    split
    · rw [a.quiet]
      simpa only [Nat.mul_comm] using Nat.div_add_mod i p
    · rfl⟩

theorem repeat_unfold (p q : ℕ) (a : PackedReel) :
    (replicate p q a).unfold=repeatReel p q a.unfold := by
  change Reel.mk (a.body.beats+1) _=Reel.mk (a.body.beats+1) _
  congr 1
  funext t
  by_cases ht : t<a.body.beats <;> simp [unfold,replicate,repeatReel,Reel.stack,Reel.tick,ht]

theorem sound_repeat {p q : ℕ} {a : PackedReel} (ha : a.Sound p) :
    (replicate p q a).Sound (q*p) := ⟨repeatReel_sound ha.1,repeatStroke_sound ha.2⟩

@[simp] theorem body_beats_repeat (p q : ℕ) (a : PackedReel) :
    (replicate p q a).body.beats=a.body.beats := rfl

def batchPair (s n d : ℕ) (r z : ℂ) (k : ℕ) : PackedReel :=
  pairForward (16*s) d r z (batchFiber s n (2*k))
    (batchFiber s n (2*k+1)) (batchA s d k) (batchB s d k)

def batchForward (s n d : ℕ) (r z : ℂ) : PackedReel :=
  concat (batchPair s n d r z) 8

def manyFiber (s n d q : ℕ) (r z : ℂ) : PackedReel :=
  replicate (16*s) (q/16) (batchForward s n d r z)

def packedAxis (N s b : ℕ) (p : PackedReel) : PackedReel :=
  ((permutation N (unpackAxisIndex s b)).stack p).stack (permutation N (packAxisIndex s b))

def stridedAxis (a s b n d : ℕ) (r z : ℂ) : PackedReel :=
  packedAxis (a*s*b) s b (manyFiber s n d (a*b) r z)





theorem sound_batchPair {s n d k : ℕ} {r z : ℂ} (hs : n≤s)
    (hn : 2*n≤2^d) (hd : 2^d≤4*s) (hk : k<8) : (batchPair s n d r z k).Sound (16*s) := by
  have H := batchZones s n d k hs hd hk
  exact sound_pairForward rfl rfl hn rfl rfl
    (batchFiber_fits hs (by omega)) (batchFiber_fits hs (by omega))
    H.aFits H.bFits H.ab H.ua H.ub H.va H.vb (batchFiber_sep hs (by omega))

theorem sound_batchForward {s n d : ℕ} {r z : ℂ} (hs : n≤s)
    (hn : 2*n≤2^d) (hd : 2^d≤4*s) : (batchForward s n d r z).Sound (16*s) :=
  sound_concat fun _ hk=>sound_batchPair hs hn hd hk



theorem sound_manyFiber {s n d q : ℕ} {r z : ℂ} (hs : n≤s)
    (hn : 2*n≤2^d) (hd : 2^d≤4*s) (hq : 16∣q) : (manyFiber s n d q r z).Sound (q*s) := by
  have H := sound_repeat (q:=q/16) (sound_batchForward (r:=r) (z:=z) hs hn hd)
  rw [←Nat.mul_assoc,Nat.div_mul_cancel hq] at H
  exact H

theorem packedAxis_action (N s b : ℕ) (p : PackedReel) (x : Line) :
    (packedAxis N s b p).unfold.go x =
      (permReel N (packAxisIndex s b)).go
        (p.unfold.go ((permReel N (unpackAxisIndex s b)).go x)) := by
  simp only [packedAxis,stack_go,permutation_go]

theorem sound_packedAxis {a s b : ℕ} {p : PackedReel} (hp : p.Sound (a*b*s)) :
    (packedAxis (a*s*b) s b p).Sound (a*s*b) := by
  rw [Nat.mul_right_comm a b s] at hp
  exact ((sound_permutation _ fun _ hk=>unpackAxisIndex_lt hk).stack hp).stack
    (sound_permutation _ fun _ hk=>packAxisIndex_lt hk)



theorem sound_stridedAxis {a s b n d : ℕ} {r z : ℂ} (hs : n≤s)
    (hn : 2*n≤2^d) (hd : 2^d≤4*s) (hq : 16∣a*b) :
    (stridedAxis a s b n d r z).Sound (a*s*b) :=
  sound_packedAxis (sound_manyFiber hs hn hd hq)

section
variable {s n d k : ℕ} {r z : ℂ}
    (hr : PrimRoot r (2^d)) (hz : z≠0) (hw : PrimRoot (z^2) n)
    (hs : n≤s) (hn : 2*n≤2^d) (hd : 2^d≤4*s)

include hr hz hw hs hn hd in
theorem batchPair_correct (hk : k<8) :
    FiberPair (batchPair s n d r z k).unfold
      (batchFiber s n (2*k)) (batchFiber s n (2*k+1)) n
      (fun x y => (fiberFourier n (z^2) 1 x,fiberFourier n (z^2) 1 y)) := by
  have H := batchZones s n d k hs hd hk
  intro x
  simpa only [batchPair] using
    pairForward_pair hr hz hw rfl rfl hn rfl rfl
      (batchFiber_fits hs (by omega)) (batchFiber_fits hs (by omega))
      H.ab H.ua H.ub H.va H.vb (batchFiber_sep hs (by omega)) x

include hr hz hw hs hn hd in
theorem batchPrefix_correct :
    ∀ k≤8, ∀ x : Line, ∀ j : ℕ,
    fiberRead (batchFiber s n j) n ((concat (batchPair s n d r z) k).unfold.go x) =
      if j<2*k then fiberFourier n (z^2) 1 (fiberRead (batchFiber s n j) n x)
      else fiberRead (batchFiber s n j) n x := by
  intro k
  induction k with
  | zero => simp [concat,idle_unfold]
  | succ k ih =>
    intro hk x j
    let y := (concat (batchPair s n d r z) k).unfold.go x
    obtain ⟨pair, outside⟩ := batchPair_correct hr hz hw hs hn hd (show k<8 by omega) y
    have old (j : ℕ) := ih (show k≤8 by omega) x j
    rw [concat, stack_go]
    change fiberRead _ _ ((batchPair s n d r z k).unfold.go y) = _
    have old' : ∀ j, fiberRead (batchFiber s n j) n y = if j<2*k then
        fiberFourier n (z^2) 1 (fiberRead (batchFiber s n j) n x)
        else fiberRead (batchFiber s n j) n x := old
    clear_value y
    generalize (batchPair s n d r z k).unfold.go y = Y at pair outside ⊢
    by_cases even : j=2*k
    · subst j
      rw [(Prod.mk.inj pair).1, old' _, ite_eq_right (by omega), ite_eq_left (by omega)]
    by_cases odd : j=2*k+1
    · subst j
      rw [(Prod.mk.inj pair).2, old' _, ite_eq_right (by omega), ite_eq_left (by omega)]
    calc
      _ = fiberRead (batchFiber s n j) n y := funext fun i => outside _
        (not_has (batchFiber_sep hs (Ne.symm even)) i.isLt) (not_has (batchFiber_sep hs (Ne.symm odd)) i.isLt)
      _ = _ := by simpa only [show (j<2*(k+1)) ↔ j<2*k by omega] using old' j

include hr hz hw hs hn hd in
theorem batchForward_correct (x : Line) (j : ℕ) (hj : j<16) :
    fiberRead (batchFiber s n j) n ((batchForward s n d r z).unfold.go x) =
      fiberFourier n (z^2) 1 (fiberRead (batchFiber s n j) n x) := by
  unfold batchForward
  rw [batchPrefix_correct hr hz hw hs hn hd 8 le_rfl,ite_eq_left (by omega)]

include hr hz hw hs hn hd in
theorem batchForward_preserves (x : Line) (i : ℕ)
    (hi : ∀ j<16, ¬(batchFiber s n j).has i) :
    (batchForward s n d r z).unfold.go x i=x i := by
  have H : ∀ k≤8, (concat (batchPair s n d r z) k).unfold.go x i=x i := by
    intro k
    induction k with
    | zero => intro hk; simp [concat,idle_unfold]
    | succ k ih =>
      intro hk
      rw [concat,stack_go]
      exact ((batchPair_correct hr hz hw hs hn hd (show k<8 by omega) _).2 i
        (hi _ (by omega)) (hi _ (by omega))).trans (ih (by omega))
  exact H 8 le_rfl
end

theorem batchForward_cell {s n d : ℕ} {r z : ℂ}
    (hr : PrimRoot r (2^d)) (hz : z≠0) (hw : PrimRoot (z^2) n)
    (hs : n≤s) (hn : 2*n≤2^d) (hd : 2^d≤4*s) (x : Line)
    {j i : ℕ} (hj : j<16) (hi : i<s) :
    (batchForward s n d r z).unfold.go x (j*s+i) =
      if i<n then freq n (z^2) (fun k => x (j*s+k)) i else x (j*s+i) := by
  by_cases active : i<n
  · rw [ite_eq_left active]
    have eq := congrFun (batchForward_correct hr hz hw hs hn hd x j hj) ⟨i,active⟩
    generalize (batchForward s n d r z).unfold.go x = Y at eq ⊢
    simp only [fiberRead,fiberFourier_read,front,batchFiber,one_mul] at eq
    exact eq
  · rw [ite_eq_right active]
    apply batchForward_preserves hr hz hw hs hn hd
    intro k _ hit
    have left := hit.1
    have right := hit.2
    change k*s ≤ j*s+i at left
    change j*s+i < k*s+n at right
    rcases lt_trichotomy k j with lt|rfl|gt
    · have bound := Nat.mul_le_mul_right s lt; rw [Nat.succ_mul] at bound; omega
    · omega
    · have bound := Nat.mul_le_mul_right s gt; rw [Nat.succ_mul] at bound; omega

theorem manyFiber_cell {s n d q : ℕ} {r z : ℂ}
    (hr : PrimRoot r (2^d)) (hz : z≠0) (hw : PrimRoot (z^2) n)
    (hs : n≤s) (hn : 2*n≤2^d) (hd : 2^d≤4*s) (hq : 16∣q)
    (x : Line) {j i : ℕ} (hj : j<q) (hi : i<s) :
    (manyFiber s n d q r z).unfold.go x (j*s+i) =
      if i<n then freq n (z^2) (fun k => x (j*s+k)) i else x (j*s+i) := by
  have hj' : j < q/16*16 := by rw [Nat.div_mul_cancel hq]; exact hj
  have hk : j/16<q/16 := (Nat.div_lt_iff_lt_mul (by decide : 0<16)).2 hj'
  have hm : j%16<16 := Nat.mod_lt _ (by decide)
  have H (k : ℕ) : j/16*(16*s)+(j%16*s+k)=j*s+k := by
    calc
      _ = (16*(j/16)+j%16)*s+k := by ring
      _ = _ := by rw [Nat.div_add_mod]
  unfold manyFiber
  rw [repeat_unfold]
  conv_lhs => rw [←H i]
  rw [repeatReel_go (sound_batchForward hs hn hd).unfold x hk (DigitArith.lt_join hm hi),
    batchForward_cell hr hz hw hs hn hd _ hm hi]
  by_cases h : i<n
  · simp only [ite_eq_left h]
    exact congrFun (freq_congr (fun k _ => congrArg x (H k)) _) i
  · simp only [ite_eq_right h]
    exact congrArg x (H i)

theorem stridedAxis_cell {a s b n d : ℕ} {r z : ℂ}
    (hr : PrimRoot r (2^d)) (hz : z≠0) (hw : PrimRoot (z^2) n)
    (hs : n≤s) (hn : 2*n≤2^d) (hd : 2^d≤4*s) (hq : 16∣a*b)
    (x : Line) {o i j : ℕ} (ho : o<a) (hi : i<s) (hj : j<b) :
    (stridedAxis a s b n d r z).unfold.go x ((o*s+i)*b+j) =
      if i<n then freq n (z^2) (fun k => x ((o*s+k)*b+j)) i
      else x ((o*s+i)*b+j) := by
  let y := (permReel (a*s*b) (unpackAxisIndex s b)).go x
  have hidx : (o*s+i)*b+j<a*s*b :=
    DigitArith.lt_join (DigitArith.lt_join ho hi) hj
  have hrow : o*b+j<a*b := DigitArith.lt_join ho hj
  have hy (k : ℕ) (hk : k<s) :
      y ((o*b+j)*s+k)=x ((o*s+k)*b+j) := by
    have hK := DigitArith.lt_join hrow hk
    unfold y
    rw [permReel_go,ite_eq_left (by rw [show a*s*b=a*b*s by ring]; exact hK),
      unpackAxisIndex_join hk hj]
  rw [stridedAxis,packedAxis_action,permReel_go,ite_eq_left hidx,packAxisIndex_join hi hj]
  have H := manyFiber_cell hr hz hw hs hn hd hq y hrow hi
  rw [show (permReel (a*s*b) (unpackAxisIndex s b)).go x=y from rfl,H]
  by_cases h : i<n
  · simp only [ite_eq_left h]
    exact congrFun (freq_congr (fun k hk => hy k (hk.trans_le hs)) _) i
  · simp only [ite_eq_right h]
    exact hy i hi


@[simp] theorem body_beats_batchPair (s n d : ℕ) (r z : ℂ) (k : ℕ) :
    (batchPair s n d r z k).body.beats=24*d+90 := body_beats_pairForward ..

@[simp] theorem body_beats_batchForward (s n d : ℕ) (r z : ℂ) :
    (batchForward s n d r z).body.beats=8*(24*d+90) :=
  body_beats_concat _ _ _ (fun _ _=>body_beats_batchPair ..)

@[simp] theorem body_beats_manyFiber (s n d q : ℕ) (r z : ℂ) :
    (manyFiber s n d q r z).body.beats=8*(24*d+90) := body_beats_batchForward ..

@[simp] theorem body_beats_packedAxis (N s b : ℕ) (p : PackedReel) :
    (packedAxis N s b p).body.beats=p.body.beats := by
  simp only [packedAxis,body_beats_stack,permutation,pure,Reel.wait,zero_add,add_zero]

@[simp] theorem body_beats_stridedAxis (a s b n d : ℕ) (r z : ℂ) :
    (stridedAxis a s b n d r z).body.beats=8*(24*d+90) := by
  rw [stridedAxis,body_beats_packedAxis,body_beats_manyFiber]

end PackedReel
end
end OAI.PowerSaving.ReelKit



end

section

namespace OAI.PowerSaving.RAM.Bench
open ReelKit ReelKit.Reel ReelKit.Stroke ReelKit.Zone Spectral Complex Ty
noncomputable section
universe U
variable {ι : Type U} {m : Bool} {c : Bench m ι}

namespace PackedComputes


section
variable {D : ι → ℕ} {r : ι → ℂ} {U V A B : ι → Zone} {F : ι → Line}
    (hr : c.RootData D r) (hI : c.HasIConst)
    (hU : c.ZoneWords U) (hV : c.ZoneWords V) (hA : c.ZoneWords A) (hB : c.ZoneWords B)

include hr hI hU hA hB in
theorem paddedConv (hF : c.LineConj F) :
    c.PackedComputes fun i=>PackedReel.paddedConv (D i) (r i) (U i) (A i) (B i) (F i) := by
  have S : c.ZoneWords fun i=>(A i).slim (U i).wide := ⟨hA.1,hU.2⟩
  have pos := addScaled S hU hI ((LineConj.rat 1).congr fun _ _=>Rat.cast_one)
  have neg := addScaled S hU hI ((LineConj.rat (-1)).congr fun _ _=>by push_cast; rfl)
  exact ((pos.stack (cyclicConv hr hI hA hB hF)).stack neg).stack
    (cyclicConv hr hI hA hB hF.neg)

include hr hI hU hV hA hB in
theorem blockConv (hF : c.LineConj F) :
    c.PackedComputes fun i=>PackedReel.blockConv (D i) (r i) (U i) (V i) (A i) (B i) (F i) := by
  have S : c.ZoneWords fun i=>(B i).slim (V i).wide := ⟨hB.1,hV.2⟩
  have pos := addScaled hV S hI ((LineConj.rat 1).congr fun _ _=>Rat.cast_one)
  have neg := addScaled hV S hI ((LineConj.rat (-1)).congr fun _ _=>by push_cast; rfl)
  exact (((paddedConv hr hI hU hA hB hF).stack pos).stack
    (paddedConv hr hI hU hA hB hF.neg)).stack neg
end

theorem chirpAdd {D : ι → ℕ} {r z t : ι → ℂ} {U V A B : ι → Zone}
    (hr : c.RootData D r) (hI : c.HasIConst) (hz : c.ConjComputes z)
    (hne : ∀ k,z k≠0) (ht : c.ConjComputes t)
    (hU : c.ZoneWords U) (hV : c.ZoneWords V) (hA : c.ZoneWords A) (hB : c.ZoneWords B) :
    c.PackedComputes fun k=>PackedReel.chirpAdd (D k) (r k) (z k) (t k)
      (U k) (V k) (A k) (B k) := by
  have hp := LineComputes.chirp hz.1
  have hi := hp.inv fun k i=>pow_ne_zero _ (hne k)
  have hf := LineConj.chirpFilter hz hne hU.2 hr.2.1
  have hF : c.LineConj fun k i=>t k*chirpFilter (U k).wide (2^D k) (z k) i :=
    ⟨(LineComputes.const ht.1).mul hf.1,
      ((LineComputes.const ht.2).mul hf.2).congr fun _ _=>(map_mul _ _ _).symm⟩
  exact ((scaleZones hU hV hp hi).stack
    (blockConv hr hI hU hV hA hB hF)).stack (scaleZones hU hV hi hp)

theorem signedSwap {N : ι → ℕ} {U V : ι → Zone}
    (hN : c.PolyWord N) (hU : c.ZoneWords U) (hV : c.ZoneWords V) :
    c.PackedComputes fun i=>PackedReel.signedSwap (N i) (U i) (V i) :=
  pure (StrokeComputes.of_tick (ReelComputes.signedSwapReel hN hU hV)) _

theorem inverseFlip {N : ι → ℕ} {V : ι → Zone} (hN : c.PolyWord N) (hV : c.ZoneWords V) :
    c.PackedComputes fun i=>PackedReel.inverseFlip (N i) (V i) :=
  pure (StrokeComputes.of_tick (ReelComputes.inverseFlipReel hN hV)) _

theorem pairForward {N D : ι → ℕ} {r z : ι → ℂ} {U V A B : ι → Zone}
    (hN : c.PolyWord N) (hr : c.RootData D r) (hI : c.HasIConst)
    (hz : c.ConjComputes z) (hne : ∀ k,z k≠0)
    (hU : c.ZoneWords U) (hV : c.ZoneWords V) (hA : c.ZoneWords A) (hB : c.ZoneWords B)
    (hpos : ∀ k,0<(U k).wide) :
    c.PackedComputes fun k=>PackedReel.pairForward (N k) (D k) (r k) (z k)
      (U k) (V k) (A k) (B k) := by
  have one : c.ConjComputes (fun _=>(1:ℂ)) :=
    ⟨PolyCan.one,PolyCan.one.congr fun _=>by simp⟩
  have iz : c.ConjComputes (fun k=>(z k)⁻¹) :=
    ⟨hz.1.inv hne,(hz.2.inv fun k=>(map_ne_zero (starRingEnd ℂ)).mpr (hne k)).congr
      fun _=>(map_inv₀ _ _).symm⟩
  have hc : c.Computes sc (fun k=>-((U k).wide:ℂ)⁻¹) :=
    ((Computes.cast hU.2).inv fun k=>Nat.cast_ne_zero.mpr (hpos k).ne').neg
  have ht : c.ConjComputes (fun k=>-((U k).wide:ℂ)⁻¹) := ⟨hc,hc.congr fun _=>by simp⟩
  have hf := chirpAdd hr hI hz hne one hV hU hA hB
  have hg := chirpAdd hr hI iz (fun k=>inv_ne_zero (hne k)) ht hU hV hA hB
  exact ((((signedSwap hN hU hV).stack hf).stack hg).stack hf).stack (inverseFlip hN hV)

theorem concat_const {A : ι → ℕ → PackedReel} (n : ℕ)
    (h : ∀ j<n,c.PackedComputes fun i=>A i j) :
    c.PackedComputes fun i=>PackedReel.concat (A i) n := by
  induction n with
  | zero => exact idle (.wc 0)
  | succ n ih => exact (ih fun j hj=>h j (by omega)).stack (h n (by omega))

theorem replicate {P Q : ι → ℕ} {A : ι → PackedReel}
    (hP : c.PolyWord P) (hQ : c.PolyWord Q) (hA : c.PackedComputes A) :
    c.PackedComputes fun i=>PackedReel.replicate (P i) (Q i) (A i) :=
  ⟨ReelComputes.repeatReel hP hQ hA.1,
    StrokeComputes.of_tick (ReelComputes.repeatReel hP hQ hA.2.tick)⟩

theorem batchPair {S N D K : ι → ℕ} {r z : ι → ℂ}
    (hS : c.PolyWord S) (hN : c.PolyWord N) (hK : c.PolyWord K)
    (hr : c.RootData D r) (hI : c.HasIConst) (hz : c.ConjComputes z)
    (hne : ∀ k,z k≠0) (hpos : ∀ k,0<N k) :
    c.PackedComputes fun k=>PackedReel.batchPair (S k) (N k) (D k) (r k) (z k) (K k) := by
  let u : ι → Zone := fun k=>batchFiber (S k) (N k) (2*K k)
  let v : ι → Zone := fun k=>batchFiber (S k) (N k) (2*K k+1)
  let a : ι → Zone := fun k=>batchA (S k) (D k) (K k)
  let b : ι → Zone := fun k=>batchB (S k) (D k) (K k)
  have hU : c.ZoneWords u := ⟨((WordIn.wc 2).mul hK).mul hS,hN⟩
  have hV : c.ZoneWords v := ⟨(((WordIn.wc 2).mul hK).add (.wc 1)).mul hS,hN⟩
  have hbase : c.PolyWord fun k=>batchScratch (S k) (K k) :=
    iteN (Decides.lt hK (.wc 4)) ((WordIn.wc 8).mul hS) (.wc 0)
  have hA : c.ZoneWords a := ⟨hbase,hr.2.1⟩
  have hB : c.ZoneWords b := ⟨hbase.add hr.2.1,hr.2.1⟩
  exact pairForward ((WordIn.wc 16).mul hS) hr hI hz hne hU hV hA hB hpos

theorem batchForward {S N D : ι → ℕ} {r z : ι → ℂ}
    (hS : c.PolyWord S) (hN : c.PolyWord N)
    (hr : c.RootData D r) (hI : c.HasIConst) (hz : c.ConjComputes z)
    (hne : ∀ k,z k≠0) (hpos : ∀ k,0<N k) :
    c.PackedComputes fun k=>PackedReel.batchForward (S k) (N k) (D k) (r k) (z k) :=
  concat_const 8 (fun j _=>batchPair hS hN (.wc j) hr hI hz hne hpos)

theorem manyFiber {S N D Q : ι → ℕ} {r z : ι → ℂ}
    (hS : c.PolyWord S) (hN : c.PolyWord N) (hQ : c.PolyWord Q)
    (hr : c.RootData D r) (hI : c.HasIConst) (hz : c.ConjComputes z)
    (hne : ∀ k,z k≠0) (hpos : ∀ k,0<N k) :
    c.PackedComputes fun k=>PackedReel.manyFiber (S k) (N k) (D k) (Q k) (r k) (z k) :=
  replicate ((WordIn.wc 16).mul hS) (hQ.div (.wc 16))
    (batchForward hS hN hr hI hz hne hpos)

theorem packedAxis {A S B : ι → ℕ} {P : ι → PackedReel}
    (hA : c.PolyWord A) (hS : c.PolyWord S) (hB : c.PolyWord B) (hP : c.PackedComputes P) :
    c.PackedComputes fun k=>PackedReel.packedAxis (A k*S k*B k) (S k) (B k) (P k) := by
  have pre : c.PackedComputes fun k=>PackedReel.permutation (A k*S k*B k) (unpackAxisIndex (S k) (B k)) :=
    pure (StrokeComputes.of_tick (ReelComputes.unpackAxisReel hA hS hB)) _
  have post : c.PackedComputes fun k=>PackedReel.permutation (A k*S k*B k) (packAxisIndex (S k) (B k)) :=
    pure (StrokeComputes.of_tick (ReelComputes.packAxisReel hA hS hB)) _
  exact (pre.stack hP).stack post

theorem stridedAxis {A S B N D : ι → ℕ} {r z : ι → ℂ}
    (hA : c.PolyWord A) (hS : c.PolyWord S) (hB : c.PolyWord B) (hN : c.PolyWord N)
    (hr : c.RootData D r) (hI : c.HasIConst) (hz : c.ConjComputes z)
    (hne : ∀ k,z k≠0) (hpos : ∀ k,0<N k) :
    c.PackedComputes fun k=>PackedReel.stridedAxis (A k) (S k) (B k) (N k) (D k) (r k) (z k) :=
  packedAxis hA hS hB (manyFiber hS hN (hA.mul hB) hr hI hz hne hpos)

end PackedComputes
end
end OAI.PowerSaving.RAM.Bench



end

section

namespace OAI.PowerSaving.ReelKit.PackedReel
open ReelKit Reel Stroke Zone Spectral Complex AxisTensor
noncomputable section

def outerLift (a b : ℕ) (p : PackedReel) : PackedReel :=
  packedAxis (a*b) a b (replicate a b p)

theorem outerLift_apply {a b : ℕ} {p : PackedReel} (hp : p.Sound a)
    (x : Line) {i j : ℕ} (hi : i<a) (hj : j<b) :
    (outerLift a b p).unfold.go x (i*b+j)=p.unfold.go (fun k => x (k*b+j)) i := by
  rw [outerLift,packedAxis_action,repeat_unfold]
  let y := (permReel (a*b) (unpackAxisIndex a b)).go x
  have hy (k : ℕ) (hk : k<a) : y (j*a+k)=x (k*b+j) := by
    have he := unpackAxisIndex_join (o:=0) hk hj
    simp only [zero_mul,zero_add] at he
    unfold y
    rw [permReel_go,ite_eq_left (by rw [Nat.mul_comm a b]; exact DigitArith.lt_join hj hk),he]
  have hpack := packAxisIndex_join (o:=0) hi hj
  simp only [zero_mul,zero_add] at hpack
  rw [permReel_go,ite_eq_left (DigitArith.lt_join hi hj),hpack,
    repeatReel_go hp.unfold y hj hi]
  unfold Reel.go
  rw [reach_idxApply hp.unfold _ _ le_rfl _ hi,reach_idxApply hp.unfold _ _ le_rfl _ hi]
  exact idxApply_congr _ hy i

theorem sound_outerLift {a b : ℕ} {p : PackedReel} (hp : p.Sound a) :
    (outerLift a b p).Sound (a*b) := by
  simpa only [outerLift,one_mul] using
    sound_packedAxis (a:=1) (s:=a) (b:=b) (p:=replicate a b p)
      (by simpa only [one_mul] using sound_repeat (q:=b) hp)

theorem stridedAxis_apply {a s b n d : ℕ} {r z : ℂ}
    (hr : PrimRoot r (2^d)) (hz : z≠0) (hw : PrimRoot (z^2) n)
    (hs : n≤s) (hn : 2*n≤2^d) (hd : 2^d≤4*s) (hq : 16∣a*b)
    (x : Line) {o i j : ℕ} (ho : o<a) (hi : i<s) (hj : j<b) :
    (stridedAxis a s b n d r z).unfold.go x ((o*s+i)*b+j) =
      idxApply s (paddedFourier n (z^2)) (fun k => x ((o*s+k)*b+j)) i := by
  rw [stridedAxis_cell hr hz hw hs hn hd hq x ho hi hj,paddedFourier_apply hs hi]

theorem creates_tensor_step (s : Axes) (X : ℕ → IdxMat) (l : ℕ) {rows cols : PackedReel}
    (row : ∀ x a, a<extent s l → ∀ b, b<s l →
      rows.unfold.go x (a*s l+b) = idxApply (s l) (X l) (fun k => x (a*s l+k)) b)
    (col : ∀ x a, a<extent s l → ∀ b, b<s l →
      cols.unfold.go x (a*s l+b) = idxApply (extent s l) (axisKron s X l) (fun k => x (k*s l+b)) a) :
    Creates (rows.stack cols).unfold (extent s (l+1)) (frame _ (axisKron s X (l+1))) := by
  refine creates_of_join fun x a b ha hb => ?_
  rw [stack_go, col _ _ ha _ hb]
  exact idxApply_congr _ (fun k hk => row x k hk b hb) a

def groupPair (s n d : Axes) (r z : Line) : PackedReel :=
  (stridedAxis (s 0) (s 1) 1 (n 1) (d 1) (r 1) (z 1)).stack
    (stridedAxis 1 (s 0) (s 1) (n 0) (d 0) (r 0) (z 0))

theorem groupPair_creates {s n d : Axes} {r z : Line}
    (h0 : BatchAxisData (s 0) (n 0) (d 0) (r 0) (z 0))
    (h1 : BatchAxisData (s 1) (n 1) (d 1) (r 1) (z 1)) :
    Creates (groupPair s n d r z).unfold (extent s 2)
      (frame (extent s 2) (axisKron s (fun i => paddedFourier (n i) ((z i)^2)) 2)) := by
  apply creates_tensor_step s _ 1
  · intro x k hk b hb
    have h := stridedAxis_apply h1.root h1.chirp_ne h1.chirp_root h1.size h1.lower h1.upper
      (a:=s 0) (b:=1) (by simpa using h0.div) x (by simpa [extent] using hk) hb (j:=0) (by decide)
    simpa only [Nat.mul_one,Nat.add_zero] using h
  · intro x a ha j hj
    have h := stridedAxis_apply h0.root h0.chirp_ne h0.chirp_root h0.size h0.lower h0.upper
      (a:=1) (b:=s 1) (by simpa using h1.div) x (o:=0) (by decide) (by simpa [extent] using ha) hj
    simpa only [zero_mul,zero_add,axisKron_one_apply (by simpa [extent] using ha : a<s 0)] using h

theorem sound_groupPair {s n d : Axes} {r z : Line}
    (h0 : BatchAxisData (s 0) (n 0) (d 0) (r 0) (z 0))
    (h1 : BatchAxisData (s 1) (n 1) (d 1) (r 1) (z 1)) :
    (groupPair s n d r z).Sound (extent s 2) := by
  have A := sound_stridedAxis (a:=s 0) (b:=1) (r:=r 1) (z:=z 1)
    h1.size h1.lower h1.upper (by simpa using h0.div)
  have B := sound_stridedAxis (a:=1) (b:=s 1) (r:=r 0) (z:=z 0)
    h0.size h0.lower h0.upper (by simpa using h1.div)
  simp only [Nat.mul_one,Nat.one_mul] at A B
  simpa only [groupPair,extent,one_mul] using A.stack B

def appendGroup (s n d : Axes) (r z : Line) (l : ℕ) (p : PackedReel) : PackedReel :=
  (stridedAxis (extent s l) (s l) 1 (n l) (d l) (r l) (z l)).stack
    (outerLift (extent s l) (s l) p)

theorem appendGroup_creates {s n d : Axes} {r z : Line} {l : ℕ} {p : PackedReel}
    (hp : p.Sound (extent s l))
    (hc : Creates p.unfold (extent s l)
      (frame (extent s l) (axisKron s (fun i => paddedFourier (n i) ((z i)^2)) l)))
    (h : BatchAxisData (s l) (n l) (d l) (r l) (z l)) (hq : 16∣extent s l) :
    Creates (appendGroup s n d r z l p).unfold (extent s (l+1))
      (frame (extent s (l+1)) (axisKron s (fun i => paddedFourier (n i) ((z i)^2)) (l+1))) := by
  apply creates_tensor_step s _ l
  · intro x a ha b hb
    simpa only [Nat.mul_one,Nat.add_zero] using
      stridedAxis_apply h.root h.chirp_ne h.chirp_root h.size h.lower h.upper
        (a:=extent s l) (b:=1) (by simpa using hq) x ha hb (j:=0) (by decide)
  · intro x a ha b hb
    rw [outerLift_apply hp x ha hb, creates_iff_apply.mp hc _ _ ha]

theorem sound_appendGroup {s n d : Axes} {r z : Line} {l : ℕ} {p : PackedReel}
    (hp : p.Sound (extent s l)) (h : BatchAxisData (s l) (n l) (d l) (r l) (z l))
    (hq : 16∣extent s l) :
    (appendGroup s n d r z l p).Sound (extent s (l+1)) := by
  have A := sound_stridedAxis (a:=extent s l) (b:=1) (r:=r l) (z:=z l)
    h.size h.lower h.upper (by simpa using hq)
  simp only [mul_one] at A
  exact A.stack (sound_outerLift hp)

@[simp] theorem body_beats_outerLift (a b : ℕ) (p : PackedReel) :
    (outerLift a b p).body.beats=p.body.beats := by
  rw [outerLift,body_beats_packedAxis,body_beats_repeat]

@[simp] theorem body_beats_groupPair (s n d : Axes) (r z : Line) :
    (groupPair s n d r z).body.beats=8*(24*d 0+90)+8*(24*d 1+90) := by
  simp only [groupPair,body_beats_stack,body_beats_stridedAxis]
  omega

@[simp] theorem body_beats_appendGroup (s n d : Axes) (r z : Line) (l : ℕ) (p : PackedReel) :
    (appendGroup s n d r z l p).body.beats=p.body.beats+8*(24*d l+90) := by
  simp only [appendGroup,body_beats_stack,body_beats_stridedAxis,body_beats_outerLift]
  omega

def padBodyTo (t : ℕ) (p : PackedReel) : PackedReel :=
  ⟨p.body.stack (Reel.wait (t-p.body.beats)),p.tail,p.quiet⟩

theorem padBodyTo_go (t : ℕ) (p : PackedReel) (x : Line) :
    (padBodyTo t p).unfold.go x=p.unfold.go x := by
  rw [go,go]
  simp only [padBodyTo,Reel.go_stack,Reel.go_wait]

theorem sound_padBodyTo {N : ℕ} {p : PackedReel} (hp : p.Sound N) (t : ℕ) :
    (padBodyTo t p).Sound N := ⟨hp.1.stack (Reel.sound_wait _ _),hp.2⟩

theorem body_beats_padBodyTo {t : ℕ} {p : PackedReel} (hp : p.body.beats≤t) :
    (padBodyTo t p).body.beats=t := by
  change p.body.beats+(t-p.body.beats)=t
  omega

end
end OAI.PowerSaving.ReelKit.PackedReel

namespace OAI.PowerSaving.AxisTensor
open ReelKit ReelKit.Reel Spectral
noncomputable section

def outerPackedRaw (s n d : Axes) (r z : Line) (l j : ℕ) : PackedReel :=
  let S := shiftedAxes s (2*j)
  let N := shiftedAxes n (2*j)
  let D := shiftedAxes d (2*j)
  let R : Line := fun k=>r (2*j+k)
  let Z : Line := fun k=>z (2*j+k)
  let p := PackedReel.groupPair S N D R Z
  if groupWidth l j=2 then p else PackedReel.appendGroup S N D R Z 2 p

def outerPackedDepth (l D : ℕ) : ℕ :=
  (if l%2=0 then 2 else 3)*(8*(24*D+90))+1

def outerPackedGroup (s n d : Axes) (r z : Line) (l D j : ℕ) : Reel :=
  (PackedReel.padBodyTo (outerPackedDepth l D-1) (outerPackedRaw s n d r z l j)).unfold

theorem outerPackedDepth_pos (l D : ℕ) : 0<outerPackedDepth l D := by
  unfold outerPackedDepth
  omega

theorem outerPackedDepth_le (l D : ℕ) : outerPackedDepth l D≤groupDepth D := by
  unfold outerPackedDepth groupDepth
  split <;> omega


theorem outerPackedRaw_spec {s n d : Axes} {r z : Line} {l j : ℕ}
    (hj : j<groupCount l) (hdata : ∀ i<l,BatchAxisData (s i) (n i) (d i) (r i) (z i)) :
    (outerPackedRaw s n d r z l j).Sound (groupedAxes s l j) ∧
    Creates (outerPackedRaw s n d r z l j).unfold (groupedAxes s l j)
      (frame (groupedAxes s l j)
        (groupedMatrices s (fun i => paddedFourier (n i) ((z i)^2)) l j)) := by
  let S := shiftedAxes s (2*j)
  let N := shiftedAxes n (2*j)
  let E := shiftedAxes d (2*j)
  let R : Line := fun k=>r (2*j+k)
  let Z : Line := fun k=>z (2*j+k)
  have hW := groupWidth_two_three hj
  have H (i : ℕ) (hi : i<groupWidth l j) : BatchAxisData (S i) (N i) (E i) (R i) (Z i) :=
    hdata _ (groupIndex_lt hj hi)
  have h0 := H 0 (by omega)
  have h1 := H 1 (by omega)
  have hp := PackedReel.sound_groupPair h0 h1
  have hc := PackedReel.groupPair_creates h0 h1
  rcases hW with two|three
  · have he : outerPackedRaw s n d r z l j=PackedReel.groupPair S N E R Z := by
      simp [outerPackedRaw,two,S,N,E,R,Z]
    rw [he]
    simp only [groupedAxes,groupedMatrices]
    rw [two]
    exact ⟨hp,hc⟩
  · have h2 := H 2 (by omega)
    have hdvd : 16∣extent S 2 := by
      simp only [extent,one_mul]
      exact h0.div.mul_right _
    have he : outerPackedRaw s n d r z l j=
        PackedReel.appendGroup S N E R Z 2 (PackedReel.groupPair S N E R Z) := by
      simp [outerPackedRaw,three,S,N,E,R,Z]
    rw [he]
    simp only [groupedAxes,groupedMatrices]
    rw [three]
    exact ⟨PackedReel.sound_appendGroup hp h2 hdvd,PackedReel.appendGroup_creates hp hc h2 hdvd⟩

theorem outerPackedRaw_body_le {s n d : Axes} {r z : Line} {l D j : ℕ}
    (hj : j<groupCount l) (hd : ∀ a<l,d a≤D) :
    (outerPackedRaw s n d r z l j).body.beats≤outerPackedDepth l D-1 := by
  let E := shiftedAxes d (2*j)
  have W := groupWidth_two_three hj
  have h0 : E 0≤D := hd _ (groupIndex_lt hj (by omega))
  have h1 : E 1≤D := hd _ (groupIndex_lt hj (by omega))
  by_cases even : l%2=0
  · have width : groupWidth l j=2 := by
      unfold groupWidth groupPrefix groupCount at *
      split_ifs <;> omega
    simp only [outerPackedRaw,width,ite_true,PackedReel.body_beats_groupPair,outerPackedDepth,even]
    change 8*(24*E 0+90)+8*(24*E 1+90)≤_
    omega
  · rcases W with two|three
    · simp only [outerPackedRaw,two,ite_true,PackedReel.body_beats_groupPair,outerPackedDepth,even,ite_false]
      change 8*(24*E 0+90)+8*(24*E 1+90)≤_
      omega
    · have h2 : E 2≤D := hd _ (groupIndex_lt hj (by omega))
      simp only [outerPackedRaw,three,show ¬3=2 by decide,ite_false,PackedReel.body_beats_appendGroup,
        PackedReel.body_beats_groupPair,outerPackedDepth,even]
      change 8*(24*E 0+90)+8*(24*E 1+90)+8*(24*E 2+90)≤_
      omega

theorem outerPackedGroup_spec {s n d : Axes} {r z : Line} {l D j : ℕ}
    (hj : j<groupCount l) (hdata : ∀ i<l,BatchAxisData (s i) (n i) (d i) (r i) (z i))
    (hd : ∀ i<l,d i≤D) :
    (outerPackedGroup s n d r z l D j).Sound (groupedAxes s l j) ∧
    Creates (outerPackedGroup s n d r z l D j) (groupedAxes s l j)
      (frame (groupedAxes s l j)
        (groupedMatrices s (fun i=>paddedFourier (n i) ((z i)^2)) l j)) ∧
    (outerPackedGroup s n d r z l D j).beats=outerPackedDepth l D := by
  obtain ⟨sound,creates⟩ := outerPackedRaw_spec hj hdata
  refine ⟨(PackedReel.sound_padBodyTo sound _).unfold,?_,?_⟩
  · intro x
    change front _ ((PackedReel.padBodyTo _ _).unfold.go x)=_
    rw [PackedReel.padBodyTo_go]
    exact creates x
  · unfold outerPackedGroup
    rw [PackedReel.beats_unfold,PackedReel.body_beats_padBodyTo (outerPackedRaw_body_le hj hd)]
    have := outerPackedDepth_pos l D
    omega

end
end OAI.PowerSaving.AxisTensor



end

section

namespace OAI.PowerSaving.RAM.Bench
open ReelKit ReelKit.Reel ReelKit.Stroke AxisTensor Spectral Complex Ty
noncomputable section
universe U
variable {ι : Type U} {m : Bool} {c : Bench m ι}

namespace PackedComputes

theorem outerLift {A B : ι → ℕ} {P : ι → PackedReel}
    (hA : c.PolyWord A) (hB : c.PolyWord B) (hP : c.PackedComputes P) :
    c.PackedComputes fun k=>PackedReel.outerLift (A k) (B k) (P k) := by
  exact (packedAxis (.wc 1) hA hB (replicate hA hB hP)).congr
    (fun _=>by simp only [PackedReel.outerLift,one_mul])

theorem groupPair {S N D : ι → Axes} {r z : ι → Line}
    (hS0 : c.PolyWord fun k=>S k 0) (hS1 : c.PolyWord fun k=>S k 1)
    (hN0 : c.PolyWord fun k=>N k 0) (hN1 : c.PolyWord fun k=>N k 1)
    (hr0 : c.RootData (fun k=>D k 0) fun k=>r k 0)
    (hr1 : c.RootData (fun k=>D k 1) fun k=>r k 1) (hI : c.HasIConst)
    (hz0 : c.ConjComputes fun k=>z k 0) (hz1 : c.ConjComputes fun k=>z k 1)
    (hne0 : ∀ k,z k 0≠0) (hne1 : ∀ k,z k 1≠0)
    (hp0 : ∀ k,0<N k 0) (hp1 : ∀ k,0<N k 1) :
    c.PackedComputes fun k=>PackedReel.groupPair (S k) (N k) (D k) (r k) (z k) :=
  (stridedAxis hS0 hS1 (.wc 1) hN1 hr1 hI hz1 hne1 hp1).stack
    (stridedAxis (.wc 1) hS0 hS1 hN0 hr0 hI hz0 hne0 hp0)

theorem appendGroup {S N D : ι → Axes} {r z : ι → Line} {L : ι → ℕ} {P : ι → PackedReel}
    (hA : c.PolyWord fun k=>extent (S k) (L k))
    (hS : c.PolyWord fun k=>S k (L k)) (hN : c.PolyWord fun k=>N k (L k))
    (hr : c.RootData (fun k=>D k (L k)) fun k=>r k (L k))
    (hI : c.HasIConst) (hz : c.ConjComputes fun k=>z k (L k))
    (hne : ∀ k,z k (L k)≠0) (hp : ∀ k,0<N k (L k)) (hP : c.PackedComputes P) :
    c.PackedComputes fun k=>PackedReel.appendGroup (S k) (N k) (D k) (r k) (z k) (L k) (P k) :=
  (stridedAxis hA hS (.wc 1) hN hr hI hz hne hp).stack (outerLift hA hS hP)

theorem padBodyTo {T : ι → ℕ} {P : ι → PackedReel}
    (hT : c.PolyWord T) (hP : c.PackedComputes P) :
    c.PackedComputes fun i=>PackedReel.padBodyTo (T i) (P i) :=
  ⟨hP.1.stack (ReelComputes.wait (hT.sub hP.1.1)),hP.2⟩

end PackedComputes

theorem outerPackedDepth_word {L D : ι → ℕ} (hL : c.PolyWord L) (hD : c.PolyWord D) :
    c.PolyWord fun i=>outerPackedDepth (L i) (D i) :=
  ((iteN (Decides.eq (hL.residue (.wc 2)) (.wc 0)) (.wc 2) (.wc 3)).mul
    ((WordIn.wc 8).mul (((WordIn.wc 24).mul hD).add (.wc 90)))).add (.wc 1)

theorem outerPackedDepth_of_ticks {L D : ι → ℕ} (hL : c.FreeWord L)
    (ticks : c.FreeWord fun i=>groupDepth (D i)) :
    c.FreeWord fun i=>outerPackedDepth (L i) (D i) := by
  have step := (hL.residue (WordIn.wc 2)).branch
    (((ticks.div (WordIn.wc 3)).mul (WordIn.wc 2)).sub (WordIn.wc 1479))
    (ticks.sub (WordIn.wc 2219))
  apply step.congr
  intro i
  change (if L i%2=0 then (3*(8*(24*D i+182)+4)/3)*2-1479
    else 3*(8*(24*D i+182)+4)-2219)=(if L i%2=0 then 2 else 3)*(8*(24*D i+90))+1
  split <;> omega

end
end OAI.PowerSaving.RAM.Bench

namespace OAI.PowerSaving.RAM.Bench
open AxisTensor ReelKit ReelKit.Reel Spectral Ty
noncomputable section
universe U
variable {ι : Type U} {m : Bool} {b : Bench m ι}
  {L D : ι→ℕ} {S N E : ι→Axes} {r z : ι→Line}
open PackedGroupScan

variable
    (hL : b.PolyWord L) (hD : b.PolyWord D)
    (hS : (b.scan L).PolyWord fun a => S a.i a.j)
    (hN : (b.scan L).PolyWord fun a => N a.i a.j)
    (hR : (b.scan L).RootData (fun a => E a.i a.j) (fun a => r a.i a.j))
    (hZ : (b.scan L).ConjComputes fun a => z a.i a.j)
    (hI : b.HasIConst)
    (hne : ∀ i j,j<L i → z i j≠0)
    (hn : ∀ i j,j<L i → 0<N i j)

include hL hS hN hR hZ hI hne hn in
theorem outerPackedRaw_computes :
    (b.scan fun i => groupCount (L i)).PackedComputes
      fun a => outerPackedRaw (S a.i) (N a.i) (E a.i) (r a.i) (z a.i) (L a.i) a.j := by
  let G i := groupCount (L i)
  let C := b.scan G
  let F := PolyReads.scan b G
  let W (a : During G) := groupWidth (L a.i) a.j
  have hJ := scanIndex (groupCount_word hL)
  have hW : C.PolyWord W := groupWidth_word (draw F hL) hJ
  let P (a : During G) := PackedReel.groupPair (shiftedAxes (S a.i) (2*a.j))
    (shiftedAxes (N a.i) (2*a.j)) (shiftedAxes (E a.i) (2*a.j))
    (fun k => r a.i (2*a.j+k)) (fun k => z a.i (2*a.j+k))
  have F0 := groupRead hL 0 (by decide)
  have F1 := groupRead hL 1 (by decide)
  have hP : C.PackedComputes P :=
    PackedComputes.groupPair (draw F0 hS) (draw F1 hS) (draw F0 hN) (draw F1 hN)
      (hR.on F0) (hR.on F1) (hI.on F) (hZ.transfer F0) (hZ.transfer F1)
      (fun a => hne _ _ (pairIndex a _ (by decide)))
      (fun a => hne _ _ (pairIndex a _ (by decide)))
      (fun a => hn _ _ (pairIndex a _ (by decide)))
      (fun a => hn _ _ (pairIndex a _ (by decide)))
  let B := C.onlyWhere (fun a => ¬W a=2)
  let R := restricted C (fun a => ¬W a=2)
  have F2 := thirdRead hL
  have hA : B.PolyWord fun a => extent (shiftedAxes (S a.1.i) (2*a.1.j)) 2 :=
    ((draw (R.next F0) hS).mul (draw (R.next F1) hS)).congr fun a => by
      simp [extent,shiftedAxes]
  have hT : B.PackedComputes fun a =>
      PackedReel.appendGroup (shiftedAxes (S a.1.i) (2*a.1.j)) (shiftedAxes (N a.1.i) (2*a.1.j))
        (shiftedAxes (E a.1.i) (2*a.1.j)) (fun k => r a.1.i (2*a.1.j+k))
        (fun k => z a.1.i (2*a.1.j+k)) 2 (P a.1) :=
    PackedComputes.appendGroup hA (draw F2 hS) (draw F2 hN) (hR.on F2)
      (hI.on (R.next F)) (hZ.transfer F2) (fun a => hne _ _ (thirdIndex a))
      (fun a => hn _ _ (thirdIndex a)) (hP.on R)
  exact PackedComputes.ite (Decides.eq hW (.wc 2))
    (hP.on (restricted C (fun a => W a=2))) hT

include hL hD hS hN hR hZ hI hne hn in
theorem outerPackedGroup_computes :
    (b.scan fun i => groupCount (L i)).ReelComputes
      fun a => outerPackedGroup (S a.i) (N a.i) (E a.i) (r a.i) (z a.i) (L a.i) (D a.i) a.j := by
  exact (PackedComputes.padBodyTo
    ((outerPackedDepth_word (draw (PolyReads.scan b _) hL) (draw (PolyReads.scan b _) hD)).sub (.wc 1))
    (outerPackedRaw_computes hL hS hN hR hZ hI hne hn)).unfold

include hL hD hS hN hR hZ hI hne hn in
theorem outerPackedGroupBlocks_computes :
    b.Computes (a reelBlocksTy) fun i=>
      axisReelBlocks (groupedAxes (S i) (L i)) (groupCount (L i))
        (outerPackedGroup (S i) (N i) (E i) (r i) (z i) (L i) (D i)) :=
  tab (t:=reelBlocksTy) (groupCount_word hL) _
    ((outerPackedGroup_computes hL hD hS hN hR hZ hI hne hn).tree (groupedAxes_words hL hS))
end
end OAI.PowerSaving.RAM.Bench



end
