/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Collect
import Submission.Boost.Compiler
import Submission.Boost.Cover
import Submission.Boost.Deform
import Submission.Boost.Detect
import Submission.Boost.Lift
import Submission.Boost.Prune
import Submission.Boost.Raw
import Submission.Boost.Schedule
import Submission.Boost.Score
import Submission.Boost.Search
import Submission.Boost.Slots
import Submission.Boost.Tensor

open Filter
namespace Boost

theorem solve {l : ℕ} {D : Domain} (C : Cover l D) (K : Kernel l D) (hl : 0 < l)
    (m g : ℕ) (hm : 0 < m) (hp : 4*g < C.p) (hdet : (2*m).factorial*g^(2*m) < C.p) :
    TrialOK C m g := by
  obtain ⟨R⟩ := route_exists C
  have batch : BatchOK C := batch_ok C K R (raw_ok C K hl (tensor_ok K))
  exact @trial_ok l D C m g hm (by omega) hdet (score_ok C m batch) (count_ok C.p)
    (prune_ok C m (detect_ok C m batch))

theorem bound : EndStatement.ThreeSum.SolvedInTime ((191979 : Rat) / 100000) := by
  apply Boost.compile (by norm_num)
  intro κ
  obtain ⟨t,ht⟩ := eventually_atTop.1 (schedule_exists κ)
  obtain ⟨u,hu,v,w⟩ := ((eventually_gt_atTop t).and
    (Cone.cover_exists.and Cone.kernel_exists)).exists
  obtain ⟨C⟩ := v
  obtain ⟨K⟩ := w
  have hl : t < 120*u := by omega
  obtain ⟨b,m,s,hb,hm,hp,hdet,ss,fs,safe,a,ha,har,N,hN⟩ := ht _ hl.le _ C
  have h : TrialOK C m (2^b) := solve C K (by omega) m (2^b) hm hp hdet
  exact ⟨_,lift_ok C κ b m s hb hp h ss fs safe,a,ha,har,N,fun i => hN i.n⟩

end Boost

#print axioms Boost.bound
