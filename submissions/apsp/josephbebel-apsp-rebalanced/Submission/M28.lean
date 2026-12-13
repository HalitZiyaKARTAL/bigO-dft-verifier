import Submission.M27

set_option autoImplicit true
set_option maxHeartbeats 800000

section
open APSP.PriceCertificate APSP.PriceCertificate.CertificateReflection

noncomputable def btab : ETree := (.branch 92233701921803684370536327 (.branch 11529196599324396050543087 btab_0 btab_1) (.branch 92233701921803684371863105 btab_2 (.branch 184467422290351442452821387 btab_3 btab_4)))

theorem btab_ok : btab.ok (fBin binC binV) = true := by
  simp only [btab, ETree.ok, btab_0_ok, btab_1_ok, btab_2_ok, btab_3_ok, btab_4_ok, Bool.and_self]

end
