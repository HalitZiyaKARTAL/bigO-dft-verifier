prelude
import Submission.NativeTarget
import Submission.Native

/- Verifier-owned native check for loglogpow:1+. Requires only the DFT theorem.
   Use the pinned native target and shared model in the trusted environment. -/
theorem VerifierDFT.bound : NativeTarget.Claim := @NativeBoard.bound

#print axioms VerifierDFT.bound
