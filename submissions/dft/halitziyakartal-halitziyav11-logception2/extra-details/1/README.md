# Logception2 · native DFT and verifier example 1

Halit Ziya KARTAL, with AI assistance. Review material for [#441](https://github.com/bigospeedrun/verifier/issues/441). See [credits and licenses](../../Submission/texts/).

The [native entry](native/Submission.lean) proves `NativeBoard.bound` using Lean's Init and 13 local modules. The [verifier entry](verifier/Submission.lean) derives the complex `Race.bound` for `loglogpow:1+` with one application.

```lean
exact CheckedTransfer.nativeGoal VerifierDFT.bound
```

This is a proposed verifier integration for that score. The original submission and manifest are unchanged.

## What the verifier checks

| File | Role |
| --- | --- |
| [native/Submission.lean](native/Submission.lean) | Candidate proof. Only this entry differs from the [original 14 Lean sources](https://github.com/HalitZiyaKARTAL/bigO-dft-verifier/tree/5f8db38821ff4d483e44bef10ea802c53d5e205b/submissions/dft/halitziyakartal-halitziyav11-logception2). |
| [NativeTarget.lean](verifier/Submission/NativeTarget.lean) | States the DFT, RAM obligations and integer work bound independently of the solver. |
| [NativeGate.lean](verifier/Submission/NativeGate.lean) | Checks `@NativeBoard.bound` against `NativeTarget.Claim` with Init alone. This also works with the original entry. |
| [ComplexBridge.lean](verifier/Submission/ComplexBridge.lean) | Imports the target and Mathlib. Proves the transfer independently of the solver. |
| [verifier/Submission.lean](verifier/Submission.lean) | Applies the transfer and prints the axioms of `Race.bound`. |

The same order program, solver and work function W work for every ε > 0. The bridge preserves exact output for every positive length, validity, peak and polynomial bounds, the order bound and the unit charge for the supplied root. For each positive integer q the native estimate is eventually

```text
W(n)^(2q) ≤ B · (n² · ⌊log₂ n⌋)^q · ⌊log₂⌊log₂ n⌋⌋^(2q+2).
```

`NativeTarget.onePlus_iff` proves this family equivalent to the real asymptotic bound for the same W. The forward direction takes q > 1/ε and the reverse uses ε = 1/q. `CheckedTransfer.dft_target_eq` identifies the two scored statements at the complex instance. The universal native claim specializes to that instance. A proof over ℂ alone need not work for every scalar model.

## Reproduce locally

Start in this directory with Bash and Lean 4.34.1. For the final two builds, set `LEAN_PATH` before starting to the absolute dependency paths from the [verifier environment](https://github.com/bigospeedrun/verifier/tree/144d7126f290bd5a06bc4b21ccec89454a8702f2/profiles) with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The native check through `NativeGate` excludes those paths. The example stages the two entry files under distinct names in a fresh directory.

```bash
set -euo pipefail
deps=${LEAN_PATH-}
stage=$(mktemp -d)
mkdir -p "$stage/Submission"
cp native/Submission/*.lean "$stage/Submission/"
cp native/Submission.lean "$stage/Submission/Native.lean"
cp verifier/Submission/*.lean "$stage/Submission/"
cp verifier/Submission.lean "$stage/"
cd "$stage"
flags=(-j1 --trust=0 -DautoImplicit=false -DwarningAsError=true -Dcompiler.postponeCompile=false --root="$PWD")
export LEAN_PATH="$PWD"
for name in EngineCost CostCalculus WorkModulus JointRate SparseWalsh BareRadial \
            Hinge PencilData SpinPlan GroupPrefix WeightedAdjacencyClosed FivePrograms Q64Install \
            Native NativeTarget NativeGate
do
  lean "${flags[@]}" -o "Submission/$name.olean" "Submission/$name.lean"
done

export LEAN_PATH="$PWD:${deps:?set the absolute Mathlib dependency paths}"
lean "${flags[@]}" -o Submission/ComplexBridge.olean Submission/ComplexBridge.lean
lean "${flags[@]}" -o Submission.olean Submission.lean
```

Both `VerifierDFT.bound` and `Race.bound` report `propext`, `Classical.choice` and `Quot.sound`. A local comparison with the [generated target](https://github.com/bigospeedrun/verifier/blob/144d7126f290bd5a06bc4b21ccec89454a8702f2/scripts/submissions.py#L578-L598) using a narrower Mathlib import matched all 110 declaration records examined. Hosted verification remains separate.

### Optional Logception2 estimate

The revised entry also proves `NativeBoard.series_pair`. The following check, run in the same shell after the build, applies the bridge to obtain the explicit bound for DFT and linear convolution. The DFT gate requires neither this certificate nor a convolution proof.

```bash
lean "${flags[@]}" --stdin <<'LEAN'
import Submission
#check CheckedTransfer.seriesGoal (@NativeBoard.series_pair)
LEAN
```

The estimate is `O(n√log n · log∘²n · (log∘³n)^(∑ₘ₌₄∞ log∘ᵐn))`. Here the iterates use binary logs and the sum includes the first term at most one, followed by zeros. This bound uses the extra stopped estimate in the candidate proof.

## Reusing the transfer

For a native route, the verifier would pin the contract and its transitive definitions. Here the shared model comes from `EngineCost`, `CostCalculus`, `WorkModulus` and `GroupPrefix`. A production runner must supply or check those sources itself and reject module collisions.

Verify the transfer against the exact challenge and its definitions, replay the proof and audit its axioms. Then each candidate for this same contract can be checked through `NativeGate` with independent proof and axiom checks. Revalidate the transfer whenever the target, model, dependencies, transfer or toolchain changes. Running the final complex entry on every candidate still loads Mathlib.
