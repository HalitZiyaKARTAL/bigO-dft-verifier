-- written with help of ai↓
-- Comments and docstrings moved out of the Submission/*.lean code files (Dot R11.3.2), verbatim,
-- grouped by file; each entry gives its original line and the declaration that followed it.
-- Docstrings (/-- ... -/) are wrapped in /- ... -/ so this comment-only file parses on its own.

-- ===== Submission/BareChoosePaid.lean (25 comments) =====
-- [BareChoosePaid.lean:5, before section]
-- Original module Submission.BareLabel
-- [BareChoosePaid.lean:7, before namespace Pro8.Label]
-- import Submission.BareChart
-- [BareChoosePaid.lean:8, before namespace Pro8.Label]
-- import Submission.CodedWalsh
-- [BareChoosePaid.lean:10, before namespace Pro8.Label]
/-! A label occupies a movable window. Each slot is a 64 by 64 matrix
whose entries are concrete line operators below or above this window.
No assumption is made on the contents of the other windows. -/
-- [BareChoosePaid.lean:157, before section]
-- Original module Submission.BareEdge
-- [BareChoosePaid.lean:159, before namespace Pro8.Bare]
-- import Submission.BareChart
-- [BareChoosePaid.lean:161, before namespace Pro8.Bare]
/-! Physical composition law. Only two distinct nonempty directions
meeting at a single spoke introduce the private chirp. -/
-- [BareChoosePaid.lean:263, before section]
-- Original module Submission.BarePacket
-- [BareChoosePaid.lean:265, before namespace Pro8.Bare]
-- import Submission.BareEdge
-- [BareChoosePaid.lean:267, before namespace Pro8.Bare]
/-! Each two-word action is a weighted sum of explicit involutions.
The bilinear adjoint argument uses the whole ambient array and also
certifies every addressed input lies in that array. -/
-- [BareChoosePaid.lean:351, before section]
-- Original module Submission.BareSupport
-- [BareChoosePaid.lean:353, before namespace Pro8.Label]
-- import Submission.BareLabel
-- [BareChoosePaid.lean:354, before namespace Pro8.Label]
-- import Submission.BarePacket
-- [BareChoosePaid.lean:355, before namespace Pro8.Label]
-- import Submission.BareWeights
-- [BareChoosePaid.lean:357, before namespace Pro8.Label]
/-! Uniform support below a bit boundary. This yields the three
commutation rules for label reads, signed tags, and frozen gains from
one proof about the actual packet moves. -/
-- [BareChoosePaid.lean:501, before section]
-- Original module Submission.BareAuxPaid
-- [BareChoosePaid.lean:503, before namespace Pro8.Bare]
-- import Submission.BareActions
-- [BareChoosePaid.lean:504, before namespace Pro8.Bare]
-- import Submission.BareEdge
-- [BareChoosePaid.lean:506, before namespace Pro8.Bare]
/-! Each auxiliary direction uses two actual f-bit Walsh requests per
spectator. The translation lies inside the chart. This placement lets
the two chart legs serve a complete signed sum over private positions. -/
-- [BareChoosePaid.lean:543, before section]
-- Original module Submission.BareChoose
-- [BareChoosePaid.lean:545, before namespace Pro8.Bare]
-- import Submission.BareAuxPaid
-- [BareChoosePaid.lean:547, before namespace Pro8.Bare]
/-! An address selects the private word by a frozen upper field.
An exchange with an arbitrary auxiliary word is undone on return.
Exactly two f-bit row transforms serve the whole selection. -/
-- [BareChoosePaid.lean:654, before section]
-- Original module Submission.BareChoosePaid
-- [BareChoosePaid.lean:656, before namespace Pro8.Bare]
-- import Submission.BareChoose
-- [BareChoosePaid.lean:658, before namespace Pro8.Bare]
/-! One uniform dispatcher for every high or low candidate. The
address-dependent permutation is constructed on the actual tape,
including positions whose coefficient later turns out to be zero. -/

-- ===== Submission/BareRadial.lean (19 comments) =====
-- [BareRadial.lean:7, before section]
-- Original module Submission.Q64Join
-- [BareRadial.lean:9, before namespace Pro8.Slab]
-- import Submission.SlabWalsh
-- [BareRadial.lean:10, before namespace Pro8.Slab]
-- import Submission.RegisterBits
-- [BareRadial.lean:11, before namespace Pro8.Slab]
-- import Submission.PathOps
-- [BareRadial.lean:13, before namespace Pro8.Slab]
/-! Complete the private Walsh image on the remaining bits. The
second line pass is paid at the exact complement height and preserves
the previous low result for each of its spectator assignments. -/
-- [BareRadial.lean:101, before section]
-- Original module Submission.BareDirections
-- [BareRadial.lean:103, before namespace Pro8.Label]
-- import Submission.BareSupport
-- [BareRadial.lean:105, before namespace Pro8.Label]
/-! Each of the 6a slots uses 64 letter words and one star word.
Equal endpoints give the identity. No fresh zero-filled memory is
needed for any of these words. -/
-- [BareRadial.lean:290, before section]
-- Original module Submission.BareExpansion
-- [BareRadial.lean:292, before namespace Pro8.Label]
-- import Submission.BareLabel
-- [BareRadial.lean:293, before namespace Pro8.Label]
-- import Submission.CodedWalshFormula
-- [BareRadial.lean:295, before namespace Pro8.Label]
/-! Exact operator-valued expansion at any output label. The suffix
condition describes the untouched physical slots during evaluation. -/
-- [BareRadial.lean:390, before section]
-- Original module Submission.BareCharacters
-- [BareRadial.lean:392, before namespace Pro8.Label]
-- import Submission.BareExpansion
-- [BareRadial.lean:393, before namespace Pro8.Label]
-- import Submission.BareDirections
-- [BareRadial.lean:395, before namespace Pro8.Label]
/-! The label character agrees with the product of the physical
six-bit characters. A whole masked digit gives a local projector. -/
-- [BareRadial.lean:503, before section]
-- Original module Submission.BareRadial
-- [BareRadial.lean:505, before namespace Pro8.Label]
-- import Submission.BareCharacters
-- [BareRadial.lean:507, before namespace Pro8.Label]
/-! The normalized radial multiplier is supported on the exact
list-decoding radius. Its complementary kernel vanishes at every even
weight. No generic Fourier support or interpolation result is assumed. -/

-- ===== Submission/BinaryLayout.lean (15 comments) =====
-- [BinaryLayout.lean:9, before section]
-- Original module Submission.BinaryKernel
-- [BinaryLayout.lean:11, before section]
-- Coordinatewise matrix products and the one-bit Fourier frame.
-- [BinaryLayout.lean:12, before section]
-- import Mathlib.Algebra.Field.ZMod
-- [BinaryLayout.lean:13, before section]
-- import Mathlib.Data.Nat.Choose.Factorization
-- [BinaryLayout.lean:14, before section]
-- import Submission.RAM
-- [BinaryLayout.lean:15, before section]
-- import Mathlib.Algebra.BigOperators.Group.Finset.Basic
-- [BinaryLayout.lean:16, before section]
-- import Mathlib.Algebra.BigOperators.Fin
-- [BinaryLayout.lean:17, before section]
-- import Mathlib.Data.Matrix.Mul
-- [BinaryLayout.lean:22, before namespace OAI]
/-! Coordinatewise matrix products and the one-bit Fourier frame. Every `walshConj` fact comes from
`walshConj_eq_of_intertwine`: a matrix intertwining `walshMat` with a diagonal is the `walshConj` of it. -/
-- [BinaryLayout.lean:41, before theorem prod_ite_eqs]
/- /-- A product of guarded factors is `∏ g` when every guard holds, i.e. when `a = b`, and `0` otherwise. -/ -/
-- [BinaryLayout.lean:166, before section]
-- Original module Submission.BinaryLayout
-- [BinaryLayout.lean:168, before namespace OAI.PowerSaving.Binary]
-- Binary addresses shared by numerical kernels and paid programs.
-- [BinaryLayout.lean:169, before namespace OAI.PowerSaving.Binary]
-- Moved from EngineMoves part 1. See texts/credits.lean.
-- [BinaryLayout.lean:170, before namespace OAI.PowerSaving.Binary]
-- import Submission.Layout
-- [BinaryLayout.lean:171, before namespace OAI.PowerSaving.Binary]
-- import Submission.BinaryKernel

-- ===== Submission/ConvolutionGoal.lean (1 comments) =====
-- [ConvolutionGoal.lean:3, before namespace OAI.PowerSaving]
/-! Shared, unchanged convolution target. Both executable frameworks use the
same definitions without importing one another's algorithm. Goal and RAM remain
byte-identical to their accepted originals. -/

-- ===== Submission/CostCalculus.lean (69 comments) =====
-- [CostCalculus.lean:18, before section]
-- Original module Submission.Layout
-- [CostCalculus.lean:20, before namespace OAI.PowerSaving.Tape]
-- Numbering finite objects and bit positions. See texts/credits.lean.
-- [CostCalculus.lean:21, before namespace OAI.PowerSaving.Tape]
-- import Submission.RAM
-- [CostCalculus.lean:22, before namespace OAI.PowerSaving.Tape]
-- import Mathlib.Algebra.BigOperators.Group.Finset.Basic
-- [CostCalculus.lean:23, before namespace OAI.PowerSaving.Tape]
-- import Mathlib.Algebra.BigOperators.Fin
-- [CostCalculus.lean:24, before namespace OAI.PowerSaving.Tape]
-- import Mathlib.Data.Nat.SuccPred
-- [CostCalculus.lean:30, before theorem look_of_lt]
-- unreached by the challenge statement, used here; same full names.
-- [CostCalculus.lean:34, before end OAI.PowerSaving.Tape]
-- end moved from RAM.lean
-- [CostCalculus.lean:38, before namespace OAI.PowerSaving.DigitArith]
--might be  containing modified Apache-2.0 codes pieces from one or several sources; notices and credits: Credits.lean
-- [CostCalculus.lean:60, before namespace OAI.PowerSaving]
--might be  containing modified Apache-2.0 codes pieces from one or several sources; notices and credits: Credits.lean
-- [CostCalculus.lean:116, before section]
-- Original module Submission.CostCalculus
-- [CostCalculus.lean:118, before section]
-- The program-building calculus, in two parts (judgments and benches; layouts and layout programs),
-- [CostCalculus.lean:119, before section]
-- each with its own notices and credits; see texts/credits.lean.
-- [CostCalculus.lean:120, before section]
-- import Submission.Layout
-- [CostCalculus.lean:121, before section]
-- import Mathlib.Algebra.CharP.Defs
-- [CostCalculus.lean:122, before section]
-- import Mathlib.Data.Nat.Log
-- [CostCalculus.lean:125, before section]
-- ===== begin part 1: tapes, cost judgments (`Able`, `Can`, `PolyCan`) =====
-- [CostCalculus.lean:127, before namespace OAI]
--might be  containing modified Apache-2.0 codes pieces from one or several sources; notices and credits: Credits.lean
-- [CostCalculus.lean:164, before namespace OAI]
--might be  containing modified Apache-2.0 codes pieces from one or several sources; notices and credits: Credits.lean
-- [CostCalculus.lean:425, before def Can.Within]
/- /-- `Can` at some degree `d` of a cost family `F d` (polynomial costs, budget costs); the lemmas that
need `F` to grow with `d` take that as a hypothesis `hF`. -/ -/
-- [CostCalculus.lean:521, before def Code.inert]
/- /-- A placeholder program of any shape: zero literals and zero scalars, assembled along the
output type; it never calls the port, so it also serves as the base of `descend`. -/ -/
-- [CostCalculus.lean:531, before section]
-- ===== end part 1 =====
-- [CostCalculus.lean:533, before section]
-- ===== begin part 2: layout programs and benches =====
-- [CostCalculus.lean:536, before namespace OAI.PowerSaving]
--might be  containing modified Apache-2.0 codes pieces from one or several sources; notices and credits: Credits.lean
-- [CostCalculus.lean:581, before lemma wTwo]
-- Bound the completed address rather than each of its operands.
-- [CostCalculus.lean:625, before namespace OAI.PowerSaving]
--might be  containing modified Apache-2.0 codes pieces from one or several sources; notices and credits: Credits.lean
-- [CostCalculus.lean:800, before namespace OAI.PowerSaving.RAM.Bench]
-- ===== end part 2 =====
-- [CostCalculus.lean:806, before theorem geometricLoop]
/- /-- Geometrically expanding tables have work linear in their final size.
The caller supplies an actual table-building body, including all indexing. -/ -/
-- [CostCalculus.lean:853, before section]
-- Original module Submission.PaidTableKernel
-- [CostCalculus.lean:855, before section]
-- import Submission.CostCalculus
-- [CostCalculus.lean:856, before section]
-- import Mathlib.Tactic.Linarith
-- [CostCalculus.lean:857, before section]
-- import Mathlib.Tactic.Ring
-- [CostCalculus.lean:858, before section]
-- import Mathlib.Data.Nat.Sqrt
-- [CostCalculus.lean:860, before section]
-- Source module DyadicTableKernel
-- [CostCalculus.lean:862, before namespace OAI.PowerSaving.RAM.Bench]
/-! Shared table preparation by binary doubling. The scalar and integer
tables require only the closed RAM calculus. Original declarations from
Submission.EngineCommon. Notices and credits: notes/legacy-submission-header.txt. -/
-- [CostCalculus.lean:921, before section]
-- Source module PaidIntegerSqrt
-- [CostCalculus.lean:928, before theorem sqrt_counter_step]
/- /-- One ordinary checked increment has the exact capped-counter
semantics. The square root occurs only in the loop invariant. -/ -/
-- [CostCalculus.lean:948, before theorem integer_sqrt_moves]
/- /-- A uniform RAM square-root program using x ordinary rounds and one
retained counter. Each round uses addition, multiplication and comparison;
there is no square-root instruction or supplied square-root metadata. -/ -/
-- [CostCalculus.lean:984, before section]
-- Original module Submission.SparseExpansion
-- [CostCalculus.lean:986, before namespace Pro9.B10.Sparse]
-- import Mathlib.Algebra.BigOperators.Ring.Finset
-- [CostCalculus.lean:987, before namespace Pro9.B10.Sparse]
-- import Mathlib.Algebra.Order.BigOperators.Group.Finset
-- [CostCalculus.lean:988, before namespace Pro9.B10.Sparse]
-- import Mathlib.Data.Fintype.Pi
-- [CostCalculus.lean:989, before namespace Pro9.B10.Sparse]
-- import Mathlib.Data.Fintype.Powerset
-- [CostCalculus.lean:990, before namespace Pro9.B10.Sparse]
-- import Mathlib.Data.Fintype.Prod
-- [CostCalculus.lean:991, before namespace Pro9.B10.Sparse]
-- import Mathlib.Data.Nat.Choose.Factorization
-- [CostCalculus.lean:992, before namespace Pro9.B10.Sparse]
-- import Mathlib.Tactic.Linarith
-- [CostCalculus.lean:993, before namespace Pro9.B10.Sparse]
-- import Mathlib.Tactic.Ring
-- [CostCalculus.lean:995, before namespace Pro9.B10.Sparse]
/-! Deterministic short-panel check existence. No randomness or oracle in
the executor. The entire finite search fits in 8 W log₂ W bits. -/
-- [CostCalculus.lean:1144, before section]
-- Original module Submission.SparsePeel
-- [CostCalculus.lean:1146, before namespace Pro9.B10.Sparse]
-- import Submission.SparseExpansion
-- [CostCalculus.lean:1148, before namespace Pro9.B10.Sparse]
/-! A valid table gives a fixed number of parallel elimination rounds.
Repeated edges are allowed. Degrees and singletons count actual wires. -/
-- [CostCalculus.lean:1243, before def pivot]
/- /-- One fixed pivot for each recovered row; only eight candidate wires. -/ -/
-- [CostCalculus.lean:1272, before section]
-- Original module Submission.SparsePacking
-- [CostCalculus.lean:1274, before namespace Pro9.B10.Sparse]
-- import Submission.SparsePeel
-- [CostCalculus.lean:1275, before namespace Pro9.B10.Sparse]
-- import Submission.CostCalculus
-- [CostCalculus.lean:1277, before namespace Pro9.B10.Sparse]
/-! Packed search space. A table occupies exactly 8 d W bits. Subsets used
to verify expansion occupy W bits. Both scans visit every required witness. -/
-- [CostCalculus.lean:1359, before section]
-- Original module Submission.SparseSearch
-- [CostCalculus.lean:1361, before namespace Pro9.B10.Sparse]
-- import Submission.SparsePacking
-- [CostCalculus.lean:1363, before namespace Pro9.B10.Sparse]
/-! Polynomial-time searches with word sizes charged against the same
explicit benchmark. Each proof elaborates to one RAM program for all sizes. -/
-- [CostCalculus.lean:1438, before section]
-- Original module Submission.SparseSetup
-- [CostCalculus.lean:1440, before namespace Pro9.B10.Sparse]
-- import Submission.SparseSearch
-- [CostCalculus.lean:1442, before namespace Pro9.B10.Sparse]
/-! Search every table and verify it against every subset in the prescribed
range. The checker counts distinct contact labels through nested finite
loops. No table, expansion certificate, or advice is supplied to the RAM. -/
-- [CostCalculus.lean:1567, before section]
-- Original module Submission.SparseBoot
-- [CostCalculus.lean:1569, before namespace Pro9.B10.Sparse]
-- import Submission.SparseSetup
-- [CostCalculus.lean:1571, before namespace Pro9.B10.Sparse]
/-! A one-word boot program. It computes its own check table at every
height. The bound on setup work and peak depends only on d, and is
absorbed whenever the physical log-volume has the indicated headroom. -/
-- [CostCalculus.lean:1629, before section]
-- Original module Submission.SparseNewton
-- [CostCalculus.lean:1631, before namespace Pro9.B10.Sparse]
-- import Submission.SparseBoot
-- [CostCalculus.lean:1632, before namespace Pro9.B10.Sparse]
-- import Mathlib.Data.Nat.Choose.Sum
-- [CostCalculus.lean:1634, before namespace Pro9.B10.Sparse]
/-! A simultaneous Newton sweep needs no interpolation table. The live
term is multiplied by (s+2j+1−length)/(j+1) and added to the previous
accumulator. At a root the accumulated answer is the required sign. -/

-- ===== Submission/DFTPrograms.lean (22 comments) =====
-- [DFTPrograms.lean:22, before def theta]
/- /-- Exact exponent from the TeX (natural logarithms). -/ -/
-- [DFTPrograms.lean:35, before namespace OAI.PowerSaving]
-- ===== end moved from Goal.lean =====
-- [DFTPrograms.lean:41, before lemma tab_mul]
-- The proofs below are this tree's own: the Walsh-Hadamard transform is one engine block
-- [DFTPrograms.lean:42, before lemma tab_mul]
-- ripple between two weight diagonals (`walsh_eq`), so it runs on any bench through `engine_tab`.
-- [DFTPrograms.lean:47, before lemma tab_mul]
/- /-- Two tables of one length multiplied entrywise, at the cost of their length. -/ -/
-- [DFTPrograms.lean:98, before theorem dualChart_moves]
/- /-- The common climb behind every dual-word chart: the first component multiplies
the extent by the current axis, the second is a caller-supplied step word. -/ -/
-- [DFTPrograms.lean:131, before lemma scatterMapped]
/- /-- Transfer selected entries into independently selected destinations in one write pass. -/ -/
-- [DFTPrograms.lean:151, before theorem mappedKron]
/- /-- Apply a tensor transform to prepared input, then read at J and write at C in one pass. -/ -/
-- [DFTPrograms.lean:183, before theorem freq_moves_with]
/- /-- **The DFT over coprime axes from any per-axis reels** (PR #228's `freq_moves`, here for any
table engine): relabel the input by the CRT index, run the axis reels (each creates its axis
transform), and relabel back. The cost is the length plus the schedule cost. -/ -/
-- [DFTPrograms.lean:216, before theorem freq_moves]
/- /-- `freq_moves_with` for a ripple engine, with PR #228's cost `(d+1)·(n·envelope(l))`. -/ -/
-- [DFTPrograms.lean:287, before theorem powByBits_moves]
/- /-- Repeated squaring with a literal bounded number of ordinary rounds.
The large exponent is retained as a word and halved at every iteration. -/ -/
-- [DFTPrograms.lean:321, before lemma powByBits]
/- /-- `x^k` by repeated squaring over the binary digits of `k`: after `j` rounds the state holds
`k / 2^j`, `x^(2^j)` and `x^(k % 2^j)`; `n` rounds are enough when `k < 2^n`. -/ -/
-- [DFTPrograms.lean:359, before theorem preparedRootFromOrder]
/- /-- Once the two order words and the input scalar are retained, extraction
takes at most 3S+4 binary rounds, uniformly over all chosen divisors. -/ -/
-- [DFTPrograms.lean:935, before theorem paddedBatch_volume_eventually]
/- /-- The padded batch volume is eventually at most `37 n`: the padding factor `exp (15·l/B)` tends
to `1`, since `l·log log n ≤ 20 log n` (`batch_axis_count`) while `B = axisBudget n ≥ log n`. -/ -/
-- [DFTPrograms.lean:951, before lemma dyadic_order_lim]
-- `l + 2 = (largeModulusAxes n).l + 1`
-- [DFTPrograms.lean:957, before lemma dyadic_order_lim]
-- `t = 15 l / B ≤ 300 / log log n ≤ 1/37`
-- [DFTPrograms.lean:965, before lemma dyadic_order_lim]
-- `exp t ≤ 1/(1-t) ≤ 37/36`
-- [DFTPrograms.lean:1230, before lemma exists_exp]
/- /-- An engine exponent strictly between `κ` and `min (1 - s) 1`, and below `theta` when `κ` is. -/ -/
-- [DFTPrograms.lean:1514, before def batchFrequencyFee]
/- /-- Input and padding transport plus the sum of actual grouped reel charges for one sign, at a rate. -/ -/
-- [DFTPrograms.lean:1522, before theorem batchFrequencyFee_le_outer]
/- /-- Direct coarse invoice for the new execution, including its one shared final
ordinary-coordinate boundary and both padding transports. -/ -/
-- [DFTPrograms.lean:1715, before def batchScheduleCharge]
/- /-- A single budget covers both signed passes. On the fast branch each signed
schedule is bounded by the uniform charge, so the cap loses no valid executions. -/ -/
-- [DFTPrograms.lean:1723, before theorem batchFrequencyOfTables]
/- /-- The ordinary and supplied-root front ends share this compiler tail.
All engine resources must already be retained in this readable context. -/ -/

-- ===== Submission/FivePrograms.lean (25 comments) =====
-- [FivePrograms.lean:6, before section]
-- Original module Submission.BatchTime
-- [FivePrograms.lean:8, before namespace OAI.PowerSaving.Timing]
-- import Submission.DFTPrograms
-- [FivePrograms.lean:27, before section]
-- Original module Submission.LineWalshTransfer
-- [FivePrograms.lean:29, before namespace Pro9.B10.LineWalsh]
-- import Submission.DFTPrograms
-- [FivePrograms.lean:30, before namespace Pro9.B10.LineWalsh]
-- import Submission.WalshLineSemantics
-- [FivePrograms.lean:32, before namespace Pro9.B10.LineWalsh]
/-! One closed Walsh program per paint and mode suffices for both public
transforms. All heights and all input lines share each program. The RAM
input consists only of the height, I and the painted data. Both phase
tables are generated by doubling in the literal dyadic volume. -/
-- [FivePrograms.lean:97, before def charge]
/- /-- The fast branch pays the larger of both actual signed invoices.
The original finite fallback is paid in FourierMethod.budget. -/ -/
-- [FivePrograms.lean:147, before theorem preparation]
/- /-- Only the address side needs a polynomial bound. No change to execution prices. -/ -/
-- [FivePrograms.lean:179, before section]
-- Original module Submission.ScorerTransfer
-- [FivePrograms.lean:181, before namespace Pro9.Rate]
-- import Submission.DFTPrograms
-- [FivePrograms.lean:183, before namespace Pro9.Rate]
/-! The verifier's logarithmic rate format follows from a public
exponent-five bound without changing the underlying program or work.
This file alone supplies no faster program. -/
-- [FivePrograms.lean:193, before def sharp]
/- /-- A single dyadic multiplier works for all displayed epsilon bounds. -/ -/
-- [FivePrograms.lean:251, before section]
-- Original module Submission.FiveEnvelope
-- [FivePrograms.lean:253, before namespace Pro9.B10.LineWalsh]
-- import Submission.ScorerTransfer
-- [FivePrograms.lean:254, before namespace Pro9.B10.LineWalsh]
-- import Submission.LineWalshTransfer
-- [FivePrograms.lean:255, before namespace Pro9.B10.LineWalsh]
-- import Submission.BatchTime
-- [FivePrograms.lean:257, before namespace Pro9.B10.LineWalsh]
/-! The dyadic Walsh price uses an 4th power after squaring and a
subpower secondary correction. The grouped layer costs one half.
No real exponent or rounding is added to the solver. -/
-- [FivePrograms.lean:266, before abbrev price]
/- /-- Use the exact same integer tariff inside recursion, in the engine,
and in both public bills. No finite-tail conversion or real ceiling. -/ -/
-- [FivePrograms.lean:458, before section]
-- Original module Submission.FivePrograms
-- [FivePrograms.lean:460, before namespace Pro9.B10.LineWalsh]
-- import Submission.JointRate
-- [FivePrograms.lean:461, before namespace Pro9.B10.LineWalsh]
-- import Submission.FiveEnvelope
-- [FivePrograms.lean:463, before namespace Pro9.B10.LineWalsh]
/-! Uniform program transfer from a paid all-height Walsh computation.
No exceptional set is required for the grouped price. The exact
unrooted Walsh input and the full charge remain visible in the premise. -/
-- [FivePrograms.lean:487, before def Bounds]
/- /-- The fixed program bills imply both the verifier rate format at every
positive constant and the original strict sub-half savings. -/ -/
-- [FivePrograms.lean:501, before theorem programs]
/- /-- The premise is a single charged, unrooted transform at all heights.
No order choice, padding, frequency execution or public estimate remains
as an additional hypothesis. The bills retain their exact two witnesses. -/ -/
-- [FivePrograms.lean:520, before theorem without_i]
/- /-- The input used by signed/clockless solvers can omit the scalar I. -/ -/

-- ===== Submission/Goal.lean (3 comments) =====
-- [Goal.lean:23, before namespace PowerSaving]
/-! Main proof targets. -/
-- [Goal.lean:28, before abbrev root]
/- /-- Positive-sign, canonical roots. Need only at positive order. -/ -/
-- [Goal.lean:39, before def DFTProgram]
/- /-- Include an integer and address bound polynomial in n. Constants inside this bound are
  immaterial (a constant number of logarithmic sized words is allowed). W n is the work
  allowance, including the order program, one root primitive and the transform program.
  The order program takes only the length, so its result specifies the root explicitly. -/ -/

-- ===== Submission/GroupPrefix.lean (25 comments) =====
-- [GroupPrefix.lean:4, before section]
-- Original module Submission.ReelCompile
-- [GroupPrefix.lean:6, before section]
-- Reels as computable tables, axis strokes (part 1); the ripple engine statement `RippleEngine` and its
-- [GroupPrefix.lean:7, before section]
-- use on block covers and axis reels (part 2). Each part has its own notices and credits; see texts/credits.lean.
-- [GroupPrefix.lean:8, before section]
-- import Submission.CostCalculus
-- [GroupPrefix.lean:9, before section]
-- import Submission.TensorTableInterface
-- [GroupPrefix.lean:10, before section]
-- import Submission.ReelKit
-- [GroupPrefix.lean:11, before section]
-- import Submission.EngineCommon
-- [GroupPrefix.lean:14, before section]
-- ===== begin part 1: reels as computable tables; axis strokes =====
-- [GroupPrefix.lean:302, before def StrokeComputes]
/- /-- Uniform metadata computation for one stroke, at arbitrary polynomial addresses. -/ -/
-- [GroupPrefix.lean:353, before def PackedComputes]
/- /-- Both the executable body and pending monomial boundary have uniform metadata. -/ -/
-- [GroupPrefix.lean:385, before lemma of_unfold]
/- /-- Recover both packed components from their serialized table.  Only live table
indices are queried; the final pure stroke is stored at the body's beat count. -/ -/
-- [GroupPrefix.lean:771, before section]
-- ===== end part 1 =====
-- [GroupPrefix.lean:773, before section]
-- ===== part 2: the ripple engine and its use (to the end of the file) =====
-- [GroupPrefix.lean:779, before namespace RAM]
/-
Front end over an engine. The engine `hE : RippleEngine z` is the only fast step; this file
lays the data out for it. The plan (one block-ripple pass per beat: pack the entries block by block, call the
engine once per block head, read each entry back from its head's answer) is the one of OpenAI's
SectorAlgorithm/SynchronizedAlgorithm (github.com/openai/math, commit fd4aeeb, Apache-2.0); the code here is
this tree's own: one general cover theorem `cover_ripple_from_reads_with` (in place of OpenAI's sequence of cover notions), the engine
call on plain tables (`engine_tab`), and the whole beat loop inside `AxisReels.kron_moves_weighted_with`.
-/
-- [GroupPrefix.lean:793, before def blockFee]
/- /-- Answer kept at a block head, charged at a per-height rate. -/ -/
-- [GroupPrefix.lean:832, before lemma blockFields_of_tape]
/- /-- The four fields of a block read from a tape at a position. -/ -/
-- [GroupPrefix.lean:840, before theorem cover_ripple_from_reads_with]
/- /-- Block ripple over any power-of-two block cover, given its chip table: entry `j` gets the ripple
of its block, read at its seat. Cost `n · envelope(l)`. -/ -/
-- [GroupPrefix.lean:952, before structure AxisReels]
/- /-- Reels for every axis, all with `ticks` beats, their trees on a tape. -/ -/
-- [GroupPrefix.lean:965, before lemma AxisReels.beat_cover]
/- /-- Each beat's strokes, over all axes, cover the line by power-of-two blocks. -/ -/
-- [GroupPrefix.lean:971, before theorem AxisReels.prefix_moves_with]
/- /-- Stop a synchronized run early while continuing to read its original, untrimmed reel trees. -/ -/
-- [GroupPrefix.lean:1003, before theorem AxisReels.kron_moves_weighted_with]
/- /-- All axes' reels run in lockstep for their `d` beats, one `AxisStroke.step_moves_weighted_with` per beat; when each axis' reel
creates the matrix `X i j`, the result is the Kronecker product applied to the input. -/ -/
-- [GroupPrefix.lean:1023, before section]
/-! ## Compiling paired and grouped Fourier reels -/
-- [GroupPrefix.lean:1254, before end]
/-! ## Charged work per output cell -/
-- [GroupPrefix.lean:1258, before section]
-- Original module Submission.GroupPrefix
-- [GroupPrefix.lean:1260, before namespace OAI.PowerSaving.AxisTensor]
-- import Submission.ReelCompile

-- ===== Submission/JointRate.lean (155 comments) =====
-- [JointRate.lean:15, before section]
-- Original module Submission.MixedLiftPaid
-- [JointRate.lean:17, before namespace Pro8.MixedLifts]
-- import Submission.MixedLifts
-- [JointRate.lean:18, before namespace Pro8.MixedLifts]
-- import Submission.JointSelectorAble
-- [JointRate.lean:20, before namespace Pro8.MixedLifts]
/-! Removal of zero, one or two fresh lifts with a uniform RAM
implementation. Background payload operators may share a selected index.
The ordinary invoice and all port occurrences are accounted separately. -/
-- [JointRate.lean:29, before def Executes]
/- /-- The product index puts the code quantifier before all input vectors. -/ -/
-- [JointRate.lean:71, before section]
-- Original module Submission.SparseDecode
-- [JointRate.lean:73, before namespace Pro9.B10.Sparse]
-- import Submission.SparsePeel
-- [JointRate.lean:74, before namespace Pro9.B10.Sparse]
-- import Mathlib.Data.Matrix.Mul
-- [JointRate.lean:76, before namespace Pro9.B10.Sparse]
/-! Parallel decoder and the exact reverse sweep. Both are finite-depth
programs of sparse gathers and additions, including repeated wires.
The identity holds over any commutative ring. -/
-- [JointRate.lean:219, before section]
-- Original module Submission.SparseShelf
-- [JointRate.lean:221, before namespace Pro9.B10.Sparse]
-- import Submission.SparseBoot
-- [JointRate.lean:223, before namespace Pro9.B10.Sparse]
/-! Store finite lookup tables and paid increasing enumerations. A fiber
keeps only its actual edges, so a later sweep pays the sum of the degrees
and does not need any maximum-degree assumption. -/
-- [JointRate.lean:328, before section]
-- Original module Submission.SparseRoutes
-- [JointRate.lean:330, before namespace Pro9.B10.Sparse]
-- import Submission.SparseShelf
-- [JointRate.lean:332, before namespace Pro9.B10.Sparse]
/-! Each occupied bucket is scanned once. An edge address is j + 8 i,
so both source coordinates can be read with fixed word operations. -/
-- [JointRate.lean:431, before section]
-- Original module Submission.SparsePlans
-- [JointRate.lean:433, before namespace Pro9.B10.Sparse]
-- import Submission.SparseRoutes
-- [JointRate.lean:434, before namespace Pro9.B10.Sparse]
-- import Submission.SparseDecode
-- [JointRate.lean:436, before namespace Pro9.B10.Sparse]
/-! Build elimination schedules by actually running the parallel peeling
recurrence on finite words for every support. These are setup computations
with no queries to the transform dispatcher. -/
-- [JointRate.lean:549, before section]
-- Original module Submission.SparsePrepare
-- [JointRate.lean:551, before namespace Pro9.B10.Sparse]
-- import Submission.SparsePlans
-- [JointRate.lean:553, before namespace Pro9.B10.Sparse]
/-! The whole graph and all support-dependent schedules are charged
once. The precomputation input consists of the single exponent d. -/
-- [JointRate.lean:595, before section]
-- Original module Submission.SparseSweeps
-- [JointRate.lean:597, before namespace Pro9.B10.Sparse]
-- import Submission.SparsePrepare
-- [JointRate.lean:599, before namespace Pro9.B10.Sparse]
/-! Exact ordinary-time combinators on finite arrays. Work is counted
separately for each inner lane, including zero-length fibers. -/
-- [JointRate.lean:684, before section]
-- Original module Submission.SparseLoaded
-- [JointRate.lean:686, before namespace Pro9.B10.Sparse]
-- import Submission.SparseSweeps
-- [JointRate.lean:688, before namespace Pro9.B10.Sparse]
/-! Access to the computed wiring and pivot bits costs a bounded number of
literal RAM projections and tape reads. This interface permits repeated
uses on arbitrary payloads without repeating the preparation. -/
-- [JointRate.lean:775, before section]
-- Original module Submission.SparseGather
-- [JointRate.lean:777, before namespace Pro9.B10.Sparse]
-- import Submission.SparseLoaded
-- [JointRate.lean:779, before namespace Pro9.B10.Sparse]
/-! A sparse forward or adjoint application takes linear ordinary work,
independently of the values and of the maximum bucket degree. -/
-- [JointRate.lean:852, before section]
-- Original module Submission.SparseIterate
-- [JointRate.lean:854, before namespace Pro9.B10.Sparse]
-- import Submission.SparseGather
-- [JointRate.lean:856, before namespace Pro9.B10.Sparse]
/-! Execute the two recurrence directions. One linear sweep per round,
with the diagonal payload read at the caller's paint. -/
-- [JointRate.lean:956, before section]
-- Original module Submission.SparseMiddle
-- [JointRate.lean:958, before namespace Pro9.B10.Sparse]
-- import Submission.SparseIterate
-- [JointRate.lean:960, before namespace Pro9.B10.Sparse]
/-! Assemble the paid decoder, scalar diagonal and adjoint. The two outer
sparse maps are separated because the caller places the small transforms
between them and the central action. -/
-- [JointRate.lean:982, before theorem repair]
/- /-- P is the short predictor. L and R vanish off the bad rows, while the
paid middle diagonal H accounts for their two factors on the bad rows. -/ -/
-- [JointRate.lean:1064, before section]
-- Original module Submission.SparseTile
-- [JointRate.lean:1066, before namespace Pro9.B10.Sparse]
-- import Submission.SparseMiddle
-- [JointRate.lean:1067, before namespace Pro9.B10.Sparse]
-- import Submission.MixedLiftPaid
-- [JointRate.lean:1069, before namespace Pro9.B10.Sparse]
/-! Row-major physical order, column-major sparse sweeps. All matrix
conversions and spectator traversals are billed in ordinary work. -/
-- [JointRate.lean:1181, before section]
-- Original module Submission.SparseRows
-- [JointRate.lean:1183, before namespace Pro9.B10.Sparse]
-- import Submission.SparseTile
-- [JointRate.lean:1185, before namespace Pro9.B10.Sparse]
/-! Batch exactly B R child calls over B compressed rows and R spectator
values. The child programs may use an arbitrary common external handler. -/
-- [JointRate.lean:1308, before section]
-- Original module Submission.SparseBridge
-- [JointRate.lean:1310, before namespace Pro9.B10.Sparse]
-- import Submission.SparseRows
-- [JointRate.lean:1312, before namespace Pro9.B10.Sparse]
/-! A shared immutable header is available before and after each child
batch. Only ordinary work may absorb constants. External ledger entries
are summed literally. -/
-- [JointRate.lean:1369, before section]
-- Original module Submission.SparseBoard
-- [JointRate.lean:1371, before namespace Pro9.B10.Sparse]
-- import Submission.SparseBridge
-- [JointRate.lean:1373, before namespace Pro9.B10.Sparse]
/-! A profile contains one support key and a scalar diagonal. Every
spectator uses the same profile at a fixed private frequency. -/
-- [JointRate.lean:1463, before section]
-- Original module Submission.SparseOperator
-- [JointRate.lean:1465, before namespace Pro9.B10.Sparse]
-- import Submission.SparseBoard
-- [JointRate.lean:1467, before namespace Pro9.B10.Sparse]
/-! The realizer acts linearly on complete lines. No payload coordinates
are assumed to vanish. Inputs beyond the declared finite volume are ignored. -/
-- [JointRate.lean:1559, before section]
-- Original module Submission.SparseProgram
-- [JointRate.lean:1561, before namespace Pro9.B10.Sparse]
-- import Submission.SparseOperator
-- [JointRate.lean:1563, before namespace Pro9.B10.Sparse]
/-! One genuine mixed-bank program, with a literal two-batch child ledger.
The parent gives the original full row-major line. The return fills that
same complete layout, including all spectator positions. -/
-- [JointRate.lean:1653, before section]
-- Original module Submission.SparseLedger
-- [JointRate.lean:1655, before namespace Pro9.B10.Sparse]
-- import Submission.SparseProgram
-- [JointRate.lean:1657, before namespace Pro9.B10.Sparse]
/-! The ordinary traversals are linear per peeling layer. Two equal-price
row batches occupy exactly one quarter of the uncompressed row count.
No call coefficient is absorbed into an unspecified constant. -/
-- [JointRate.lean:1703, before section]
-- Original module Submission.Pro8.Path
-- [JointRate.lean:1705, before namespace Pro8.Path]
-- import Mathlib.Algebra.BigOperators.Ring.Finset
-- [JointRate.lean:1707, before namespace Pro8.Path]
/-!
# A final commutator isolates an ordered path

Use zero-based stages. The last stage has index n and is outside the sum.
The input commutes with every stage except possibly the first.
Stages separated by at least one intervening stage commute.
The argument applies directly to a sum of operators within each stage.
-/
-- [JointRate.lean:1733, before theorem isolate]
/- /-- After k steps every more distant stage still commutes with the iterate.
When the next commutator is tested against such a stage, only term k can survive. -/ -/
-- [JointRate.lean:1749, before theorem final_commutator]
/- /-- The last commutator selects the unique ordered path, including n = 0. -/ -/
-- [JointRate.lean:1778, before theorem propagate]
/- /-- A local transport law gives the full endpoint. For a signed tree or
edge selector use q = 2 and include any accumulated parity in V. -/ -/
-- [JointRate.lean:1796, before namespace Pro8.Path]
/-! In a layered forest the signed edge products transport the entire
root sum, with no restriction on the multiplicity of siblings. -/
-- [JointRate.lean:1804, before def edges]
/- /-- The edge operator from layer i to layer i+1. -/ -/
-- [JointRate.lean:1808, before theorem tree]
/- /-- A tree of Clifford generators. Multiple roots, unbalanced branching and
empty layers are allowed. The last layer has depth n+1. -/ -/
-- [JointRate.lean:1848, before section]
-- Original module Submission.PathHorner
-- [JointRate.lean:1850, before namespace Pro8.Path]
-- import Submission.Pro8.Path
-- [JointRate.lean:1851, before namespace Pro8.Path]
-- import Mathlib.Algebra.Module.LinearMap.End
-- [JointRate.lean:1852, before namespace Pro8.Path]
-- import Mathlib.Algebra.Module.Pi
-- [JointRate.lean:1853, before namespace Pro8.Path]
-- import Mathlib.Basic.Complex.Basic
-- [JointRate.lean:1854, before namespace Pro8.Path]
-- import Mathlib.Data.Nat.Choose.Basic
-- [JointRate.lean:1855, before namespace Pro8.Path]
-- import Mathlib.Tactic.Ring
-- [JointRate.lean:1856, before namespace Pro8.Path]
-- import Mathlib.Tactic.NormNum
-- [JointRate.lean:1858, before namespace Pro8.Path]
/-! Two coupled vectors suffice to evaluate an iterated commutator.
The degree is independent of the ring and of the data. The scalar update
uses a nonzero denominator even when an earlier coefficient vanishes. -/
-- [JointRate.lean:1966, before section]
-- Original module Submission.PathHornerPaid
-- [JointRate.lean:1968, before namespace Pro8.PathPaid]
-- import Submission.PathHorner
-- [JointRate.lean:1969, before namespace Pro8.PathPaid]
-- import Submission.MixedLiftPaid
-- [JointRate.lean:1971, before namespace Pro8.PathPaid]
/-! One uniform paid two-vector evaluator for every iterated commutator.
The degree is read from the header. Binomial coefficients are generated as
complex scalars, with no large integer coefficient or free advice table.
Every A and Z invocation retains its literal external fee. -/
-- [JointRate.lean:2162, before section]
-- Original module Submission.PathOps
-- [JointRate.lean:2164, before namespace Pro8]
-- import Submission.MixedLiftPaid
-- [JointRate.lean:2166, before namespace Pro8]
/-! Common operation composition and paid header setup. These are the
original CodedOrbit and SpinInstall adapters with their orbit-specific
abbreviations replaced by definitionally equal line and bench types. -/
-- [JointRate.lean:2212, before section]
-- Original module Submission.PathScale
-- [JointRate.lean:2214, before namespace Pro8.JordanProduct]
-- import Submission.JointSelectorAble
-- [JointRate.lean:2215, before namespace Pro8.JordanProduct]
/-! Shared dyadic normalization, extracted from Codex Update 2
PackedDFT and generalized to arbitrary index universes. -/
-- [JointRate.lean:2262, before section]
-- Original module Submission.Pro8.JordanProduct
-- [JointRate.lean:2264, before namespace Pro8.JordanPath]
-- import Submission.Pro8.Path
-- [JointRate.lean:2265, before namespace Pro8.JordanPath]
-- import Submission.JordanWigner
-- [JointRate.lean:2266, before namespace Pro8.JordanPath]
-- import Mathlib.Tactic.Abel
-- [JointRate.lean:2268, before namespace Pro8.JordanPath]
/-! Shared signed operator-product path. Extracted from Codex Update 2,
with the ordered path imported from the common implementation. -/
-- [JointRate.lean:2271, before namespace Pro8.JordanPath]
/-! A signed forest on the physical C03 line. Bit numbers in each layer
are relative to a single offset. Both addresses read by an edge stay in
the declared line, including for shared parents and arbitrary input. -/
-- [JointRate.lean:2281, before theorem edge_commute]
/- /-- A product of two signs can pass a distinct third sign. -/ -/
-- [JointRate.lean:2302, before namespace Pro8.JordanProduct]
/-! A chain for operator-valued products and one two-occurrence correction.

Slots are numbered 0 through n. All tags share one Jordan–Wigner prefix.
Reversing the physical order of the layers makes the last tags exactly
the signed stack used by the next correction, with no preceding parity.
Only *different* slots must commute. Weights can be noncommuting operators.
-/
-- [JointRate.lean:2417, before def collect]
/- /-- One combined stage is repeated n times. The final stage is separate. -/ -/
-- [JointRate.lean:2437, before def supply]
/- /-- The same independent terminal stack, indexed by the entire query. -/ -/
-- [JointRate.lean:2441, before theorem correction]
/- /-- The supplied sum occurs exactly twice. No commutation between J i and
J j, or between two weights, is needed. -/ -/
-- [JointRate.lean:2461, before theorem strip]
/- /-- Taking the supplied actions to be identities removes the final tag. -/ -/
-- [JointRate.lean:2472, before namespace Pro8.JordanProduct]
/-! Exact-count terminal stage for a charge path. The old terminal
stack is used only in the proof. At execution time its two passes
are replaced by one anticommutator with an untagged final stage. -/
-- [JointRate.lean:2548, before def bulk]
/- /-- The repeated part uses only the first n slots. -/ -/
-- [JointRate.lean:2551, before def finish]
/- /-- The last slot needs just one signed flip per index. -/ -/
-- [JointRate.lean:2572, before theorem charge]
/- /-- Two final-stage calls and two bulk runs, including the n = 0 case.
No separate evaluation of the outgoing signed stack occurs. -/ -/
-- [JointRate.lean:2591, before section]
-- Original module Submission.Pro8.JordanTape
-- [JointRate.lean:2593, before namespace Pro8.JordanTape]
-- import Submission.Pro8.JordanProduct
-- [JointRate.lean:2594, before namespace Pro8.JordanTape]
-- import Submission.PathHornerPaid
-- [JointRate.lean:2595, before namespace Pro8.JordanTape]
-- import Submission.PathOps
-- [JointRate.lean:2596, before namespace Pro8.JordanTape]
-- import Submission.PathScale
-- [JointRate.lean:2598, before namespace Pro8.JordanTape]
/-! Actual paid product paths, sharing the uniform arbitrary-degree Horner
executor and the common scaling and operation-composition primitives. -/
-- [JointRate.lean:2636, before theorem scanActs]
/- /-- The previous paid scan contract is an exact-cost corollary of the
shared evaluator. Its coefficients are generated, never supplied as advice. -/ -/
-- [JointRate.lean:2741, before structure PathData]
/- /-- The family of label types, all addresses and all depths can vary
with the problem instance. -/ -/
-- [JointRate.lean:2765, before theorem chargeProgram]
/- /-- One fixed program over arbitrary painted lines. Ordinary work
includes all scalar setup, loop control, line joins and normalization. -/ -/
-- [JointRate.lean:2785, before section]
-- Original module Submission.Pro8.JordanRuntime
-- [JointRate.lean:2787, before namespace Pro8.JordanTape]
-- import Submission.Pro8.JordanTape
-- [JointRate.lean:2788, before namespace Pro8.JordanTape]
-- import Submission.RecursionClosure
-- [JointRate.lean:2800, before theorem Acts.prepare]
/- /-- A prepared header is charged just once, before running the path. -/ -/
-- [JointRate.lean:2826, before structure Family]
/- /-- Each form has a fixed header, but accepts every input line. -/ -/
-- [JointRate.lean:2851, before theorem close]
/- /-- One fixed, closed bounded recursion. The local estimate is paid at
every node. External tariffs are aggregated with their actual multiplicities. -/ -/
-- [JointRate.lean:2922, before section]
-- Original module Submission.PathForest
-- [JointRate.lean:2924, before namespace Pro8.Tree]
-- import Submission.Pro8.Path
-- [JointRate.lean:2925, before namespace Pro8.Tree]
-- import Submission.JordanWigner
-- [JointRate.lean:2927, before namespace Pro8.Tree]
/-! A binary forest on real bit positions. Every block stores its leaves
first and its root last, with one unused bit. All signs run from bit zero
so that the transport theorem can act on the full dirty register. -/
-- [JointRate.lean:3062, before section]
-- Original module Submission.PathMatching
-- [JointRate.lean:3064, before namespace Pro8.Match]
-- import Submission.ChargedChart
-- [JointRate.lean:3066, before namespace Pro8.Match]
/-! A nested or disjoint matching of signed Clifford edges needs only
two scalar sign passes around the ordinary two-endpoint flip sum. No
clean register, square root, imaginary scalar or nonzero weight is needed. -/
-- [JointRate.lean:3187, before section]
-- Original module Submission.PathPairPaid
-- [JointRate.lean:3189, before namespace Pro8.PathPaid]
-- import Submission.PathOps
-- [JointRate.lean:3190, before namespace Pro8.PathPaid]
-- import Submission.PathHornerPaid
-- [JointRate.lean:3192, before namespace Pro8.PathPaid]
/-! Final brackets and degree-two pencils share the same paid evaluator.
The two-step version saves the initial diagonal image until return. -/
-- [JointRate.lean:3267, before section]
-- Original module Submission.PathPencil
-- [JointRate.lean:3269, before namespace Pro8.Path]
-- import Submission.PathHorner
-- [JointRate.lean:3270, before namespace Pro8.Path]
-- import Mathlib.Tactic.Abel
-- [JointRate.lean:3272, before namespace Pro8.Path]
/-! The degree-two case of the common commutator evaluation. Operators
from different blocks commute, but the term from the same block must
retain both orders. Empty families are permitted. -/
-- [JointRate.lean:3324, before section]
-- Original module Submission.PathSlots
-- [JointRate.lean:3326, before namespace Pro8.Tree]
-- import Mathlib.Data.Nat.Log
-- [JointRate.lean:3327, before namespace Pro8.Tree]
-- import Mathlib.Algebra.BigOperators.Ring.Finset
-- [JointRate.lean:3329, before namespace Pro8.Tree]
/-! A contiguous index enumerates every second level of a binary tree.
The same formula handles the final single level and either parity.
Reversing parent order makes intervals at one level strictly nested. -/
-- [JointRate.lean:3453, before section]
-- Original module Submission.PathLinear
-- [JointRate.lean:3455, before namespace Pro8.PathPaid]
-- import Submission.JointSelectorAble
-- [JointRate.lean:3457, before namespace Pro8.PathPaid]
/-! A single charged array pass for a two-input linear combination.
The coefficients and arrays are actual readable values at the caller. -/
-- [JointRate.lean:3486, before section]
-- Original module Submission.SparsePredictor
-- [JointRate.lean:3488, before namespace Pro9.B10.Sparse]
-- import Submission.JointSelectorAble
-- [JointRate.lean:3490, before namespace Pro9.B10.Sparse]
/-! Operator Newton recurrence for the sparse-repair predictor. The scalar
spectral values are connected separately; these operators make no spectral
or support assumption and act on every complex input line. -/
-- [JointRate.lean:3530, before section]
-- Original module Submission.SparsePredictorPaid
-- [JointRate.lean:3532, before namespace Pro9.B10.Sparse.Paid]
-- import Submission.SparsePredictor
-- [JointRate.lean:3533, before namespace Pro9.B10.Sparse.Paid]
-- import Submission.PathHornerPaid
-- [JointRate.lean:3534, before namespace Pro9.B10.Sparse.Paid]
-- import Submission.PathLinear
-- [JointRate.lean:3536, before namespace Pro9.B10.Sparse.Paid]
/-! One uniform Newton loop returns both the residue and its partial sum.
All coefficients are generated as exact scalars. Every transform call
retains its literal external fee; no coefficient table is an input. -/
-- [JointRate.lean:3600, before theorem together]
/- /-- A single fixed program handles every degree and every input line. -/ -/
-- [JointRate.lean:3668, before theorem corrected]
/- /-- The first evaluation keeps P x while Q x passes through the repair.
The second evaluation applies Q once more. Normalization is an actual
charged scalar computation from the header. -/ -/
-- [JointRate.lean:3723, before section]
-- Original module Submission.JointRate
-- [JointRate.lean:3725, before namespace Pro9.B10.JointRate]
-- import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
-- [JointRate.lean:3727, before namespace Pro9.B10.JointRate]
/-! Analytic obligations for the joint-node Pro8 construction. These lemmas
absorb its stated numerical rate and polynomial code-table preparation.
They do not construct the missing RAM evaluator or assume one implicitly. -/
-- [JointRate.lean:3740, before theorem polynomial_volume]
/- /-- A fixed polynomial in the pair height costs at most one exponential
volume eventually. The constant is explicit in the quantified input. -/ -/

-- ===== Submission/OuterPackedGroupsCompile.lean (19 comments) =====
-- [OuterPackedGroupsCompile.lean:3, before section]
-- Original module Submission.OuterPackedCore
-- [OuterPackedGroupsCompile.lean:5, before namespace OAI.PowerSaving.ReelKit]
-- import Submission.ReelCompile
-- [OuterPackedGroupsCompile.lean:13, before def copyIn]
/- /-- Copy shears keep their three real mixes and carry their diagonals at the
boundary. No value of a scratch cell is assumed. -/ -/
-- [OuterPackedGroupsCompile.lean:344, before section]
-- Original module Submission.OuterPackedBatch
-- [OuterPackedGroupsCompile.lean:346, before namespace OAI.PowerSaving.ReelKit]
-- import Submission.OuterPackedCore
-- [OuterPackedGroupsCompile.lean:407, before def packedAxis]
/- /-- Both layout changes are composed into the neighboring stroke metadata.
There are no separate input or output permutation beats in the body. -/ -/
-- [OuterPackedGroupsCompile.lean:630, before section]
-- Original module Submission.OuterPackedCompile
-- [OuterPackedGroupsCompile.lean:632, before namespace OAI.PowerSaving.RAM.Bench]
-- import Submission.OuterPackedBatch
-- [OuterPackedGroupsCompile.lean:710, before theorem concat_const]
/- /-- A fixed number of packed components is composed directly. The metadata
proof does not build the discarded serialized reel of each component. -/ -/
-- [OuterPackedGroupsCompile.lean:766, before theorem stridedAxis]
/- /-- The new axis adapter exposes executable body and composed boundary metadata
directly. Calling `.unfold` gives the ordinary typed compiler capability. -/ -/
-- [OuterPackedGroupsCompile.lean:783, before section]
-- Original module Submission.OuterPackedGroups
-- [OuterPackedGroupsCompile.lean:785, before namespace OAI.PowerSaving.ReelKit.PackedReel]
-- import Submission.OuterPackedCompile
-- [OuterPackedGroupsCompile.lean:786, before namespace OAI.PowerSaving.ReelKit.PackedReel]
-- import Submission.GroupPrefix
-- [OuterPackedGroupsCompile.lean:827, before theorem creates_tensor_step]
/- /-- Compose the native packed row and column actions without a second schedule. -/ -/
-- [OuterPackedGroupsCompile.lean:910, before def padBodyTo]
/- /-- Keep each group's final ordinary-coordinate boundary pending until the
common last beat. The intermediate idle padding never materializes that boundary. -/ -/
-- [OuterPackedGroupsCompile.lean:1046, before section]
-- Original module Submission.OuterPackedGroupsCompile
-- [OuterPackedGroupsCompile.lean:1048, before namespace OAI.PowerSaving.RAM.Bench]
-- import Submission.OuterPackedGroups
-- [OuterPackedGroupsCompile.lean:1097, before theorem outerPackedDepth_of_ticks]
/- /-- Existing public setup already knows the old total depth. The shorter exact
depth is obtained by word arithmetic; no new preparation oracle is needed. -/ -/
-- [OuterPackedGroupsCompile.lean:1132, before theorem outerPackedRaw_computes]
/- One physical pair/triple scan independent of the eventual padding height. -/

-- ===== Submission/Q64Install.lean (131 comments) =====
-- [Q64Install.lean:9, before section]
-- Original module Submission.BareBlocks
-- [Q64Install.lean:11, before namespace Pro8.Label]
-- import Submission.BareSelector
-- [Q64Install.lean:13, before namespace Pro8.Label]
/-! Both moment chains and the complementary chain now use the
actual signed path. The equations below retain the gain operator on
the input side so no assumption on an implicit matrix is needed. -/
-- [Q64Install.lean:122, before section]
-- Original module Submission.BareDecode
-- [Q64Install.lean:124, before namespace Pro8.Label]
-- import Submission.BareBlocks
-- [Q64Install.lean:126, before namespace Pro8.Label]
/-! The decoder and its linear transpose are implemented by the same
pointwise two-by-two action. Testing one retained row gives the exact
return at that row, including singleton and empty buckets. -/
-- [Q64Install.lean:231, before section]
-- Original module Submission.BareMiddle
-- [Q64Install.lean:233, before namespace Pro8.Label]
-- import Submission.BareDecode
-- [Q64Install.lean:234, before namespace Pro8.Label]
-- import Submission.BareChoosePaid
-- [Q64Install.lean:236, before namespace Pro8.Label]
/-! The two selected middle actions apply the private chirp to each
decoded line and return its radial multiplier and arbitrary high gain.
The sentinel 0 has a safe address and is killed by the decoder. -/
-- [Q64Install.lean:340, before section]
-- Original module Submission.BareReturn
-- [Q64Install.lean:342, before namespace Pro8.Label]
-- import Submission.BareMiddle
-- [Q64Install.lean:344, before namespace Pro8.Label]
/-! Multiplying each transposed moment by its actual return yields
a complete Fourier synthesis. Omitted rows cost nothing because the
multiplier itself is zero off the list radius. -/
-- [Q64Install.lean:419, before section]
-- Original module Submission.BareBalance
-- [Q64Install.lean:421, before namespace Pro8.Label]
-- import Submission.BareReturn
-- [Q64Install.lean:423, before namespace Pro8.Label]
/-! The complementary path needs no private K. Even weights vanish
in the complement. On every odd weight the extra K is cancelled by
the accumulated private involutions of the physical letter pairs. -/
-- [Q64Install.lean:521, before section]
-- Original module Submission.BareMenu
-- [Q64Install.lean:523, before namespace Pro8.Label]
-- import Submission.BareDecode
-- [Q64Install.lean:524, before namespace Pro8.Label]
-- import Submission.BareTable
-- [Q64Install.lean:525, before namespace Pro8.Label]
-- import Submission.ListCodeFilterRAM
-- [Q64Install.lean:526, before namespace Pro8.Label]
-- import Submission.CodedWalshMoves
-- [Q64Install.lean:528, before namespace Pro8.Label]
/-! Uniform scalar preparation for the radial kernel and its residual.
The only input is the word a. All exact complex coefficients are generated
by charged loops; the paired multipliers share the generated code book. -/
-- [Q64Install.lean:639, before theorem menu_paid]
/- /-- One program for every height, in either multiplication mode. -/ -/
-- [Q64Install.lean:668, before section]
-- Original module Submission.BareMasks
-- [Q64Install.lean:670, before namespace Pro8.Label]
-- import Submission.BareMenu
-- [Q64Install.lean:671, before namespace Pro8.Label]
-- import Submission.BareBalance
-- [Q64Install.lean:673, before namespace Pro8.Label]
/-! Paid exact character tables for every query and every upper mask.
Preparation takes only a, and lookup preserves arbitrary surrounding data. -/
-- [Q64Install.lean:744, before section]
-- Original module Submission.BareMotion
-- [Q64Install.lean:746, before namespace Pro8.Label]
-- import Submission.BareBalance
-- [Q64Install.lean:748, before namespace Pro8.Label]
/-! The aggregate translation has one reversible private displacement
per query. It changes no sign or label field and commutes even for
repeated query positions. -/
-- [Q64Install.lean:836, before section]
-- Original module Submission.BareStack
-- [Q64Install.lean:838, before namespace Pro8.Label.Motion]
-- import Submission.BareMotion
-- [Q64Install.lean:840, before namespace Pro8.Label.Motion]
/-! A single signed layer is an orbit directly. Adjacent pairs become
an orbit after adjoining a third, independent layer. The third layer
is removed by a paid anticommutator, leaving all its input unchanged. -/
-- [Q64Install.lean:940, before section]
-- Original module Submission.BareFrame
-- [Q64Install.lean:942, before namespace Pro8.Label.Motion]
-- import Submission.BareStack
-- [Q64Install.lean:944, before namespace Pro8.Label.Motion]
/-! Signed action on the full line. Only three flips, three prefix
signs and the private displacement are required per generator lookup.
An orbit table can therefore be built in linear ordinary time. -/
-- [Q64Install.lean:1032, before section]
-- Original module Submission.BareMotionLookup
-- [Q64Install.lean:1034, before namespace Pro8.Label.Motion]
-- import Submission.BareFrame
-- [Q64Install.lean:1036, before namespace Pro8.Label.Motion]
/-! A lookup costs constant ordinary work. Address powers and signs
come from the same paid kit as the private translation. -/
-- [Q64Install.lean:1129, before section]
-- Original module Submission.BareMotionPaid
-- [Q64Install.lean:1131, before namespace Pro8.Label.Motion]
-- import Submission.BareMotionLookup
-- [Q64Install.lean:1133, before namespace Pro8.Label.Motion]
/-! Exact signed call charges. A single tagged displacement needs
four child calls per pivot row. A paired tag uses the lifted orbit
twice and the plain third layer twice. -/
-- [Q64Install.lean:1206, before section]
-- Original module Submission.BareCollect
-- [Q64Install.lean:1208, before namespace Pro8.Label]
-- import Submission.BareMotionPaid
-- [Q64Install.lean:1210, before namespace Pro8.Label]
/-! A whole weighted sum shares the two Walsh legs. The physical
translation changes with the query while the two auxiliary words,
and hence the two chart legs, are common to the sum. -/
-- [Q64Install.lean:1294, before section]
-- Original module Submission.BareCollectPaid
-- [Q64Install.lean:1296, before namespace Pro8.Label]
-- import Submission.BareCollect
-- [Q64Install.lean:1298, before namespace Pro8.Label]
/-! Ordinary and external charges for a complete weighted family.
The literal upper bounds serve either one sign or a paired sign and
remain valid when the letter is unchanged. -/
-- [Q64Install.lean:1361, before section]
-- Original module Submission.BarePrefix
-- [Q64Install.lean:1363, before namespace Pro8.Label]
-- import Submission.BareCollectPaid
-- [Q64Install.lean:1365, before namespace Pro8.Label]
/-! The shared Jordan product uses cumulative signs. A short
prefix diagonal converts each such sign to an independent local plane.
For paired layers both diagonals act before the local sign product. -/
-- [Q64Install.lean:1462, before section]
-- Original module Submission.BareGate
-- [Q64Install.lean:1464, before namespace Pro8.Label]
-- import Submission.BarePrefix
-- [Q64Install.lean:1466, before namespace Pro8.Label]
/-! Split a slot into finitely many letter gates. The active address
is changed by a six-bit XOR. Gates are supported below every signed
plane, including when no space separates the label from the plane. -/
-- [Q64Install.lean:1531, before section]
-- Original module Submission.BareGroups
-- [Q64Install.lean:1533, before namespace Pro8.Label]
-- import Submission.BareGate
-- [Q64Install.lean:1535, before namespace Pro8.Label]
/-! Regroup one genuine Jordan stage into 64² weighted displacement
families, with the common prefix applied once. Each direction uses
the original place order, including repeated query positions. -/
-- [Q64Install.lean:1626, before section]
-- Original module Submission.BareMarker
-- [Q64Install.lean:1628, before namespace Pro8.Label]
-- import Submission.BareGroups
-- [Q64Install.lean:1630, before namespace Pro8.Label]
/-! The marker is only a weighted signed orbit with one diagonal.
The query gain depends on the frozen high word, with explicit scalar
interpolation coefficients and no dependence on the active payload. -/
-- [Q64Install.lean:1689, before section]
-- Original module Submission.BareSums
-- [Q64Install.lean:1691, before namespace Pro8.Label]
-- import Submission.BareMarker
-- [Q64Install.lean:1693, before namespace Pro8.Label]
/-! Summing a fixed number of actions uses ordinary composition.
Variable-length sums use a single RAM loop, retaining the original
line for all evaluations and charging every term at its actual price. -/
-- [Q64Install.lean:1774, before section]
-- Original module Submission.BareDigit
-- [Q64Install.lean:1776, before namespace Pro8.Label]
-- import Submission.BareSums
-- [Q64Install.lean:1777, before namespace Pro8.Label]
-- import Submission.CodedWalshMoves
-- [Q64Install.lean:1779, before namespace Pro8.Label]
/-! Reuse the six-bit polynomial programs on a bounded input pair.
Here their work and word heights are absolute constants, independently
of both the enclosing header and the physical address size. -/
-- [Q64Install.lean:1869, before section]
-- Original module Submission.BareCache
-- [Q64Install.lean:1871, before namespace Pro8.Label]
-- import Submission.BareDigit
-- [Q64Install.lean:1873, before namespace Pro8.Label]
/-! Common prepared header used by all five signed paths. The code
book inside the header is the deterministic list-two packet. Lookup
does not depend on the actual input line. -/
-- [Q64Install.lean:1992, before section]
-- Original module Submission.BareTone
-- [Q64Install.lean:1994, before namespace Pro8.Label]
-- import Submission.BareCache
-- [Q64Install.lean:1996, before namespace Pro8.Label]
/-! Letter weights are evaluated in bounded time from the paid
packet. This uses neither a 64² array per query nor a free function
on the recursive port. -/
-- [Q64Install.lean:2101, before section]
-- Original module Submission.BareGroupPaid
-- [Q64Install.lean:2103, before namespace Pro8.Label]
-- import Submission.BareTone
-- [Q64Install.lean:2105, before namespace Pro8.Label]
/-! The two possible sign layouts use signed prefix corrections. The
column chart commutes with both the gate and these corrections. -/
-- [Q64Install.lean:2350, before namespace Pro8.Label]
-- The full rows for one fixed ordered pair of letters share a chart.
-- [Q64Install.lean:2467, before namespace Pro8.Label]
-- Direct and nested panels have one shared typed interface.
-- [Q64Install.lean:2540, before section]
-- Original module Submission.BareStage
-- [Q64Install.lean:2542, before namespace Pro8.Label]
-- import Submission.BareGroupPaid
-- [Q64Install.lean:2544, before namespace Pro8.Label]
/-! The entire repeated part is one variable-length RAM loop.
The marker, final layer and repeated part share a single bank and
the same signed and Walsh child programs. -/
-- [Q64Install.lean:2626, before section]
-- Original module Submission.BarePathPaid
-- [Q64Install.lean:2628, before namespace Pro8.Label]
-- import Submission.BareStage
-- [Q64Install.lean:2630, before namespace Pro8.Label]
/-! The whole path is one genuine Jordan charge program. Its work
and signed account are quadratic in the code parameter. The shared
column Walsh account is linear, and no narrow Walsh is charged here.
No iteration or callback is hidden in a unit-cost scalar lookup. -/
-- [Q64Install.lean:2703, before section]
-- Original module Submission.BareCatalog
-- [Q64Install.lean:2705, before namespace Pro8.Label]
-- import Submission.BarePathPaid
-- [Q64Install.lean:2706, before namespace Pro8.Label]
-- import Submission.BareMenu
-- [Q64Install.lean:2707, before namespace Pro8.Label]
-- import Submission.BareMasks
-- [Q64Install.lean:2709, before namespace Pro8.Label]
/-! The user header never carries an arbitrary coefficient table.
The catalogue is built by a single fixed polynomial program on a.
In particular it contains the radial multipliers, interpolation
coefficients, actual decoder matrices and all signed scalar levels. -/
-- [Q64Install.lean:2802, before section]
-- Original module Submission.BareAdapters
-- [Q64Install.lean:2804, before namespace Pro8.Label]
-- import Submission.BareCatalog
-- [Q64Install.lean:2806, before namespace Pro8.Label]
/-! Every decoder entry and middle gain is read from the actual
prepared data. The two selected private actions share the same Walsh
supplier. Zero labels use an in-bounds dummy position. -/
-- [Q64Install.lean:2914, before section]
-- Original module Submission.BareInvoice
-- [Q64Install.lean:2916, before namespace Pro8.Label]
-- import Submission.BareAdapters
-- [Q64Install.lean:2918, before namespace Pro8.Label]
/-! Literal composition of the decoded lanes. This deliberately
counts repeated evaluations in the two separate transpose programs.
There are eleven complete signed path charges and eight additional
private Walsh legs per spectator row. -/
-- [Q64Install.lean:3010, before section]
-- Original module Submission.BarePrecompute
-- [Q64Install.lean:3012, before namespace Pro8.Label]
-- import Submission.BareCatalog
-- [Q64Install.lean:3014, before namespace Pro8.Label]
/-! Install the joint scalar and code catalogue alongside the physical
window tables. The setup degree is fixed before all dimensions and
ambient banks. The resulting header also retains the caller's words. -/
-- [Q64Install.lean:3668, before theorem top_paid]
/- /-- The outer pencil uses one nested T on the first 6a paired slots.
The inner instance uses the direct Walsh chart; no recursive assumption
is made on the pencil itself. Both preparations are in the price. -/ -/
-- [Q64Install.lean:3717, before section]
-- Original module Submission.Q64Base
-- [Q64Install.lean:3719, before namespace Pro9.B10.Q64]
-- import Submission.Q64Port
-- [Q64Install.lean:3720, before namespace Pro9.B10.Q64]
-- import Submission.AdjacencyDirect
-- [Q64Install.lean:3721, before namespace Pro9.B10.Q64]
-- import Submission.BareTable
-- [Q64Install.lean:3723, before namespace Pro9.B10.Q64]
/-! The finite base uses an actual entrywise Walsh decoder and
the direct signed scan. The height bound is fixed outside the
uniform program, so no child handler is consulted below it. -/
-- [Q64Install.lean:3803, before section]
-- Original module Submission.Q64Stages
-- [Q64Install.lean:3805, before namespace Pro9.B10.Q64]
-- import Submission.Q64Counts
-- [Q64Install.lean:3806, before namespace Pro9.B10.Q64]
-- import Submission.Q64Join
-- [Q64Install.lean:3807, before namespace Pro9.B10.Q64]
-- import Submission.SparseWalsh
-- [Q64Install.lean:3809, before namespace Pro9.B10.Q64]
/-! Join the masked pencil and private repair to a whole Walsh
job. The typed producer hypotheses below specify the operators,
headers, actual physical volume and both charges separately. -/
-- [Q64Install.lean:3919, before section]
-- Original module Submission.Q64Frame
-- [Q64Install.lean:3921, before namespace Pro9.B10.Q64]
-- import Submission.Q64Stages
-- [Q64Install.lean:3923, before namespace Pro9.B10.Q64]
/-! Execute a large node against the live recursion frame. The same
handler supplies signed or Walsh jobs on any intermediate line. No
estimate on its prices is needed. -/
-- [Q64Install.lean:4012, before section]
-- Original module Submission.Q64Cut
-- [Q64Install.lean:4014, before namespace Pro9.B10.Q64]
-- import Submission.Q64Frame
-- [Q64Install.lean:4015, before namespace Pro9.B10.Q64]
-- import Submission.Q64Invoice
-- [Q64Install.lean:4017, before namespace Pro9.B10.Q64]
/-! A common finite cut for both kinds of job. The cut is chosen
after fixing the implementation constants and before the recursive
frame, input index or line. -/
-- [Q64Install.lean:4078, before section]
-- Original module Submission.Q64Dispatch
-- [Q64Install.lean:4080, before namespace Pro9.B10.Q64]
-- import Submission.Q64Cut
-- [Q64Install.lean:4081, before namespace Pro9.B10.Q64]
-- import Submission.Q64Base
-- [Q64Install.lean:4083, before namespace Pro9.B10.Q64]
/-! A two-word dispatch tested by the actual RAM. The runtime
reads the tag, compares the input height to a fixed cut and
delegates either to the direct implementation or to the paid frame. -/
-- [Q64Install.lean:4170, before section]
-- Original module Submission.Q64Closed
-- [Q64Install.lean:4172, before namespace Pro9.B10.Q64]
-- import Submission.Q64Dispatch
-- [Q64Install.lean:4174, before namespace Pro9.B10.Q64]
/-! One bounded-recursion solver for both operations. No child
prices, control choices, expansion tables, or advised root data are
passed to the program. The sole pending producer is the q64 pencil. -/
-- [Q64Install.lean:4214, before section]
-- Original module Submission.Q64Production
-- [Q64Install.lean:4216, before namespace Pro9.B10.Q64]
-- import Submission.Q64Closed
-- [Q64Install.lean:4217, before namespace Pro9.B10.Q64]
-- import Submission.FivePrograms
-- [Q64Install.lean:4219, before namespace Pro9.B10.Q64]
/-! Conditional transfer to the public programs. It suffices to build
the uniform paid pencil in each hardware mode and paint. Both full
RAM solvers, including their shared order choice, then follow. -/
-- [Q64Install.lean:4253, before section]
-- Original module Submission.Q64Install
-- [Q64Install.lean:4255, before namespace Pro9.B10.Q64]
-- import Submission.Q64Production
-- [Q64Install.lean:4256, before namespace Pro9.B10.Q64]
-- import Submission.BarePencilPaid
-- [Q64Install.lean:4258, before namespace Pro9.B10.Q64]
/-! Install the paid q64 selector in the common recursion. All
setup degrees are chosen before the recursion frame and its live
handler. Both public order programs are exact at positive lengths. -/

-- ===== Submission/Q64Invoice.lean (97 comments) =====
-- [Q64Invoice.lean:7, before section]
-- Original module Submission.Q64Port
-- [Q64Invoice.lean:9, before namespace Pro9.B10.Q64]
-- import Submission.Pro8.JordanRuntime
-- [Q64Invoice.lean:10, before namespace Pro9.B10.Q64]
-- import Submission.SlabWalsh
-- [Q64Invoice.lean:11, before namespace Pro9.B10.Q64]
-- import Submission.OrbitReversePaid
-- [Q64Invoice.lean:13, before namespace Pro9.B10.Q64]
/-! Both recursive jobs share one pair-header port. Preparing that
header costs six units in addition to the one invocation unit already
included in Slab.Performs. Those six units are ordinary work. -/
-- [Q64Invoice.lean:99, before section]
-- Original module Submission.CodedOrbitGain
-- [Q64Invoice.lean:101, before namespace Pro8.CodedOrbit]
-- import Submission.CodedOrbit
-- [Q64Invoice.lean:103, before namespace Pro8.CodedOrbit]
/-! The forward and transposed slot have one common scalar table at
the unchanged source digit. A displacement changes the digit after
its signed sum in the forward direction and before that sum on return. -/
-- [Q64Invoice.lean:114, before def score]
/- /-- A natural-number table entry. Both coordinates are zero based.
The interpolation moment uses the one-based query label. -/ -/
-- [Q64Invoice.lean:146, before section]
-- Original module Submission.PackedTagLookup
-- [Q64Invoice.lean:148, before namespace Pro8.PackedTags]
-- import Submission.PackedTags
-- [Q64Invoice.lean:150, before namespace Pro8.PackedTags]
/-! Constant-work tag access on the full physical address. Only the lower
tag and label bits index the local deck. All spectators are copied into
the result by bounded word arithmetic. -/
-- [Q64Invoice.lean:173, before section]
-- Original module Submission.CodedOrbitTable
-- [Q64Invoice.lean:175, before namespace Pro8.CodedOrbit]
-- import Submission.CodedOrbitGain
-- [Q64Invoice.lean:176, before namespace Pro8.CodedOrbit]
-- import Submission.PackedTagBuild
-- [Q64Invoice.lean:178, before namespace Pro8.CodedOrbit]
/-! Paid small tables for one displacement. Preparation depends only
on the label volume and uses the deterministic code. The physical
phase and weight lookup is constant work on every spectator row. -/
-- [Q64Invoice.lean:212, before section]
-- Original module Submission.CodedOrbitExec
-- [Q64Invoice.lean:214, before namespace Pro8.CodedOrbit]
-- import Submission.PathOps
-- [Q64Invoice.lean:215, before namespace Pro8.CodedOrbit]
-- import Submission.CodedOrbitTable
-- [Q64Invoice.lean:217, before namespace Pro8.CodedOrbit]
/-! Four signed calls for an odd stack, ten for an even stack including
the empty one. All gains and addresses come from the two small tables.
The same ordinary and external profiles apply to both orientations. -/
-- [Q64Invoice.lean:253, before section]
-- Original module Submission.CodedOrbitSlot
-- [Q64Invoice.lean:255, before namespace Pro8.CodedOrbit]
-- import Submission.CodedOrbitExec
-- [Q64Invoice.lean:257, before namespace Pro8.CodedOrbit]
/-! One entire physical charged label slot, with an exact signed
invoice and charged preparation from only the three ordinary indices.
No preparation is repeated on individual physical cells. -/
-- [Q64Invoice.lean:289, before section]
-- Original module Submission.CodedOrbitRoot
-- [Q64Invoice.lean:291, before namespace Pro8.CodedOrbit]
-- import Submission.CodedOrbitClosed
-- [Q64Invoice.lean:292, before namespace Pro8.CodedOrbit]
-- import Submission.CodedWalshDirty
-- [Q64Invoice.lean:294, before namespace Pro8.CodedOrbit]
/-! End-to-end transfer on the complete dyadic grid. The extra tag
register is genuine and arbitrary. A signed supplier is used at its
actual direction count, with table setup separately included. -/
-- [Q64Invoice.lean:333, before section]
-- Original module Submission.CodedOrbitBudget
-- [Q64Invoice.lean:335, before namespace Pro8.CodedOrbit]
-- import Submission.CodedOrbitRoot
-- [Q64Invoice.lean:337, before namespace Pro8.CodedOrbit]
/-! End-to-end normalized cost for the two-moment gather. One program
serves the entire dyadic domain, including the finite base where setup
is shown separately. On the volume tail, setup is absorbed. -/
-- [Q64Invoice.lean:384, before section]
-- Original module Submission.Q64Scale
-- [Q64Invoice.lean:386, before namespace Pro9.B10.Q64]
-- import Submission.SpinGeometry
-- [Q64Invoice.lean:387, before namespace Pro9.B10.Q64]
-- import Submission.CodedOrbitBudget
-- [Q64Invoice.lean:388, before namespace Pro9.B10.Q64]
-- import Submission.JointRate
-- [Q64Invoice.lean:390, before namespace Pro9.B10.Q64]
/-! Integer scales shared by the signed and Walsh branches. This is
the actual executable floor/clamp geometry and the actual two-moment
selector. There is no q=32 substitution. -/
-- [Q64Invoice.lean:448, before theorem rank_eq]
/- /-- The clamp neither changes the asymptotic rank nor hides a switch. -/ -/
-- [Q64Invoice.lean:479, before theorem reserve]
/- /-- Any fixed polynomial in log₂ k multiplied by 2^a leaves an
arbitrary constant factor of headroom inside the physical height k. -/ -/
-- [Q64Invoice.lean:503, before lemma tag_upper]
/- /-- Literal q=64 list-two width. The L+1 factor counts interpolation
nodes. The selector includes the additional lift register. -/ -/
-- [Q64Invoice.lean:535, before theorem setups]
/- /-- Both the parameter-only preparation and the tag-local preparation
fit. The quantifier over D is outside the asymptotic threshold. -/ -/
-- [Q64Invoice.lean:552, before section]
-- Original module Submission.Q64Potential
-- [Q64Invoice.lean:554, before namespace Pro9.B10.Q64]
-- import Submission.Q64Scale
-- [Q64Invoice.lean:556, before namespace Pro9.B10.Q64]
/-! Integer potentials for the coupled signed and Walsh calls. The
Walsh exponent is three plus a subpower before the outer tensor. No iterated
real exponential occurs in a child tariff. -/
-- [Q64Invoice.lean:568, before def bonus]
/- /-- The one integer tariff for both the recursive Walsh jobs and the public
program. Its slack absorbs the loss under y ↦ O(√(y log y)) and is subpower. -/ -/
-- [Q64Invoice.lean:641, before theorem contract]
/- /-- One fixed secondary price works for every positive final epsilon. -/ -/
-- [Q64Invoice.lean:724, before section]
-- Original module Submission.Q64SignedMargin
-- [Q64Invoice.lean:726, before namespace Pro9.B10.Q64]
-- import Submission.Q64Potential
-- [Q64Invoice.lean:728, before namespace Pro9.B10.Q64]
/-! The signed branch uses rank y−8D. Its two large children lose
at least one full binary logarithm in D, including all integer rounding.
The much shorter Walsh child and any fixed setup constant fit as well. -/
-- [Q64Invoice.lean:786, before def inner]
/- /-- The child pencil covers exactly the parent stripe by prefix gain. -/ -/
-- [Q64Invoice.lean:898, before section]
-- Original module Submission.BareLetters
-- [Q64Invoice.lean:900, before namespace Pro8.Label]
-- import Submission.BareRadial
-- [Q64Invoice.lean:902, before namespace Pro8.Label]
/-! The charged and complementary chains have the same signed layout.
Only their two local endpoints and scalar entries differ. -/
-- [Q64Invoice.lean:1012, before section]
-- Original module Submission.BareSelector
-- [Q64Invoice.lean:1014, before namespace Pro8.Label]
-- import Submission.BareLetters
-- [Q64Invoice.lean:1015, before namespace Pro8.Label]
-- import Submission.PackedTags
-- [Q64Invoice.lean:1016, before namespace Pro8.Label]
-- import Submission.Pro8.JordanTape
-- [Q64Invoice.lean:1018, before namespace Pro8.Label]
/-! Instantiate the shared Jordan product on the actual two-word
layout. Label slots use distinct auxiliary windows. The common gains
may depend on arbitrary data in a high, unchanged spectator window. -/
-- [Q64Invoice.lean:1123, before section]
-- Original module Submission.Q64Layout
-- [Q64Invoice.lean:1125, before namespace Pro9.B10.Q64]
-- import Submission.Q64Scale
-- [Q64Invoice.lean:1127, before namespace Pro9.B10.Q64]
/-! True private, auxiliary, label and selector widths on both branches.
With q=64 one auxiliary star axis is separate from all 64 letters in
each of the 6a slots. No extra data bit is initialized by this count. -/
-- [Q64Invoice.lean:1184, before theorem control]
/- /-- In the common layout controls follow all private axes. Only two
auxiliary axes are active in a single directional chart. -/ -/
-- [Q64Invoice.lean:1234, before theorem spare_small]
/- /-- The spectator visit is paid at the actual remainder including integer
rounding. This remainder is sublinear in k even with every auxiliary rail. -/ -/
-- [Q64Invoice.lean:1272, before section]
-- Original module Submission.Q64Geometry
-- [Q64Invoice.lean:1274, before namespace Pro9.B10.Q64]
-- import Submission.Q64Layout
-- [Q64Invoice.lean:1275, before namespace Pro9.B10.Q64]
-- import Submission.BareSelector
-- [Q64Invoice.lean:1277, before namespace Pro9.B10.Q64]
/-! The selected-row pencil uses the actual address formulas. This
closes the private fields, the row index, every star and ordinary
letter and all selector widths in a single height. -/
-- [Q64Invoice.lean:1434, before section]
-- Original module Submission.Q64Header
-- [Q64Invoice.lean:1436, before namespace Pro9.B10.Q64]
-- import Submission.Q64Geometry
-- [Q64Invoice.lean:1437, before namespace Pro9.B10.Q64]
-- import Submission.SpinPlan
-- [Q64Invoice.lean:1439, before namespace Pro9.B10.Q64]
/-! A height-only producer. The original floor, square-root and clamp
algorithm produces the query count. Recovering the rank from m+1 and
the dyadic signed depth takes ordinary integer logarithms. -/
-- [Q64Invoice.lean:1546, before section]
-- Original module Submission.Q64SignedNode
-- [Q64Invoice.lean:1548, before namespace Pro9.B10.Q64]
-- import Submission.Q64Header
-- [Q64Invoice.lean:1549, before namespace Pro9.B10.Q64]
-- import Submission.TreeCover
-- [Q64Invoice.lean:1551, before namespace Pro9.B10.Q64]
/-! Paid signed-node assembly at the selected power-of-two layout.
One header word at input. The only external suppliers are the untagged
pencil on the real vector and the signed child at its true height. -/
-- [Q64Invoice.lean:1602, before section]
-- Original module Submission.Q64SignedBill
-- [Q64Invoice.lean:1604, before namespace Pro9.B10.Q64]
-- import Submission.Q64SignedNode
-- [Q64Invoice.lean:1605, before namespace Pro9.B10.Q64]
-- import Submission.Q64SignedMargin
-- [Q64Invoice.lean:1607, before namespace Pro9.B10.Q64]
/-! Explicit signed-node invoice using the actual 16-group body. The
linear header and every repeated child are included. All unspecified
constants are fixed outside the positive tail. -/
-- [Q64Invoice.lean:1616, before def pencilBill]
/- /-- The smaller second pencil uses width f/2 and prefix slots(a).
Its own packed Walsh columns occupy slots(inner a)·(f/2) actual bits. -/ -/
-- [Q64Invoice.lean:1682, before section]
-- Original module Submission.Q64Space
-- [Q64Invoice.lean:1684, before namespace Pro9.B10.Q64]
-- import Submission.Q64Geometry
-- [Q64Invoice.lean:1686, before namespace Pro9.B10.Q64]
/-! Actual room for the small word and mask producers. The rank,
doubled private width, board capacity and spectator count refer to
the same schedule as the pointwise selector inequality. -/
-- [Q64Invoice.lean:1770, before section]
-- Original module Submission.Q64Requests
-- [Q64Invoice.lean:1772, before namespace Pro9.B10.Q64]
-- import Submission.Q64Port
-- [Q64Invoice.lean:1773, before namespace Pro9.B10.Q64]
-- import Submission.Q64Space
-- [Q64Invoice.lean:1774, before namespace Pro9.B10.Q64]
-- import Submission.Q64SignedBill
-- [Q64Invoice.lean:1775, before namespace Pro9.B10.Q64]
-- import Submission.SparseAssembly
-- [Q64Invoice.lean:1777, before namespace Pro9.B10.Q64]
/-! Actual multisets of pair-header jobs. Membership grants access
to a job at any input line, while its coefficient in the multiset
pays for every occurrence. The short-panel correction is not rounded
up to a whole Walsh call. -/
-- [Q64Invoice.lean:1926, before section]
-- Original module Submission.Q64Counts
-- [Q64Invoice.lean:1928, before namespace Pro9.B10.Q64]
-- import Submission.Q64Requests
-- [Q64Invoice.lean:1930, before namespace Pro9.B10.Q64]
/-! The small header adapter is charged on every occurrence. Its
ordinary work is at most 138 times the local allowance, regardless
of the child price function, which may be identically zero. -/
-- [Q64Invoice.lean:2037, before section]
-- Original module Submission.Q64WalshMargin
-- [Q64Invoice.lean:2039, before namespace Pro9.B10.Q64]
-- import Submission.Q64SignedMargin
-- [Q64Invoice.lean:2041, before namespace Pro9.B10.Q64]
/-! The Walsh branch uses rank y−40D. Its repaired short-panel
recurrence pays one quarter of a dense visit and one full visit on
the leftover bits. The price of either type of pencil child contracts
by any fixed constant, including the predictor multiplicity. -/
-- [Q64Invoice.lean:2154, before section]
-- Original module Submission.Q64Invoice
-- [Q64Invoice.lean:2156, before namespace Pro9.B10.Q64]
-- import Submission.Q64Counts
-- [Q64Invoice.lean:2157, before namespace Pro9.B10.Q64]
-- import Submission.Q64WalshMargin
-- [Q64Invoice.lean:2159, before namespace Pro9.B10.Q64]
/-! All-height cost splitting. On the tail each full request bill,
local ordinary work, and one return use at most three quarters of
the parent potential. Both multiplicity and setup degree are fixed
before the common tail is chosen. -/

-- ===== Submission/RAM.lean (15 comments) =====
-- [RAM.lean:12, before namespace PowerSaving]
/-!
# Exact scalar and index RAM used for the algorithm

Finite, first-order, expression/program syntax. Arrays below are random-access arrays of
registers (an array-valued register holds its address). An expression building an array uses
a fresh array; `sow` builds by a loop of writes instead of a loop supplying consecutive
entries. Programs have their usual sequential stack evaluation. Evaluation here records work
(including stack, index and array work), the high water mark on produced/logically looped-over
integer values (addresses *within* arrays are integers too), the value, and the side condition
required along the executed path (in particular no division by zero). The charged units of
work are constant time; as usual constant rescalings between ways to charge a fixed number
of scalar or address operations are immaterial.

Enough address bits must be provided BOTH for the integer high water mark (and inputs), AND
for the work bound together with input size, as will be required in the theorem. Indeed we
use the particularly simple RAM convention where temporaries aren't reused: one work unit can
leave at most a constant number of cells (stack, pairs or array cells); whenever many array
entries are made their number is charged. So a constant number of words of those sizes also
suffices for arena addresses. Nothing charges constant work for changing an already published
array to a different array as a whole. Register and stack layouts, and the convention whether
registers hold pairs or addresses of pairs, only have constant factors (the program is fixed).

Scalar and data field registers are separated. Tests and loop/request sizes are on nonnegative
integer registers. There is no instruction for an arbitrary complex constant. A supplied
specified root will be an input. Divisions are on prepared scalars; valid runs require every
such denominator nonzero; the side condition is *not* a test performed by the algorithm.
The Bool mode on the syntax allows or prohibits general products (two-input convolution
versus the transform); even when allowed we use separate register kinds before and after
the bilinear products.

Definitions are mathematical operation-count semantics, not a model of running Lean code.
E.g. a function on Fin n represents the n cells of a random-access array, not a function
closure at runtime.
-/
-- [RAM.lean:53, before structure Tape]
/- /-- Register arrays. -/ -/
-- [RAM.lean:62, before def tab]
/- /-- Materialized array. -/ -/
-- [RAM.lean:65, before def look]
/- /-- Read with fixed out of bounds default. -/ -/
-- [RAM.lean:69, before def set]
/- /-- Semantics of a write into fresh storage; out-of-range writes are ignored. Only used
  during construction, never a whole-tape functional update instruction. -/ -/
-- [RAM.lean:113, before structure Bill]
/- /-- One basic work unit below pays for O(1) primitive RAM operations; includes loop and
  stack overhead. `peak` tracks produced/needed integer quantities beyond inputs
  (total allocation for stack and array bases is covered separately by work). -/ -/
-- [RAM.lean:124, before def pay]
/- /-- Charge some work and optionally a new word bound. -/ -/
-- [RAM.lean:128, before def pass]
/- /-- Both computations are evaluated. -/ -/
-- [RAM.lean:136, before def steps]
/- /-- Execute f 0 through f (n-1), iterating an accumulator. -/ -/
-- [RAM.lean:141, before def sow]
/- /-- Build Tape len by count writes (initialized with a blank z). -/ -/
-- [RAM.lean:146, before def tab]
/- /-- Build Tape len. As for sow we can first allocate then perform writes. -/ -/
-- [RAM.lean:153, before inductive Atom]
-- truncated subtraction; compare returns 1 or 0
-- [RAM.lean:176, before def Atom.run]
-- includes usual guard (returns zero)
-- [RAM.lean:177, before def Atom.run]
-- like Lean: returns i if j=0
-- [RAM.lean:198, before inductive Code]
/- /-- `call` is internal for bounded recursion; a program has Port = none. `loop`, `tab`
  and `sow` retain the input to access parameters in the body. `descend` sets up bounded
  recursion, reading fuel and initial argument. -/ -/

-- ===== Submission/SparseWalsh.lean (155 comments) =====
-- [SparseWalsh.lean:6, before section]
-- Original module Submission.CliffordMoves
-- [SparseWalsh.lean:8, before namespace Pro8.CliffordCNOT]
-- import Submission.CliffordCNOT
-- [SparseWalsh.lean:9, before namespace Pro8.CliffordCNOT]
-- import Submission.AdjacencyDirect
-- [SparseWalsh.lean:10, before namespace Pro8.CliffordCNOT]
-- import Submission.EngineMoves
-- [SparseWalsh.lean:12, before namespace Pro8.CliffordCNOT]
/-! The CNOT map is a lookup in the existing paid XOR table.
Both registers are real data coordinates. No fresh input cells are assumed. -/
-- [SparseWalsh.lean:38, before section]
-- Original module Submission.CliffordPaid
-- [SparseWalsh.lean:40, before namespace Pro8.CliffordCNOT]
-- import Submission.CliffordMoves
-- [SparseWalsh.lean:42, before namespace Pro8.CliffordCNOT]
/-! Signed-to-ordinary reduction with all four batches charged on their
actual row operands. The same proofs cover an open signed port and any
installed signed solver, including the unconditional direct base. -/
-- [SparseWalsh.lean:58, before def Signed]
/- /-- One uniform code over every input line. Its additive overhead pays
for invoking the port and leaves the actual fee unscaled. -/ -/
-- [SparseWalsh.lean:77, before section]
-- Original module Submission.CliffordHalves
-- [SparseWalsh.lean:79, before namespace Pro8.CliffordCNOT]
-- import Submission.CliffordPaid
-- [SparseWalsh.lean:81, before namespace Pro8.CliffordCNOT]
/-! Use both assignments of the two actual registers. For an odd height
the unpaired leading bit costs one lookup on the original source. -/
-- [SparseWalsh.lean:132, before section]
-- Original module Submission.SlabLayout
-- [SparseWalsh.lean:134, before namespace Pro8.Slab]
-- import Submission.CliffordHalves
-- [SparseWalsh.lean:135, before namespace Pro8.Slab]
-- import Submission.JordanWigner
-- [SparseWalsh.lean:137, before namespace Pro8.Slab]
/-! A real tag register at any packed offset. Lower spectators are
preserved by the operation, as are all higher spectator assignments.
Both the gather and the return address are constant-word formulas. -/
-- [SparseWalsh.lean:221, before section]
-- Original module Submission.OrbitFrame
-- [SparseWalsh.lean:223, before namespace Pro8.Orbit]
-- import Submission.OrbitWord
-- [SparseWalsh.lean:224, before namespace Pro8.Orbit]
-- import Submission.SlabLayout
-- [SparseWalsh.lean:226, before namespace Pro8.Orbit]
/-! A physical orbit is reconstructed from true pivots and involutions.
No clean subspace or inverse address table is assumed. A forward table
suffices because the section products are injective. -/
-- [SparseWalsh.lean:321, before section]
-- Original module Submission.OrbitBasis
-- [SparseWalsh.lean:323, before namespace Pro8.Orbit]
-- import Submission.OrbitFrame
-- [SparseWalsh.lean:324, before namespace Pro8.Orbit]
-- import Submission.ChargedChart
-- [SparseWalsh.lean:326, before namespace Pro8.Orbit]
/-! Basis conjugation on the entire physical cube. The independent pivot
assignment gives a permutation. Direction weights may depend on any
spectators fixed by the physical generators. -/
-- [SparseWalsh.lean:435, before section]
-- Original module Submission.OrbitDoubling
-- [SparseWalsh.lean:437, before namespace Pro8.Orbit]
-- import Submission.OrbitBasis
-- [SparseWalsh.lean:439, before namespace Pro8.Orbit]
/-! Linear construction of signed orbit charts. An upper-half address
is obtained by one forward step at the old address. The running parity
compensates for putting the new generator on the other side of the word. -/
-- [SparseWalsh.lean:523, before section]
-- Original module Submission.OrbitTable
-- [SparseWalsh.lean:525, before namespace Pro8.Orbit]
-- import Submission.OrbitDoubling
-- [SparseWalsh.lean:527, before namespace Pro8.Orbit]
/-! The local primitive is one fixed RAM program at bounded cost for all
directions and all physical addresses. Doubling calls it once on each
upper cell, and constructs the full orbit table in geometric work. -/
-- [SparseWalsh.lean:618, before section]
-- Original module Submission.SlabPaid
-- [SparseWalsh.lean:620, before namespace Pro8.Slab]
-- import Submission.SlabLayout
-- [SparseWalsh.lean:621, before namespace Pro8.Slab]
-- import Submission.MixedLiftPaid
-- [SparseWalsh.lean:623, before namespace Pro8.Slab]
/-! One charged call per spectator value for an arbitrary offset slab.
Only the width and offset come from the header. The two strides, row
gathers and full return are charged in ordinary work. -/
-- [SparseWalsh.lean:671, before def Performs]
/- /-- The same executable row port can handle any family of one-line maps. -/ -/
-- [SparseWalsh.lean:754, before section]
-- Original module Submission.SlabSigned
-- [SparseWalsh.lean:756, before namespace Pro8.Slab]
-- import Submission.SlabPaid
-- [SparseWalsh.lean:757, before namespace Pro8.Slab]
-- import Submission.WeightedAdjacencyClosed
-- [SparseWalsh.lean:759, before namespace Pro8.Slab]
/-! Signed adjacency of a packed tag slab. One implementation covers all
payloads, including a slab with zero directions or empty spectator fields.
The ambient input length is read from the original payload tape. -/
-- [SparseWalsh.lean:815, before theorem signed]
/- /-- Slab assignment for any enumeration, including repeated queries at
different nodes. The header supplies only the offset and the width. -/ -/
-- [SparseWalsh.lean:844, before section]
-- Original module Submission.OrbitKernel
-- [SparseWalsh.lean:846, before namespace Pro8.Orbit]
-- import Submission.SlabSigned
-- [SparseWalsh.lean:847, before namespace Pro8.Orbit]
-- import Submission.OrbitTable
-- [SparseWalsh.lean:849, before namespace Pro8.Orbit]
/-! Any signed program on one common port implements the weighted row
kernel. The inlined adapter pays its extra dispatch ticks in the ordinary
account. Each of the four external fees keeps coefficient one. -/
-- [SparseWalsh.lean:904, before section]
-- Original module Submission.OrbitRow
-- [SparseWalsh.lean:906, before namespace Pro8.Orbit]
-- import Submission.OrbitKernel
-- [SparseWalsh.lean:908, before namespace Pro8.Orbit]
/-! A whole orbit of arbitrary complex data. Gain and generator cells
come from a common prepared header. Both the table and the payload are
materialized and charged here. The saved table is reused by the return. -/
-- [SparseWalsh.lean:1004, before section]
-- Original module Submission.OrbitReturn
-- [SparseWalsh.lean:1006, before namespace Pro8.Orbit]
-- import Submission.OrbitRow
-- [SparseWalsh.lean:1008, before namespace Pro8.Orbit]
/-! Return every physical address by a single forward scatter. Only
nonzero chart coefficients are inverted. The payload is never tested. -/
-- [SparseWalsh.lean:1075, before section]
-- Original module Submission.OrbitPacked
-- [SparseWalsh.lean:1077, before namespace Pro8.Orbit]
-- import Submission.OrbitReturn
-- [SparseWalsh.lean:1079, before namespace Pro8.Orbit]
/-! One uniform weighted orbit translator over an arbitrary common port.
All strides, all charts, the four signed calls per row, and the return
scatter are charged. No address tables or initialized pivots are inputs. -/
-- [SparseWalsh.lean:1179, before section]
-- Original module Submission.OrbitExec
-- [SparseWalsh.lean:1181, before namespace Pro8.Orbit]
-- import Submission.OrbitPacked
-- [SparseWalsh.lean:1183, before namespace Pro8.Orbit]
/-! Uniform transfer to the mixed-label selector interface. The upper
price is evaluated at the actual number of directions. Both header
programs are fixed before the quantification over physical payloads. -/
-- [SparseWalsh.lean:1228, before section]
-- Original module Submission.PackedTags
-- [SparseWalsh.lean:1230, before namespace Pro8.PackedTags]
-- import Submission.ChargedTags
-- [SparseWalsh.lean:1231, before namespace Pro8.PackedTags]
-- import Submission.OrbitExec
-- [SparseWalsh.lean:1233, before namespace Pro8.PackedTags]
/-! The concrete tag stack uses the caller's low label bits, a contiguous
array of mixed directions per tag, and arbitrary upper spectators. A
single extra stack is allowed, including above the selector's own depth. -/
-- [SparseWalsh.lean:1243, before def numbering]
/- /-- The mixed index order is the order used in the charged circuit. -/ -/
-- [SparseWalsh.lean:1264, before section]
-- Original module Submission.SpinBlock
-- [SparseWalsh.lean:1266, before namespace Pro8.SpinBlock]
-- import Submission.OrbitExec
-- [SparseWalsh.lean:1268, before namespace Pro8.SpinBlock]
/-! Reverse the orbit reduction for signed adjacency. A physical bit
flip carries its block's local prefix and one additional tag generator.
The true physical bits themselves form an independent pivot word. -/
-- [SparseWalsh.lean:1305, before section]
-- Original module Submission.SpinTools
-- [SparseWalsh.lean:1307, before namespace Pro8.SpinBlock]
-- import Submission.SpinBlock
-- [SparseWalsh.lean:1309, before namespace Pro8.SpinBlock]
/-! A single paid register kit. Its two tables cover every prefix phase
and every power of two through the physical height, including end points. -/
-- [SparseWalsh.lean:1406, before section]
-- Original module Submission.ShearBinary
-- [SparseWalsh.lean:1408, before namespace Pro8.Shear]
-- import Submission.CodedOrbit
-- [SparseWalsh.lean:1409, before namespace Pro8.Shear]
-- import Submission.SpinTools
-- [SparseWalsh.lean:1411, before namespace Pro8.Shear]
/-! The two rails of the directional chart are ordinary packed binary
words. XOR is paid for using the common engine table. The same table
also gives the scalar Walsh character via a prefix sign. -/
-- [SparseWalsh.lean:1455, before section]
-- Original module Submission.ShearWindow
-- [SparseWalsh.lean:1457, before namespace Pro8.Shear]
-- import Submission.ShearBinary
-- [SparseWalsh.lean:1459, before namespace Pro8.Shear]
/-! Packed word windows and their disjointness. A change is an xor in
one window. Its numerical implementation uses only one small xor and
three unchanged fields. -/
-- [SparseWalsh.lean:1523, before section]
-- Original module Submission.BarePencil
-- [SparseWalsh.lean:1525, before namespace Pro8.Bare]
-- import Submission.ShearWindow
-- [SparseWalsh.lean:1527, before namespace Pro8.Bare]
/-! Two private words and no register assumptions.  The involution is
proved on complete infinite lines by the Fourier projections of the
second word.  Every operation preserves the ambient finite window under
the sole stated fit condition. -/
-- [SparseWalsh.lean:1699, before section]
-- Original module Submission.BareWeights
-- [SparseWalsh.lean:1701, before namespace Pro8.Bare]
-- import Submission.BarePencil
-- [SparseWalsh.lean:1702, before namespace Pro8.Bare]
-- import Submission.ChargedChart
-- [SparseWalsh.lean:1704, before namespace Pro8.Bare]
/-! A common private pencil with scalar gains. Physical masks sit in
the top a bits, so every intervening bit remains a free spectator. -/
-- [SparseWalsh.lean:1724, before section]
-- Original module Submission.WalshLineSemantics
-- [SparseWalsh.lean:1726, before section]
-- import Submission.EngineCommon
-- [SparseWalsh.lean:1729, before namespace OAI.PowerSaving.WHT]
/-! Pure ordinary-coordinate Walsh identities. No engine implementation
or recursion driver is copied into this compatibility bridge. -/
-- [SparseWalsh.lean:1735, before def walshLine]
/- /-- The Walsh-Hadamard transform of a line of length `2^k`: `∑ₗ (-1)^{popcount (j ∧ l)} xₗ`. -/ -/
-- [SparseWalsh.lean:1739, before lemma sign_digit]
/- /-- One Walsh sign, digit `t`: `(-1)^{pq} = e_p · C_{pq} · t_q`, with `e = (1-I)·phaseI` and `t = phaseI`. -/ -/
-- [SparseWalsh.lean:1748, before lemma walsh_eq]
/- /-- The Walsh transform is the block ripple between the weight diagonals `digitWeight (1-I) (1+I)` and
`digitWeight 1 I`. -/ -/
-- [SparseWalsh.lean:1761, before section]
-- Original module Submission.SlabWalsh
-- [SparseWalsh.lean:1763, before namespace Pro8.Slab]
-- import Submission.SlabSigned
-- [SparseWalsh.lean:1764, before namespace Pro8.Slab]
-- import Submission.BarePencil
-- [SparseWalsh.lean:1765, before namespace Pro8.Slab]
-- import Submission.WalshLineSemantics
-- [SparseWalsh.lean:1767, before namespace Pro8.Slab]
/-! The uniform line port is used once on each slice. All low and high
spectators remain arbitrary. The same operator is exposed either on
ordinary row coordinates or as a sum over the physical XOR displacement. -/
-- [SparseWalsh.lean:1878, before section]
-- Original module Submission.SparseSpectrum
-- [SparseWalsh.lean:1880, before namespace Pro9.B10.Sparse]
-- import Submission.SlabWalsh
-- [SparseWalsh.lean:1881, before namespace Pro9.B10.Sparse]
-- import Submission.BareWeights
-- [SparseWalsh.lean:1883, before namespace Pro9.B10.Sparse]
/-! One ordinary private Walsh transform diagonalizes the whole weighted
pencil. The weights may depend on every untouched spectator coordinate. -/
-- [SparseWalsh.lean:1982, before section]
-- Original module Submission.SparseSigns
-- [SparseWalsh.lean:1984, before namespace Pro9.B10.Sparse]
-- import Submission.SparseNewton
-- [SparseWalsh.lean:1985, before namespace Pro9.B10.Sparse]
-- import Submission.SparseSpectrum
-- [SparseWalsh.lean:1987, before namespace Pro9.B10.Sparse]
/-! Exact orthogonal sign panel. Every nonzero Walsh frequency is used
once. The product of the row signs is one for the entire allowed range
W=8·2^d, including the smallest panel. -/
-- [SparseWalsh.lean:2098, before section]
-- Original module Submission.SparseMoment
-- [SparseWalsh.lean:2100, before namespace Pro9.B10.Sparse]
-- import Submission.SparseSigns
-- [SparseWalsh.lean:2102, before namespace Pro9.B10.Sparse]
/-! The integer second-moment estimate is uniform in every private sign
pattern. Rows lying outside the Newton roots always fit the expander. -/
-- [SparseWalsh.lean:2196, before section]
-- Original module Submission.SparseProfile
-- [SparseWalsh.lean:2198, before namespace Pro9.B10.Sparse]
-- import Submission.SparseMoment
-- [SparseWalsh.lean:2199, before namespace Pro9.B10.Sparse]
-- import Submission.SparseLedger
-- [SparseWalsh.lean:2201, before namespace Pro9.B10.Sparse]
/-! An explicit support key and safe scalar correction for every private
sign pattern. The masked spectral repair identity has no support premise. -/
-- [SparseWalsh.lean:2284, before section]
-- Original module Submission.SparseQueries
-- [SparseWalsh.lean:2286, before namespace Pro9.B10.Sparse]
-- import Submission.SparseProfile
-- [SparseWalsh.lean:2288, before namespace Pro9.B10.Sparse]
/-! Decide the exceptional rows using word arithmetic only. Complex
payloads are never branched on by the checker. -/
-- [SparseWalsh.lean:2407, before section]
-- Original module Submission.SparseScalars
-- [SparseWalsh.lean:2409, before namespace Pro9.B10.Sparse]
-- import Submission.SparseQueries
-- [SparseWalsh.lean:2411, before namespace Pro9.B10.Sparse]
/-! Compile all support keys and scalar recurrence coefficients in the
same bounded boot program. Inversion on exceptional rows is guarded by
the proven nonvanishing test. -/
-- [SparseWalsh.lean:2518, before section]
-- Original module Submission.SparseCatalog
-- [SparseWalsh.lean:2520, before namespace Pro9.B10.Sparse]
-- import Submission.SparseScalars
-- [SparseWalsh.lean:2522, before namespace Pro9.B10.Sparse]
/-! Joint boot for the graph, all schedules, every correction profile,
and the two-coordinate chirp signs. The runtime header is a pair of
exponents. The volume comparison is independent of all data values. -/
-- [SparseWalsh.lean:2617, before section]
-- Original module Submission.SparsePattern
-- [SparseWalsh.lean:2619, before namespace Pro9.B10.Sparse]
-- import Submission.SparseCatalog
-- [SparseWalsh.lean:2621, before namespace Pro9.B10.Sparse]
/-! Read the private frequency sign pattern with a descending binary
fold. A lamp is a bit from the small table of local f-by-f chirps. -/
-- [SparseWalsh.lean:2682, before section]
-- Original module Submission.SparseSelect
-- [SparseWalsh.lean:2684, before namespace Pro9.B10.Sparse]
-- import Submission.SparsePattern
-- [SparseWalsh.lean:2686, before namespace Pro9.B10.Sparse]
/-! Linear per-frequency profile selection. Only the current binary
stride and the accumulated key are live. No exponentiation is assumed
as a unit-cost word operation. -/
-- [SparseWalsh.lean:2786, before section]
-- Original module Submission.SparseHeader
-- [SparseWalsh.lean:2788, before namespace Pro9.B10.Sparse]
-- import Submission.SparseSelect
-- [SparseWalsh.lean:2790, before namespace Pro9.B10.Sparse]
/-! Full parameter setup. The only inputs are d, f, k from the original
header. All graph tables, scalar profiles, local chirp signs, strides,
and the private-to-profile map are constructed by the paid program. -/
-- [SparseWalsh.lean:2885, before theorem setupWith]
/- /-- Share the charged stock lookup with any additional private table.
The extra construction has one ambient volume available. -/ -/
-- [SparseWalsh.lean:2937, before section]
-- Original module Submission.SparseAssembly
-- [SparseWalsh.lean:2939, before namespace Pro9.B10.Sparse]
-- import Submission.SparseHeader
-- [SparseWalsh.lean:2940, before namespace Pro9.B10.Sparse]
-- import Submission.SparsePredictorPaid
-- [SparseWalsh.lean:2941, before namespace Pro9.B10.Sparse]
-- import Submission.PathOps
-- [SparseWalsh.lean:2943, before namespace Pro9.B10.Sparse]
/-! The full sparse predictor/correction computation on the live parent
port. The only two billed operations supplied by the caller are the
weighted pencil and one ordinary private Walsh row. -/
-- [SparseWalsh.lean:3008, before section]
-- Original module Submission.SparseSpectator
-- [SparseWalsh.lean:3010, before namespace Pro9.B10.Sparse]
-- import Submission.SparseAssembly
-- [SparseWalsh.lean:3012, before namespace Pro9.B10.Sparse]
/-! Identify the actual row and column transforms on the packed physical
grid. All spectators and every high row participate, with no clean slice. -/
-- [SparseWalsh.lean:3116, before section]
-- Original module Submission.SparseJoint
-- [SparseWalsh.lean:3118, before namespace Pro9.B10.Sparse]
-- import Submission.SparseSpectator
-- [SparseWalsh.lean:3120, before namespace Pro9.B10.Sparse]
/-! The actual corrected Newton operator is diagonal in the private
Walsh basis. Every high row and every spectator has the same target
sign. The proof uses only the exact size relation for this layout. -/
-- [SparseWalsh.lean:3241, before section]
-- Original module Submission.SparseRails
-- [SparseWalsh.lean:3243, before namespace Pro9.B10.Sparse.Rails]
-- import Submission.SparseJoint
-- [SparseWalsh.lean:3245, before namespace Pro9.B10.Sparse.Rails]
/-! The m adjacent f-bit pairs use the quadratic phase given by their
low/high dot products. Its polarization is precisely the Walsh character
after exchanging the two rails of every pair. -/
-- [SparseWalsh.lean:3387, before section]
-- Original module Submission.SparseGauss
-- [SparseWalsh.lean:3389, before namespace Pro9.B10.Sparse.Rails]
-- import Submission.SparseRails
-- [SparseWalsh.lean:3391, before namespace Pro9.B10.Sparse.Rails]
/-! The finite chirp sum determines its own normalization. Polarization
and Walsh orthogonality prove the square of that scalar without taking
a square root or introducing a sign convention. -/
-- [SparseWalsh.lean:3469, before section]
-- Original module Submission.SparseReduction
-- [SparseWalsh.lean:3471, before namespace Pro9.B10.Sparse]
-- import Submission.SparseGauss
-- [SparseWalsh.lean:3473, before namespace Pro9.B10.Sparse]
/-! Convert the proven sparse joint operator into the ordinary private
Walsh block, with all high coordinates untouched. -/
-- [SparseWalsh.lean:3584, before section]
-- Original module Submission.SparseRailTable
-- [SparseWalsh.lean:3586, before namespace Pro9.B10.Sparse]
-- import Submission.SparseReduction
-- [SparseWalsh.lean:3588, before namespace Pro9.B10.Sparse]
/-! Generate all private rail permutations and signs by dynamic
programming. Each round traverses U entries and there are m=W−1 rounds.
Thus the entire table costs only one ambient volume. -/
-- [SparseWalsh.lean:3673, before section]
-- Original module Submission.SparseNormal
-- [SparseWalsh.lean:3675, before namespace Pro9.B10.Sparse]
-- import Submission.SparseRailTable
-- [SparseWalsh.lean:3677, before namespace Pro9.B10.Sparse]
/-! The chirp normalizer is computed as the sum of a paid table of
signs. Only two ordinary array traversals remain around the joint call. -/
-- [SparseWalsh.lean:3778, before section]
-- Original module Submission.SparseWalsh
-- [SparseWalsh.lean:3780, before namespace Pro9.B10.Sparse]
-- import Submission.SparseNormal
-- [SparseWalsh.lean:3782, before namespace Pro9.B10.Sparse]
/-! The plain low Walsh block as a uniform mixed-bank program. The
preparation computes the auxiliary rail table together with all sparse
repair data. The two extra volume traversals are ordinary work. -/

-- ===== Submission/SpinPlan.lean (112 comments) =====
-- [SpinPlan.lean:6, before section]
-- Original module Submission.BareChart
-- [SpinPlan.lean:8, before namespace Pro8.Bare]
-- import Submission.SlabWalsh
-- [SpinPlan.lean:10, before namespace Pro8.Bare]
/-! The physical two-word chirp costs two one-word transforms. This
same calculation moves the transform from the private axis to the
auxiliary axis for a star or a difference direction. -/
-- [SpinPlan.lean:76, before def edge]
/- /-- A direction with two different auxiliary words a,b. In the
private-Y Fourier chart it is a permutation of physical addresses. -/ -/
-- [SpinPlan.lean:144, before section]
-- Original module Submission.ShearAccess
-- [SpinPlan.lean:146, before namespace Pro8.Shear]
-- import Submission.ShearBinary
-- [SpinPlan.lean:148, before namespace Pro8.Shear]
/-! A common kit for every orientation, slot and query. It is made
from the physical height and the rail width alone. Trailing spectators
are allowed. Its two geometric preparations cost linear ambient work. -/
-- [SpinPlan.lean:216, before section]
-- Original module Submission.BareScatter
-- [SpinPlan.lean:218, before namespace Pro8.Bare]
-- import Submission.BareChart
-- [SpinPlan.lean:219, before namespace Pro8.Bare]
-- import Submission.ShearLookup
-- [SpinPlan.lean:221, before namespace Pro8.Bare]
/-! A physical monomial at every address, with parameter-only lookup
data and arbitrary spectator values. The two charged effects are
ordinary line passes and the exact occurrences of any supplied child. -/
-- [SpinPlan.lean:330, before section]
-- Original module Submission.BareActions
-- [SpinPlan.lean:332, before namespace Pro8.Bare]
-- import Submission.BareScatter
-- [SpinPlan.lean:334, before namespace Pro8.Bare]
/-! Two paid recursive row transforms at height f suffice both for
a private chirp and for an auxiliary chart. All setup, signs, and
ambient address computations are included in the ordinary profile. -/
-- [SpinPlan.lean:383, before section]
-- Original module Submission.OrbitReversePaid
-- [SpinPlan.lean:385, before namespace Pro8.Orbit]
-- import Submission.OrbitReverseMoves
-- [SpinPlan.lean:387, before namespace Pro8.Orbit]
/-! Paid reverse direction. One application of the physical Clifford
sum, on an arbitrary dirty input, realizes a signed call on the low
register for every assignment of the true spectators simultaneously. -/
-- [SpinPlan.lean:409, before section]
-- Original module Submission.SpinInstall
-- [SpinPlan.lean:411, before namespace Pro8]
-- import Submission.PathOps
-- [SpinPlan.lean:412, before namespace Pro8]
-- import Submission.SpinTools
-- [SpinPlan.lean:413, before namespace Pro8]
-- import Submission.OrbitReversePaid
-- [SpinPlan.lean:415, before namespace Pro8]
/-! One actual local block sum implements signed adjacency of all md
physical directions on arbitrary assignments of the m tag bits. No
prepared chart or table is an external input. -/
-- [SpinPlan.lean:441, before section]
-- Original module Submission.SpinSegment
-- [SpinPlan.lean:443, before namespace Pro8.SpinBlock]
-- import Submission.SpinInstall
-- [SpinPlan.lean:445, before namespace Pro8.SpinBlock]
/-! Rotate a group into the low pivot word. A single diagonal
conjugation subtracts the unused suffix of a short group, preserving
every spectator. Empty groups need no special scalar branch. -/
-- [SpinPlan.lean:517, before section]
-- Original module Submission.SpinSegmentMoves
-- [SpinPlan.lean:519, before namespace Pro8.SpinBlock]
-- import Submission.SpinSegment
-- [SpinPlan.lean:521, before namespace Pro8.SpinBlock]
/-! Ordinary actions for one group. Construct both callback inputs by
reading the current tape at the inverse rotation. Finish with one
forward read per return and carry the previous groups into the result. -/
-- [SpinPlan.lean:600, before section]
-- Original module Submission.SpinSegmentPaid
-- [SpinPlan.lean:602, before namespace Pro8.SpinBlock]
-- import Submission.SpinSegmentMoves
-- [SpinPlan.lean:604, before namespace Pro8.SpinBlock]
/-! Two real uses of the physical solver per rotated group. The same
program handles full, partially populated, and empty groups. -/
-- [SpinPlan.lean:673, before section]
-- Original module Submission.SpinCoverage
-- [SpinPlan.lean:675, before namespace Pro8.SpinBlock]
-- import Submission.SpinSegmentPaid
-- [SpinPlan.lean:677, before namespace Pro8.SpinBlock]
/-! Fixed program before the height or payload. Each group uses exactly
two paid physical occurrences. A single prefix-sign table serves every
rotation and every final-group projection. -/
-- [SpinPlan.lean:728, before section]
-- Original module Submission.Register
-- [SpinPlan.lean:730, before namespace Pro8.Register]
-- import Submission.PathForest
-- [SpinPlan.lean:731, before namespace Pro8.Register]
-- import Submission.OrbitReversePaid
-- [SpinPlan.lean:733, before namespace Pro8.Register]
/-! A single paid chart can move the selected fields of every block to
the low register, retaining all spectators. The old and new prefix signs
are paired only on occupied selected bits. -/
-- [SpinPlan.lean:845, before section]
-- Original module Submission.RegisterBits
-- [SpinPlan.lean:847, before namespace Pro8.Register]
-- import Submission.Register
-- [SpinPlan.lean:955, before section]
-- Original module Submission.RegisterSign
-- [SpinPlan.lean:957, before namespace Pro8.Register.Layout]
-- import Submission.RegisterBits
-- [SpinPlan.lean:959, before namespace Pro8.Register.Layout]
/-! Prefix ratios need no inversion table. On a selected flip the
later prefixes change in pairs and their product stays constant. -/
-- [SpinPlan.lean:1070, before section]
-- Original module Submission.BareTable
-- [SpinPlan.lean:1072, before namespace Pro8.Bare]
-- import Submission.JointRate
-- [SpinPlan.lean:1073, before namespace Pro8.Bare]
-- import Submission.ShearWindow
-- [SpinPlan.lean:1075, before namespace Pro8.Bare]
/-! A word computed in time polynomial in the bit height may be used at
every address of a half-width table. Volume, word sizes, and the exact
RAM builder remain separate bounds. -/
-- [SpinPlan.lean:1196, before section]
-- Original module Submission.BareExpand
-- [SpinPlan.lean:1198, before namespace Pro8.Bare]
-- import Submission.BareTable
-- [SpinPlan.lean:1200, before namespace Pro8.Bare]
/-! Reuse a table of all low addresses on every spectator assignment.
The height-dependent polynomial is paid once per short entry. -/
-- [SpinPlan.lean:1261, before section]
-- Original module Submission.PathSpectrum
-- [SpinPlan.lean:1263, before namespace Pro8.Match]
-- import Submission.PathMatching
-- [SpinPlan.lean:1264, before namespace Pro8.Match]
-- import Submission.BarePencil
-- [SpinPlan.lean:1266, before namespace Pro8.Match]
/-! A single global diagonal sign diagonalizes every bare endpoint flip
against the corresponding untagged block chirp. No disjointness within
one block is used here. -/
-- [SpinPlan.lean:1422, before section]
-- Original module Submission.PathMatchBridge
-- [SpinPlan.lean:1424, before namespace Pro8.Match]
-- import Submission.PathSpectrum
-- [SpinPlan.lean:1425, before namespace Pro8.Match]
-- import Submission.PathPencil
-- [SpinPlan.lean:1427, before namespace Pro8.Match]
/-! Weighted signed edge sums on all blocks. Two ordinary sign passes
and the degree-two evaluation around a single untagged pencil suffice.
The degree-zero row D x of that evaluation is used again at the output. -/
-- [SpinPlan.lean:1582, before section]
-- Original module Submission.TreeSamples
-- [SpinPlan.lean:1584, before namespace Pro8.Tree]
-- import Submission.BareExpand
-- [SpinPlan.lean:1585, before namespace Pro8.Tree]
-- import Submission.PathMatchBridge
-- [SpinPlan.lean:1587, before namespace Pro8.Tree]
/-! The signed matching uses the same polynomial-height evaluator on
every short address. All bit counts are computed in the word language.
The chirp and its two one-bit characters use ordinary complex scalars. -/
-- [SpinPlan.lean:1692, before section]
-- Original module Submission.RegisterTable
-- [SpinPlan.lean:1694, before namespace Pro8.Register]
-- import Submission.RegisterSign
-- [SpinPlan.lean:1695, before namespace Pro8.Register]
-- import Submission.TreeSamples
-- [SpinPlan.lean:1697, before namespace Pro8.Register]
/-! The field chart is generated entirely from integer words. Only
the low md bits index the table, independently of the high payload. -/
-- [SpinPlan.lean:1808, before section]
-- Original module Submission.RegisterPaid
-- [SpinPlan.lean:1810, before namespace Pro8.Register]
-- import Submission.RegisterTable
-- [SpinPlan.lean:1811, before namespace Pro8.Register]
-- import Submission.PathOps
-- [SpinPlan.lean:1813, before namespace Pro8.Register]
/-! Shared forward address table. A gather reads from the forward
destination. A scatter writes that destination exactly once, so no
search, inverse table, or clean subspace is a RAM premise. -/
-- [SpinPlan.lean:1915, before section]
-- Original module Submission.PathTree
-- [SpinPlan.lean:1917, before namespace Pro8.Tree]
-- import Submission.PathForest
-- [SpinPlan.lean:1918, before namespace Pro8.Tree]
-- import Submission.PathSlots
-- [SpinPlan.lean:1919, before namespace Pro8.Tree]
-- import Submission.PathMatchBridge
-- [SpinPlan.lean:1921, before namespace Pro8.Tree]
/-! One uniform consecutive slot array covers each matching. The aggregate
has four such operations and the final stage needs only two. The proof
covers the one-level case, including both empty aggregate arrays. -/
-- [SpinPlan.lean:2019, before section]
-- Original module Submission.TreeSlotsPaid
-- [SpinPlan.lean:2021, before namespace Pro8.Tree]
-- import Submission.TreeSamples
-- [SpinPlan.lean:2022, before namespace Pro8.Tree]
-- import Submission.PathSlots
-- [SpinPlan.lean:2024, before namespace Pro8.Tree]
/-! Closed formulas for the matching endpoints. Each slot is decoded
from its integer index. Nothing about the matching is read as advice. -/
-- [SpinPlan.lean:2148, before section]
-- Original module Submission.TreeDiagonals
-- [SpinPlan.lean:2150, before namespace Pro8.Tree]
-- import Submission.TreeSlotsPaid
-- [SpinPlan.lean:2152, before namespace Pro8.Tree]
/-! The three signed matching diagonals from the six ordinary integer
parameters. No edge table is a supplier premise. -/
-- [SpinPlan.lean:2286, before section]
-- Original module Submission.TreePartPaid
-- [SpinPlan.lean:2288, before namespace Pro8.Tree]
-- import Submission.PathPairPaid
-- [SpinPlan.lean:2289, before namespace Pro8.Tree]
-- import Submission.PathTree
-- [SpinPlan.lean:2290, before namespace Pro8.Tree]
-- import Submission.TreeDiagonals
-- [SpinPlan.lean:2292, before namespace Pro8.Tree]
/-! One packed preparation feeds both boundary signs and all three
diagonal applications. Every application of the untagged pencil carries
its original ordinary and external charges. -/
-- [SpinPlan.lean:2387, before section]
-- Original module Submission.TreePaid
-- [SpinPlan.lean:2389, before namespace Pro8.Tree]
-- import Submission.TreePartPaid
-- [SpinPlan.lean:2390, before namespace Pro8.Tree]
-- import Submission.PathScale
-- [SpinPlan.lean:2392, before namespace Pro8.Tree]
/-! The signed forest has a fixed implementation from an untagged
pencil and a signed root source. Every intermediate matching and the
final dyadic normalization are paid at the actual ambient volume. -/
-- [SpinPlan.lean:2462, before section]
-- Original module Submission.TreeRelease
-- [SpinPlan.lean:2464, before namespace Pro8.Tree]
-- import Submission.RegisterPaid
-- [SpinPlan.lean:2465, before namespace Pro8.Tree]
-- import Submission.TreePaid
-- [SpinPlan.lean:2467, before namespace Pro8.Tree]
/-! A block of true signed directions from an untagged pencil and one
smaller signed supplier. The root address chart is prepared once, before
the whole forest loop. No inverse address appears as a runtime input. -/
-- [SpinPlan.lean:2564, before section]
-- Original module Submission.TreeCover
-- [SpinPlan.lean:2566, before namespace Pro8.Tree]
-- import Submission.TreeRelease
-- [SpinPlan.lean:2567, before namespace Pro8.Tree]
-- import Submission.SpinCoverage
-- [SpinPlan.lean:2568, before namespace Pro8.Tree]
-- import Submission.SlabSigned
-- [SpinPlan.lean:2570, before namespace Pro8.Tree]
/-! Grouping and the short final projection. A fixed M bounds the
number of groups. Two calls per group are retained even for a short
or empty final group, and every high assignment is allowed. -/
-- [SpinPlan.lean:2639, before section]
-- Original module Submission.SpinSigned
-- [SpinPlan.lean:2641, before namespace Pro8.SpinBlock]
-- import Submission.SpinCoverage
-- [SpinPlan.lean:2643, before namespace Pro8.SpinBlock]
/-! Every paid family of tagged block sums with constant-factor coverage
provides a paid full signed family. The code is fixed before all sizes
and operands. No scalar, root, kit, or chart is an extra input. -/
-- [SpinPlan.lean:2665, before section]
-- Original module Submission.SpinGeometry
-- [SpinPlan.lean:2667, before namespace Pro8.SpinBlock]
-- import Submission.SpinSigned
-- [SpinPlan.lean:2668, before namespace Pro8.SpinBlock]
-- import Mathlib.Data.Nat.Sqrt
-- [SpinPlan.lean:2670, before namespace Pro8.SpinBlock]
/-! A constant-padded power-of-two layout. The number of genuine
blocks has the list-code form 2^a−1. Four divides each block length. -/
-- [SpinPlan.lean:2676, before def scale]
/- /-- On the positive tail, x is floor(log₂ k) and this is
ceil(sqrt(x ceil(log₂(2+x)))). -/ -/
-- [SpinPlan.lean:2739, before section]
-- Original module Submission.SpinPlan
-- [SpinPlan.lean:2741, before namespace Pro8.SpinBlock]
-- import Submission.SpinGeometry
-- [SpinPlan.lean:2742, before namespace Pro8.SpinBlock]
-- import Submission.PaidTableKernel
-- [SpinPlan.lean:2744, before namespace Pro8.SpinBlock]
/-! The entire layout is computed from the height with the existing
integer square-root loop. Polynomial work in k is linear in tape volume. -/

-- ===== Submission/WeightedAdjacencyClosed.lean (137 comments) =====
-- [WeightedAdjacencyClosed.lean:11, before section]
-- Original module Submission.BatchAble
-- [WeightedAdjacencyClosed.lean:13, before namespace OAI.PowerSaving.GlobalReformulation]
-- import Submission.CostCalculus
-- [WeightedAdjacencyClosed.lean:15, before namespace OAI.PowerSaving.GlobalReformulation]
/-!
CostCalculus lifting of the actual RAM gather/apply/readout program.
The local multiplicative constant is independent of all external prices.
-/
-- [WeightedAdjacencyClosed.lean:57, before section]
-- Original module Submission.Pro8.CubeCommutator
-- [WeightedAdjacencyClosed.lean:59, before namespace Pro8.CubeCommutator]
-- import Mathlib.Algebra.BigOperators.Ring.Finset
-- [WeightedAdjacencyClosed.lean:60, before namespace Pro8.CubeCommutator]
-- import Mathlib.Tactic.Ring
-- [WeightedAdjacencyClosed.lean:62, before namespace Pro8.CubeCommutator]
/-!
# Four calls for every weighted cube adjacency

The double commutator with two diagonal potentials weights each edge by the
product of their differences. On a Boolean cube the ordinary Hamming potential
and a weighted Hamming potential give exactly the requested edge weight.

Weights may vanish and the coefficient ring need not have division. The edge
coefficients may be arbitrary, so the result also covers every signing of the
cube. These are exact operator identities; table preparation and four calls to
the original adjacency still require their own operational invoice.
-/
-- [WeightedAdjacencyClosed.lean:81, before def action]
/- /-- A finite sum of weighted coordinate moves, applied to a complete input. -/ -/
-- [WeightedAdjacencyClosed.lean:86, before theorem double_commutator]
/- /-- Two diagonal commutators require exactly four appearances of the action. -/ -/
-- [WeightedAdjacencyClosed.lean:118, before section]
-- Original module Submission.WeightedAdjacency
-- [WeightedAdjacencyClosed.lean:120, before namespace Pro8.WeightedAdjacency]
-- import Submission.Pro8.CubeCommutator
-- [WeightedAdjacencyClosed.lean:121, before namespace Pro8.WeightedAdjacency]
-- import Submission.PaidTableKernel
-- [WeightedAdjacencyClosed.lean:122, before namespace Pro8.WeightedAdjacency]
-- import Mathlib.Tactic.Ring
-- [WeightedAdjacencyClosed.lean:124, before namespace Pro8.WeightedAdjacency]
/-! Unweighted-to-weighted reduction on complete cube orbits. A double
commutator uses four calls and two additive subset sums. Edge coefficients
may vary at every vertex. Zero and complex weights require no tests. -/
-- [WeightedAdjacencyClosed.lean:164, before def feed]
/- /-- A version with no division in the preparation or in the application. -/ -/
-- [WeightedAdjacencyClosed.lean:178, before theorem four]
/- /-- The four occurrences are Q f, Q(M f), Q(N f) and Q(M N f),
where M is the weighted subset sum and N is the ordinary Hamming count. -/ -/
-- [WeightedAdjacencyClosed.lean:219, before section]
-- Original module Submission.WeightedAdjacencyTable
-- [WeightedAdjacencyClosed.lean:221, before namespace Pro8.WeightedAdjacency]
-- import Submission.WeightedAdjacency
-- [WeightedAdjacencyClosed.lean:223, before namespace Pro8.WeightedAdjacency]
/-! The additive diagonals are built together by geometric doubling.
A stage reads the new direction weight once per visited cell. No variable
weight, inverse table or Hamming-count table is treated as free. -/
-- [WeightedAdjacencyClosed.lean:313, before section]
-- Original module Submission.WeightedAdjacencyPaid
-- [WeightedAdjacencyClosed.lean:315, before namespace Pro8.WeightedAdjacency]
-- import Submission.WeightedAdjacencyTable
-- [WeightedAdjacencyClosed.lean:316, before namespace Pro8.WeightedAdjacency]
-- import Submission.BatchAble
-- [WeightedAdjacencyClosed.lean:318, before namespace Pro8.WeightedAdjacency]
/-! The explicit four-request RAM reduction. The header is retained for
the unweighted implementation, for example a prepared orbit chart. Every
requested array, the response at each actual occurrence, and the dirty
return on the full cube are included in the ledger. -/
-- [WeightedAdjacencyClosed.lean:409, before theorem weighted_paid]
/- /-- Four real calls. The implementation multiplier applies only to the
ordinary profile. The source is returned, and the target starts dirty. -/ -/
-- [WeightedAdjacencyClosed.lean:437, before section]
-- Original module Submission.AdjacencyDirect
-- [WeightedAdjacencyClosed.lean:439, before namespace Pro8.WeightedAdjacency]
-- import Submission.WeightedAdjacencyPaid
-- [WeightedAdjacencyClosed.lean:441, before namespace Pro8.WeightedAdjacency]
/-! Uniform signed and ordinary cube adjacency for the finite base.
This direct scan costs O((r+1) 2^r). Its purpose is to close the
fallback and test the full port without any priced primitive. -/
-- [WeightedAdjacencyClosed.lean:563, before section]
-- Original module Submission.JointSelector
-- [WeightedAdjacencyClosed.lean:565, before namespace Pro8.JointSelector]
-- import Submission.CostCalculus
-- [WeightedAdjacencyClosed.lean:566, before namespace Pro8.JointSelector]
-- import Mathlib.Algebra.Module.LinearMap.End
-- [WeightedAdjacencyClosed.lean:568, before namespace Pro8.JointSelector]
/-! One selector for every pair of query and interpolation node.
The complete payload and the independent tag registers may start dirty.
For commuting slots one split needs four child occurrences. -/
-- [WeightedAdjacencyClosed.lean:578, before structure Chart]
/- /-- Tags for only the available depths are required. No commutation
assumption is made within a slot or between the incoming weights. -/ -/
-- [WeightedAdjacencyClosed.lean:615, before theorem matched_on]
/- /-- Match a projected index against every edge in its fibre. No injectivity
or within-arm commutation is required. Only active edges need witnesses. -/ -/
-- [WeightedAdjacencyClosed.lean:636, before theorem matched]
/- /-- Fresh signed generators filter unequal indices. The second
product is reversed before summing, so no tensor basis is selected. -/ -/
-- [WeightedAdjacencyClosed.lean:653, before section]
-- Original module Submission.JointSelectorAble
-- [WeightedAdjacencyClosed.lean:655, before namespace Pro8.JointSelector]
-- import Submission.JointSelector
-- [WeightedAdjacencyClosed.lean:656, before namespace Pro8.JointSelector]
-- import Mathlib.Algebra.Module.Pi
-- [WeightedAdjacencyClosed.lean:657, before namespace Pro8.JointSelector]
-- import Mathlib.Tactic.Ring
-- [WeightedAdjacencyClosed.lean:659, before namespace Pro8.JointSelector]
/-! Paid anticommutator with caller-specified branches and arbitrary
external port. Each of the four occurrences carries
the full payload, with no clean-coordinate precondition. -/
-- [WeightedAdjacencyClosed.lean:678, before theorem average]
/- /-- Pointwise averaging after the two ordered products. -/ -/
-- [WeightedAdjacencyClosed.lean:725, before theorem anticommutatorAble]
/- /-- Prepared branch headers may have different types. Both implementations
use one ambient port, and each branch has its own ordinary and external ledger. -/ -/
-- [WeightedAdjacencyClosed.lean:756, before section]
-- Original module Submission.RecursionClosure
-- [WeightedAdjacencyClosed.lean:758, before namespace OAI]
-- import Submission.CostCalculus
-- [WeightedAdjacencyClosed.lean:759, before namespace OAI]
-- import Submission.EngineCost
-- [WeightedAdjacencyClosed.lean:762, before namespace OAI]
/-! Generic actual RAM recursion closure, extracted from EngineRecursion.
Notices and credits: notes/legacy-submission-header.txt. -/
-- [WeightedAdjacencyClosed.lean:776, before structure Desc]
/- /-- A handler answers every permitted downward payload. Its price depends
only on the child's form; this does not bound how many calls the body makes. -/ -/
-- [WeightedAdjacencyClosed.lean:793, before theorem closed_of_body]
/- /-- Closing actual ordinary recursion with dynamically chosen child payloads.
The ONE Able body separately charges ordinary work and a finite multiset of
form prices. Its Able witness accounts for the true finite call multiplicity;
permission to call arbitrary allowed payloads is not free oracle work. -/ -/
-- [WeightedAdjacencyClosed.lean:881, before section]
-- Original module Submission.CliffordCNOT
-- [WeightedAdjacencyClosed.lean:883, before namespace Pro8.CliffordCNOT]
-- import Submission.WeightedAdjacency
-- [WeightedAdjacencyClosed.lean:885, before namespace Pro8.CliffordCNOT]
/-! A complete signed cube on a borrowed register controls an ordinary
sum of involutions. All spectator positions carry independent payloads.
The only division is by the literal two. -/
-- [WeightedAdjacencyClosed.lean:941, before section]
-- Original module Submission.JordanWigner
-- [WeightedAdjacencyClosed.lean:943, before namespace Pro8.JordanWigner]
-- import Submission.CliffordCNOT
-- [WeightedAdjacencyClosed.lean:944, before namespace Pro8.JordanWigner]
-- import Submission.JointSelector
-- [WeightedAdjacencyClosed.lean:945, before namespace Pro8.JordanWigner]
-- import Mathlib.Algebra.Module.Pi
-- [WeightedAdjacencyClosed.lean:947, before namespace Pro8.JordanWigner]
/-! Concrete signed tags on disjoint, packed registers of an arbitrary
complex vector. Each tag flips a real bit, including on dirty data. -/
-- [WeightedAdjacencyClosed.lean:1009, before def eval]
/- One index enumeration covers mixed query and interpolation registers. -/
-- [WeightedAdjacencyClosed.lean:1036, before section]
-- Original module Submission.ListCode64
-- [WeightedAdjacencyClosed.lean:1038, before namespace Pro8.ListCode64]
-- import Submission.CostCalculus
-- [WeightedAdjacencyClosed.lean:1039, before namespace Pro8.ListCode64]
-- import Mathlib.Algebra.Order.BigOperators.Group.Finset
-- [WeightedAdjacencyClosed.lean:1041, before namespace Pro8.ListCode64]
/-!
# Deterministic list code for the joint interpolation gather

Words are ordinary unsigned integers in base 64, least significant digit
first. The search keeps the last legal word. A zero search result means
there was no hit, and all positive results are one-based. The same scan
later finds the two largest candidate labels at each output address.
-/
-- [WeightedAdjacencyClosed.lean:1085, before theorem moment]
/- /-- The exact integer moment of the number of matching digits. The
second argument can be an arbitrary RAM word, with high digits ignored. -/ -/
-- [WeightedAdjacencyClosed.lean:1118, before theorem fresh]
/- /-- A deterministic greedy step always has a legal choice. The estimate
is uniform even in the previous table, without any separation premise. -/ -/
-- [WeightedAdjacencyClosed.lean:1245, before section]
-- Original module Submission.ListCodeCandidates
-- [WeightedAdjacencyClosed.lean:1247, before namespace Pro8.ListCode64]
-- import Submission.ListCode64
-- [WeightedAdjacencyClosed.lean:1249, before namespace Pro8.ListCode64]
/-! The two candidate indices and their exact interpretation as
retained row/frequency pairs, including singletons and empty buckets. -/
-- [WeightedAdjacencyClosed.lean:1257, before def row]
/- /-- Public labels run from 1 through m. -/ -/
-- [WeightedAdjacencyClosed.lean:1298, before theorem triple]
/- /-- Integer inclusion-exclusion, without distinctness assumptions. -/ -/
-- [WeightedAdjacencyClosed.lean:1315, before def miss]
/- /-- Zero means the zero-based row is retained. -/ -/
-- [WeightedAdjacencyClosed.lean:1379, before section]
-- Original module Submission.ListCodeDecoder
-- [WeightedAdjacencyClosed.lean:1381, before namespace Pro8.ListCode64]
-- import Submission.ListCodeCandidates
-- [WeightedAdjacencyClosed.lean:1382, before namespace Pro8.ListCode64]
-- import Mathlib.Tactic.FieldSimp
-- [WeightedAdjacencyClosed.lean:1383, before namespace Pro8.ListCode64]
-- import Mathlib.Tactic.Ring
-- [WeightedAdjacencyClosed.lean:1385, before namespace Pro8.ListCode64]
/-! Exact linear two-moment decoding with arbitrary complex payloads.
A missing slot contributes zero in both directions. The adjoint here is
the algebraic transpose and involves no conjugation of the data. -/
-- [WeightedAdjacencyClosed.lean:1448, before def divisor]
/- /-- The harmless value 1 for empty addresses makes the inverse operation
valid even before branching on presence. -/ -/
-- [WeightedAdjacencyClosed.lean:1491, before section]
-- Original module Submission.ListCodeFilter
-- [WeightedAdjacencyClosed.lean:1493, before namespace Pro8.ListCode64]
-- import Submission.ListCodeDecoder
-- [WeightedAdjacencyClosed.lean:1495, before namespace Pro8.ListCode64]
/-! Explicit threshold interpolation for the charged gather. Integer
geometric nodes make the transposed moment problem an ordinary polynomial
evaluation problem. The product recursion is executable using only scalar
addition, subtraction, multiplication and prepared nonzero inverses. -/
-- [WeightedAdjacencyClosed.lean:1606, before theorem threshold]
/- /-- The sum really has l+1 terms. The skipped factor at u makes the
nominal extra coefficient vanish. No inverse matrix is an input. -/ -/
-- [WeightedAdjacencyClosed.lean:1628, before section]
-- Original module Submission.ListCodeRAM
-- [WeightedAdjacencyClosed.lean:1630, before namespace Pro8.ListCode64]
-- import Submission.ListCodeCandidates
-- [WeightedAdjacencyClosed.lean:1632, before namespace Pro8.ListCode64]
/-! Uniform first-order execution of the greedy search and the complete
per-address list scan. All word and loop bounds are polynomial in W.
The procedure takes a single word a, in either multiplication mode. -/
-- [WeightedAdjacencyClosed.lean:1797, before section]
-- Original module Submission.ListCodePrepared
-- [WeightedAdjacencyClosed.lean:1799, before namespace Pro8.ListCode64]
-- import Submission.ListCodeRAM
-- [WeightedAdjacencyClosed.lean:1800, before namespace Pro8.ListCode64]
-- import Submission.ListCodeDecoder
-- [WeightedAdjacencyClosed.lean:1802, before namespace Pro8.ListCode64]
/-! One scalar table for both directions. The table constructor takes
only a and stores the raw code, width, two indices and inverse coefficients.
No zero denominator is used even on empty or singleton buckets. -/
-- [WeightedAdjacencyClosed.lean:1874, before theorem prepare_paid]
/- /-- The executable interface of the producer. Neither an initial code
nor a table nor a source of scalars is an input to this program. -/ -/
-- [WeightedAdjacencyClosed.lean:1895, before section]
-- Original module Submission.ListCodeFilterRAM
-- [WeightedAdjacencyClosed.lean:1897, before namespace Pro8.ListCode64]
-- import Submission.ListCodeFilter
-- [WeightedAdjacencyClosed.lean:1898, before namespace Pro8.ListCode64]
-- import Submission.ListCodePrepared
-- [WeightedAdjacencyClosed.lean:1900, before namespace Pro8.ListCode64]
/-! First-order construction of all L+1 threshold coefficients and nodes.
The scalar loop for powers of two never stores them in word registers. -/
-- [WeightedAdjacencyClosed.lean:1999, before theorem packet_paid]
/- /-- One program, all heights. The input is precisely a. -/ -/
-- [WeightedAdjacencyClosed.lean:2011, before section]
-- Original module Submission.ListCodeJoint
-- [WeightedAdjacencyClosed.lean:2013, before namespace Pro8.ListCode64]
-- import Submission.ListCodeFilterRAM
-- [WeightedAdjacencyClosed.lean:2015, before namespace Pro8.ListCode64]
/-! One joint selector expands a frequency-dependent slot product.
The high-weight terms cancel before the list decoder sees either moment.
The statements concern arbitrary raw payloads, including collisions with
discarded frequencies. No fast physical sum over the labels is assumed. -/
-- [WeightedAdjacencyClosed.lean:2052, before section]
-- Original module Submission.ChargedChart
-- [WeightedAdjacencyClosed.lean:2054, before namespace Pro8.ChargedChart]
-- import Submission.JointSelectorClosed
-- [WeightedAdjacencyClosed.lean:2055, before namespace Pro8.ChargedChart]
-- import Submission.ListCodeJoint
-- [WeightedAdjacencyClosed.lean:2056, before namespace Pro8.ChargedChart]
-- import Submission.JordanWigner
-- [WeightedAdjacencyClosed.lean:2058, before namespace Pro8.ChargedChart]
/-! Coded interpolation selector at all frequencies. Each factor is a
local slot transform followed by its output-dependent interpolation pulse.
The Jordan-Wigner stacks are actual digits above the label word. -/
-- [WeightedAdjacencyClosed.lean:2129, before structure Local]
/- /-- The physical family is independent of the interpolation index.
Far slot transforms commute with one another and preserve the other
slot's output pulse. No condition is imposed at equal slot. -/ -/
-- [WeightedAdjacencyClosed.lean:2155, before section]
-- Original module Submission.ChargedPaid
-- [WeightedAdjacencyClosed.lean:2157, before namespace Pro8.ChargedChart]
-- import Submission.ChargedReturn
-- [WeightedAdjacencyClosed.lean:2159, before namespace Pro8.ChargedChart]
/-! Paid preparation and both physical selector calls. The only remaining
implementation premise is a uniform slot program. In particular the
header contains no user-supplied code, weights or interpolation nodes. -/
-- [WeightedAdjacencyClosed.lean:2227, before section]
-- Original module Submission.CodedWalsh
-- [WeightedAdjacencyClosed.lean:2229, before namespace Pro8.CodedWalsh]
-- import Submission.ChargedPaid
-- [WeightedAdjacencyClosed.lean:2231, before namespace Pro8.CodedWalsh]
/-! A concrete family for the charged selector. Each slot is the
six-bit character table with the query's coded frequency shift. All
physical spectator words are arbitrary and remain unchanged. -/
-- [WeightedAdjacencyClosed.lean:2290, before section]
-- Original module Submission.CodedWalshMoves
-- [WeightedAdjacencyClosed.lean:2292, before namespace Pro8.CodedWalsh]
-- import Submission.CodedWalsh
-- [WeightedAdjacencyClosed.lean:2294, before namespace Pro8.CodedWalsh]
/-! Explicit digital slot executor in the frozen RAM. The finite
fallback computes all 64 signed digit contributions directly. -/
-- [WeightedAdjacencyClosed.lean:2384, before section]
-- Original module Submission.ChargedTags
-- [WeightedAdjacencyClosed.lean:2386, before namespace Pro8.ChargedChart]
-- import Submission.CodedWalshMoves
-- [WeightedAdjacencyClosed.lean:2387, before namespace Pro8.ChargedChart]
-- import Submission.AdjacencyDirect
-- [WeightedAdjacencyClosed.lean:2389, before namespace Pro8.ChargedChart]
/-! Distinct physical stacks for the mixed index. The direct linear
map of each stack is evaluated by a real word loop, including all
prefix parities, the address changes and their bounds. -/
-- [WeightedAdjacencyClosed.lean:2403, before def next]
/- /-- Left action at an output address, in the order the factors are read. -/ -/
-- [WeightedAdjacencyClosed.lean:2437, before section]
-- Original module Submission.CodedWalshFormula
-- [WeightedAdjacencyClosed.lean:2439, before namespace Pro8.CodedWalsh]
-- import Submission.CodedWalshClosed
-- [WeightedAdjacencyClosed.lean:2441, before namespace Pro8.CodedWalsh]
/-! Identification of the direct program with the coded transform,
without an assumed tensor-product expansion. Every retained frequency
of every query is recovered at its actual mixed output address. -/
-- [WeightedAdjacencyClosed.lean:2483, before section]
-- Original module Submission.Pro8.CliffordLift
-- [WeightedAdjacencyClosed.lean:2485, before namespace Pro8.CliffordLift]
-- import Mathlib.Algebra.BigOperators.Ring.Finset
-- [WeightedAdjacencyClosed.lean:2487, before namespace Pro8.CliffordLift]
/-!
# A reusable signed lift

A Clifford family extracts one selected generator by an anticommutator. The
index selection need not be injective. The payload operators only need to
commute with the fresh register. The division-free form is valid in any ring;
when two is invertible, scaling by its inverse gives the usual stripping rule.
-/
-- [WeightedAdjacencyClosed.lean:2520, before theorem strip_sum]
/- /-- A sum of lifted payloads is stripped by two calls to each of the two sums. -/ -/
-- [WeightedAdjacencyClosed.lean:2544, before section]
-- Original module Submission.MixedLifts
-- [WeightedAdjacencyClosed.lean:2546, before namespace Pro8.MixedLifts]
-- import Submission.JordanWigner
-- [WeightedAdjacencyClosed.lean:2547, before namespace Pro8.MixedLifts]
-- import Submission.Pro8.CliffordLift
-- [WeightedAdjacencyClosed.lean:2549, before namespace Pro8.MixedLifts]
/-! Clockless mixed nodes. Query tags distinguish queries, whereas the
larger tags distinguish query-node pairs. The first lift cancels the
possibly nonuniform query parity. The second makes the sign uniformly
negative. Each lift can be removed on arbitrary payloads. -/
-- [WeightedAdjacencyClosed.lean:2599, before section]
-- Original module Submission.OrbitWord
-- [WeightedAdjacencyClosed.lean:2601, before namespace Pro8.Orbit]
-- import Submission.MixedLifts
-- [WeightedAdjacencyClosed.lean:2603, before namespace Pro8.Orbit]
/-! Multiplication in signed orbit coordinates. A pivot word picks a
product of generators in decreasing order. Moving another generator in
from the right crosses exactly the selected lower indices. -/
-- [WeightedAdjacencyClosed.lean:2677, before section]
-- Original module Submission.InlinePort
-- [WeightedAdjacencyClosed.lean:2679, before namespace OAI.PowerSaving.DirectDriver]
-- import Submission.RAM
-- [WeightedAdjacencyClosed.lean:2686, before def inlinePort]
/- /-- Substitute an actual implementation for the free call. Bound descend ports
remain bound. This is a compiler pass on RAM.Code itself. -/ -/
-- [WeightedAdjacencyClosed.lean:2702, before theorem inlinePort_run]
/- /-- Exact Bill equality, including validity and word peaks. -/ -/
-- [WeightedAdjacencyClosed.lean:2717, before section]
-- Original module Submission.WeightedAdjacencyClosed
-- [WeightedAdjacencyClosed.lean:2719, before namespace Pro8.WeightedAdjacency]
-- import Submission.AdjacencyDirect
-- [WeightedAdjacencyClosed.lean:2720, before namespace Pro8.WeightedAdjacency]
-- import Submission.WeightedAdjacencyBatch
-- [WeightedAdjacencyClosed.lean:2721, before namespace Pro8.WeightedAdjacency]
-- import Submission.InlinePort
-- [WeightedAdjacencyClosed.lean:2723, before namespace Pro8.WeightedAdjacency]
/-! The closed reduction instantiates the same four occurrences by a
single fixed unweighted program. The finite direct implementation discharges
the premise unconditionally at its own linear-in-height profile. -/

-- ===== Submission/WorkModulus.lean (85 comments) =====
-- [WorkModulus.lean:13, before section]
-- Original module Submission.DFTIdentities
-- [WorkModulus.lean:15, before section]
-- Algebraic identities behind the transform programs: roots of unity, the DFT and its inverse, cyclic
-- [WorkModulus.lean:16, before section]
-- convolution, the even/odd split, the chirp (Bluestein) reduction, Toeplitz inversion and the
-- [WorkModulus.lean:17, before section]
-- Newton factorization of the root Vandermonde matrix. The proofs are this tree's own (primitive roots come
-- [WorkModulus.lean:18, before section]
-- from Mathlib's `IsPrimitiveRoot`; see texts/credits.lean, item 1).
-- [WorkModulus.lean:19, before section]
-- import Submission.Goal
-- [WorkModulus.lean:20, before section]
-- import Mathlib.Algebra.BigOperators.Field
-- [WorkModulus.lean:21, before section]
-- import Mathlib.Analysis.SpecialFunctions.Pow.Real
-- [WorkModulus.lean:22, before section]
-- import Mathlib.RingTheory.RootsOfUnity.Complex
-- [WorkModulus.lean:32, before abbrev Spectral.PrimRoot]
/- /-- `ζ` has multiplicative order exactly `k`: Mathlib's `IsPrimitiveRoot`, whose API (`pow_eq_one`,
`ne_zero`, `inv`, `pow_of_dvd`, `pow_inj`, ...) the rest of the tree uses through dot notation. -/ -/
-- [WorkModulus.lean:56, before lemma root_factor]
/- /-- powers of `root (m q)` in steps of `q` give `root m`. -/ -/
-- [WorkModulus.lean:65, before lemma power_mod]
/- /-- exponents only matter modulo the order. -/ -/
-- [WorkModulus.lean:81, before lemma char_orth]
/- /-- orthogonality of characters: the `n`-term geometric sum of `u⁻¹ ^ i u ^ k` is `n` on the
diagonal and `0` off it. -/ -/
-- [WorkModulus.lean:97, before lemma freq_inv]
/- /-- the inverse transform (`u⁻¹`, scaled by `1/n`) undoes the forward one on `[0, n)`. -/ -/
-- [WorkModulus.lean:116, before lemma cyc_reindex]
/- /-- for `j < n`, `i ↦ predAt n i j` (subtract `j` modulo `n`) permutes `[0, n)`. -/ -/
-- [WorkModulus.lean:147, before lemma pow_predAt]
/- /-- `u ^ (k i)` splits along `i = predAt n i j + j (mod n)`. -/ -/
-- [WorkModulus.lean:157, before lemma freq_cyclic]
/- /-- convolution theorem: the transform of a cyclic convolution is the pointwise product. -/ -/
-- [WorkModulus.lean:166, before lemma sum_range_pairs]
/- /-- a sum over `[0, 2n)` read in pairs `(2j, 2j+1)`. -/ -/
-- [WorkModulus.lean:191, before lemma freq_eo']
/- /-- upper half of the even/odd split: the twiddle `u ^ (n+i) = - u ^ i`. -/ -/
-- [WorkModulus.lean:216, before def signedRoot]
/- /-- `signedRoot false n = root n`, `signedRoot true n = (root n)⁻¹` (forward and inverse transform). -/ -/
-- [WorkModulus.lean:225, before lemma cyc_formula]
/- /-- cyclic convolution computed through transforms. -/ -/
-- [WorkModulus.lean:233, before lemma range_pad]
/- /-- truncation: a sum of `if i < n then x i else 0` over a longer range. -/ -/
-- [WorkModulus.lean:250, before lemma chirp_pair]
/- /-- the chirp identity `i² + j² - (i-j)² = 2 i j`, read through the cyclic index. -/ -/
-- [WorkModulus.lean:294, before lemma bluestein_freq]
/- /-- Bluestein: a length-`n` transform at `signedRoot ret n` from one cyclic convolution of length `N ≥ 2n`. -/ -/
-- [WorkModulus.lean:339, before section]
-- Original module Submission.EngineMoves
-- [WorkModulus.lean:341, before section]
-- Bit words, role tables and the direct ripple (part 1); letter splittings and the engine's move
-- [WorkModulus.lean:342, before section]
-- language (part 2). Each part has its own notices and credits; see texts/credits.lean.
-- [WorkModulus.lean:343, before section]
-- import Mathlib.Analysis.SpecialFunctions.Pow.Real
-- [WorkModulus.lean:344, before section]
-- import Submission.BinaryLayout
-- [WorkModulus.lean:345, before section]
-- import Submission.CostCalculus
-- [WorkModulus.lean:346, before section]
-- import Submission.DFTIdentities
-- [WorkModulus.lean:347, before section]
-- import Mathlib.LinearAlgebra.Matrix.Kronecker
-- [WorkModulus.lean:348, before section]
-- import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
-- [WorkModulus.lean:352, before section]
-- ===== begin part 1: bit words, role tables, the direct ripple =====
-- [WorkModulus.lean:355, before namespace OAI]
/-! Words of bit vectors and their machine addresses.

A *word* (`Sky α f`) is `f` letters, each letter a vector of `α`-bits; a *role table*
(`Data α ρ f`) holds one amplitude per role and word. A letter matrix `M` acts on a word
amplitude letter by letter (`letterwise`, a monoid map into linear endomorphisms). Addresses: `bits k` numbers `k`-bit vectors in binary,
`gridLayout X r f` numbers a pad of `r` bits together with a word, and `roleLayout` adds the role. -/
-- [WorkModulus.lean:374, before def letterwise]
/- /-- A letter matrix acting on word amplitudes, one copy per letter (the vector is multiplied by
the coordinatewise product `digitProd` of `f` copies), bundled as a monoid map from letter
matrices to linear endomorphisms of the amplitudes. -/ -/
-- [WorkModulus.lean:550, before section]
-- ===== end part 1 =====
-- [WorkModulus.lean:553, before section]
-- ===== begin part 2: letter splittings and engine moves =====
-- [WorkModulus.lean:556, before namespace OAI.PowerSaving]
/-! Letter splittings, the move language of the engine, and moves on role tables in tape form. -/
-- [WorkModulus.lean:564, before lemma envelope_le_of]
/- /-- For an exponent at most `1` the envelope at `k` stays below any `N ≥ k + 1`. -/ -/
-- [WorkModulus.lean:569, before lemma natCeil_le_double]
/- /-- A real number at least `1` has natural ceiling at most twice itself. -/ -/
-- [WorkModulus.lean:582, before abbrev Cleave]
/- /-- A splitting of the `α`-bits into a `β`-part and a `γ`-part, as an additive equivalence. -/ -/
-- [WorkModulus.lean:662, before end]
-- ===== end part 2 =====
-- [WorkModulus.lean:666, before section]
-- Original module Submission.TensorTableInterface
-- [WorkModulus.lean:668, before namespace OAI.PowerSaving.Layout]
-- import Submission.EngineMoves
-- [WorkModulus.lean:670, before namespace OAI.PowerSaving.Layout]
/-! Common finite tensor kernel and typed table-engine interface. This module
has no Reel, block-cover, plan compiler, or recursive-engine compiler import.
The declarations are extracted with their public names for staged replacement
of the old declarations, rather than aliases that preserve the import cycle. -/
-- [WorkModulus.lean:779, before def RateTableEngine]
/- /-- A uniform table engine with a positive per-instance work rate, kept through any readable context. -/ -/
-- [WorkModulus.lean:812, before section]
-- Original module Submission.StrokeKernel
-- [WorkModulus.lean:814, before namespace OAI.PowerSaving.ReelKit]
-- import Submission.TensorTableInterface
-- [WorkModulus.lean:816, before namespace OAI.PowerSaving.ReelKit]
/-! Minimal existing stroke/reel semantics for direct physical producers.
There is no serialized schedule, pair-block geometry, or compiler here. -/
-- [WorkModulus.lean:867, before section]
-- Original module Submission.EngineCommon
-- [WorkModulus.lean:869, before namespace OAI]
-- import Submission.PaidTableKernel
-- [WorkModulus.lean:870, before namespace OAI]
-- import Submission.TensorTableInterface
-- [WorkModulus.lean:871, before namespace OAI]
-- import Submission.EngineCost
-- [WorkModulus.lean:872, before namespace OAI]
-- import Mathlib.Data.Nat.Nth
-- [WorkModulus.lean:873, before namespace OAI]
-- import Mathlib.Logic.Equiv.Fintype
-- [WorkModulus.lean:877, before namespace OAI]
/-! Shared layout, paid table preparation, request data and physical addresses.
There is no SlotEngine structure, placement, role/script compiler or recursive
engine compiler here. Existing declarations retain their public names.
Notices and credits: notes/legacy-submission-header.txt. -/
-- [WorkModulus.lean:927, before def digitWeight]
/- /-- Weight of the number `r` read on its lowest `j` binary digits: each digit `0` contributes `e`,
each digit `1` contributes `o`. -/ -/
-- [WorkModulus.lean:932, before lemma digitWeight_bit]
/- /-- Appending one low binary digit `b` to `q` multiplies the weight by that digit's factor. -/ -/
-- [WorkModulus.lean:944, before theorem weightTable]
/- /-- Tables of a multiplicative digit recursion: if `g i 0 0 = 1` and appending one more low digit
`b` multiplies by a zero-cost factor (`E` for a `0`, `O` for a `1`), the table of `g i (k i)` on
`2^(k i)` entries costs `2^(k i)`. -/ -/
-- [WorkModulus.lean:1012, before section]
-- Original module Submission.ReelKit
-- [WorkModulus.lean:1014, before section]
-- Reels (straight-line in-place programs) and their meaning, axis tensors, block covers, CRT indexing.
-- [WorkModulus.lean:1015, before section]
-- import Submission.StrokeKernel
-- [WorkModulus.lean:1016, before section]
-- import Submission.CostCalculus
-- [WorkModulus.lean:1017, before section]
-- import Submission.DFTIdentities
-- [WorkModulus.lean:1425, before def threeMixReel]
/- /-- Three matched butterflies with their adjacent diagonal scalings combined. -/ -/
-- [WorkModulus.lean:1544, before def precompose]
/- /-- Fold a preceding address/weight operation into the input side of this stroke.
No weight is commuted through a pair mixing operation. -/ -/
-- [WorkModulus.lean:1572, before def absorbFirst]
/- /-- Prepend a plain transformation without adding a beat, provided the body is nonempty. -/ -/
-- [WorkModulus.lean:1606, before structure PackedReel]
/- /-- A reel with every trailing plain instruction retained as one address/weight map.
The body ends immediately after its last genuine pair mix. -/ -/
-- [WorkModulus.lean:1778, before theorem fft_correct]
/- /-- The native packed transform computes the DFT on its active interval. -/ -/
-- [WorkModulus.lean:1820, before theorem fft_beats]
/- /-- One genuine mixing beat per FFT level, plus one terminal plain operation. -/ -/
-- [WorkModulus.lean:1857, before def dualAt]
/- /-- Simultaneously apply the same reel at two disjoint equal-length intervals. -/ -/
-- [WorkModulus.lean:2029, before def cyclicConvReel]
/- /-- The default cyclic convolution keeps the FFT, shear, and inverse FFT boundaries
packed, so only 2*d+3 mixing beats and one final pure stroke are serialized. -/ -/
-- [WorkModulus.lean:2927, before section]
/-! ## Paired forward and inverse Fourier reels -/
-- [WorkModulus.lean:3334, before theorem creates_of_join]
/- /-- A reel creates the Kronecker matrix of `l+1` axes once it does so on every split index
`a·s l + b`. -/ -/
-- [WorkModulus.lean:3356, before section]
/-! ## Padding, grouping, and a synchronized tensor schedule -/
-- [WorkModulus.lean:3420, before theorem paddedMatrices_restrict]
/- /-- Any padded per-axis matrices agreeing on the original square realize the same
tensor map after zero extension and restriction. -/ -/
-- [WorkModulus.lean:3635, before end]
/-! ## Input dependency and Fourier depth bounds -/
-- [WorkModulus.lean:3639, before section]
-- Original module Submission.WorkModulus
-- [WorkModulus.lean:3641, before section]
-- The transform length (odd primes and a power of two), the work modulus, and the programs computing them.
-- [WorkModulus.lean:3642, before section]
-- import Submission.ReelKit
-- [WorkModulus.lean:3643, before section]
-- import Submission.CostCalculus
-- [WorkModulus.lean:4010, before theorem paddedLarge_volume_exp]
/- /-- Padding the odd large axes by `c` multiplies the volume by at most `exp (l·c/B)`, where
`l` is the number of odd axes and `B = axisBudget n` is a lower bound for each of them. -/ -/
-- [WorkModulus.lean:4075, before theorem paddedBatch_volume_exp]
/- /-- The padded batch volume, with the padding factor `exp (15·l/B)` kept explicit
(`l` odd axes, `B = axisBudget n`); `paddedBatch_volume` drops it to `exp 15`. -/ -/
-- [WorkModulus.lean:4276, before lemma sieveAxesWithin]
/- /-- Build the axis tape using the selection word on this very sieve loop. -/ -/


-- ===== Submission/CostCalculus.lean (OpenAI credit notices; file has no run over 10 lines of other sources) =====
-- [Submission/CostCalculus.lean line 23]
-- moved from OAI/Computability/FourierTransform/RAM.lean (OpenAI, Apache-2.0, texts/credits.lean item 1):

-- ===== Submission/DFTPrograms.lean (OpenAI credit notices; file has no run over 10 lines of other sources) =====
-- [Submission/DFTPrograms.lean line 8]
-- ===== moved from OAI/Computability/FourierTransform/Goal.lean: OpenAI's Goal-layer
-- [Submission/DFTPrograms.lean line 9]
-- declarations that the challenge statement does not reach, unchanged under the same full names
-- [Submission/DFTPrograms.lean line 10]
-- (OpenAI, github.com/openai/math, Apache-2.0; see Credits.lean item 1) =====
-- [Submission/DFTPrograms.lean line 66]
/-
Derived from lean/OAI/Computability/FourierTransform/WorkingTransform.lean of github.com/openai/math
(commit fd4aeeb, Apache-2.0), modified for this repository:
  * merged into this file with other modules, imports changed, some declarations renamed, comments removed;
  * OpenAI's fixed exponent `alpha = 1 - 2/10^11` and envelope `hills` are replaced, where they occur, by a
    general exponent with `envelope`, and OpenAI's `hills_program` by the hypothesis `hE : RippleEngine z`
    (TensorTableInterface.lean; instances `RouteB.rippleEngine_of_templates'` at every exponent above `RouteB.templateWall = 1/2`);
  * `decimalExponent`, `decimalTime`, `TimeBounds`, `DFTGoal`, `ConvGoal` are not used (deleted, see Goal.lean): the
    theorems of this file state their bounds directly (`=O[atTop]` at exponent `1 - s`, and `paperTime`);
  * proofs changed to match.
-/
-- [Submission/DFTPrograms.lean line 257]
/-
Derived from lean/OAI/Computability/FourierTransform/WorkingPreparation.lean of github.com/openai/math
(commit fd4aeeb, Apache-2.0), modified for this repository:
  * merged into this file with other modules, imports changed, some declarations renamed, comments removed;
  * OpenAI's fixed exponent `alpha = 1 - 2/10^11` and envelope `hills` are replaced, where they occur, by a
    general exponent with `envelope`, and OpenAI's `hills_program` by the hypothesis `hE : RippleEngine z`
    (TensorTableInterface.lean; instances `RouteB.rippleEngine_of_templates'` at every exponent above `RouteB.templateWall = 1/2`);
  * `decimalExponent`, `decimalTime`, `TimeBounds`, `DFTGoal`, `ConvGoal` are not used (deleted, see Goal.lean): the
    theorems of this file state their bounds directly (`=O[atTop]` at exponent `1 - s`, and `paperTime`);
  * proofs changed to match.
-/
