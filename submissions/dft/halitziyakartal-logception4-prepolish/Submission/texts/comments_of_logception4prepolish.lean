-- written with help of ai↓
-- Logception4 · Exact discrete Fourier transform
-- The 42 numbered sources and Submission.lean keep their original line numbers.
-- Each note gives its location and the next line of code. The outer block around
-- each docstring keeps it independent of the declaration it originally described.

-- ===== Submission/HalitZiyaKARTAL_01_RecordsAndSignedGraphs.lean (78 comments) =====

-- [L2, next L5  section]
/-
/-! # 01 · Records and signed graphs -/
-/

-- [L4, next L5  section]
/-
/-! ## Proof01 -/
-/

-- [L6, next L12  namespace Port]
/-
/-!
Finite branching semantics of the record plan in Appendix B.  Only Lean Init.
All fields are extensional functions. Finite tables are accessed only in range.
The handler consumes a whole finite block. No linearity or algebraic assumptions
are necessary to establish the copying and indexing theorems.
-/
-/

-- [L14, next L14  abbrev Bank (A : Type) := Nat → Nat → Nat → A]
-- h d β

-- [L91, next L92  def flat (D B h d β : Nat) := (h*D + d)*B + β]
/- A finite block location, independent of the ordering of h and d. -/

-- [L281, next L283  def total : Nat → (Nat → Nat) → Nat]
/- A finite prefix sum. The exact number of traversed edges in the nested
block and offset loops follows by partitioning twice. -/

-- [L371, next L372  abbrev Packed (A : Type) := Nat → Nat → A]
/- A read of a physically grouped handle using only its own shape. -/

-- [L496, next L497  def copies (p a₀ L : Nat) (rs : List (Row A)) (s : Shape) : List (Row A) :=]
/- A concrete entry point for copies with a chosen local output. -/

-- [L553, next L555  example (u β j : Nat) (hu : u < 6) (hb : β < 48) (hj : j < 16) :]
/- A non-binary rank. Each four-bit child block stays within one of six
copies, even when a copy has three child blocks. -/

-- [L783, next L785  namespace Window]
/- The paired XOR kernel of §1, defined here from its two finite sums.
   Only the record module and Init are needed. -/

-- [L806, next L807  def kernel (half : K) (w : Nat) (x : Nat → K) (t : Nat) : K :=]
/-
/-- half is a scalar parameter. The locality proof holds for every normalization. -/
-/

-- [L890, next L892  theorem root {x : Store K} {z : Bank K} (eq : x 0 = z)]
/-
/-- A local program is insensitive to every unbound input, including
    arbitrary nonzero contents at the future handle positions. -/
-/

-- [L1066, next L1067  section]
/-
/-! ## Proof02 -/
-/

-- [L1068, next L1069  namespace Graph]
/- Additive endomorphisms with the rightmost factor acting first. -/

-- [L1168, next L1169  namespace OccupiedCube.Parity]
/- Parity -/

-- [L1190, next L1191  def shift (a : Nat → Nat → Int) (l r : Nat) : Int :=]
/-
/-- The actual two predecessor reads with zero outside the first quadrant. -/
-/

-- [L1232, next L1233  abbrev Word := Nat → Bool]
/-
/-! Concrete helper words, and an entrywise argument on all their neighbors. -/
-/

-- [L1277, next L1278  namespace OccupiedCube.Geometry]
/- CubeGeometry -/

-- [L1390, next L1391  namespace OccupiedCube.Geometry]
/- CubeNames -/

-- [L1511, next L1512  namespace OccupiedCube.Triangle]
/- Triangle -/

-- [L1529, next L1530  def inputs (B X : R) : Nat → R]
/-
/-- Forward power handles x₀ through x_d. -/
-/

-- [L1556, next L1557  def descend (d : Nat) (a : Nat → Nat → Int) (B V X : R) : Nat → R]
/-
/-- Step k computes y_{d-k}. Starting directly at row d omits the zero input call. -/
-/

-- [L1588, next L1592  namespace OccupiedCube.Triangle]
/- CubeTriangle -/

-- [L1590, next L1592  namespace OccupiedCube.Triangle]
/-
/-! Appendix A.1.2. Transport both predecessor reads in the triangular sum.
    A zero border permits padding the two-level correction. -/
-/

-- [L1729, next L1730  namespace OccupiedCube.Rotation]
/- CubeToggle -/

-- [L1746, next L1747  def F (Z X : Nat → R) (W : R) : List Nat → Nat → R]
/-
/-- Coefficients of the ordered product of Z + t X, with W on the right. -/
-/

-- [L1892, next L1893  namespace OccupiedCube.Selectors]
/- CubeSelectors -/

-- [L1899, next L1900  def shared (A B x : R) :=]
/-
/-- A shared intermediate "a" is used both in the second term and the last. -/
-/

-- [L1962, next L1963  theorem discard (A P T : R) (ha : P*A = A*P) (ht : P*T = T*P) :]
/-
/-- Pure flips and rows invisible to the toggle disappear from both positions. -/
-/

-- [L2001, next L2002  namespace OccupiedCube.Rows]
/- CubeRows -/

-- [L2207, next L2213  namespace OccupiedCube]
/- Cube -/

-- [L2209, next L2213  namespace OccupiedCube]
/-
/-!
Appendix A.2.4. An elementary bound for the six-way quotient and an executable
chart for every m = k+1 ≥ 2. No restriction to powers of two is needed.
-/
-/

-- [L2254, next L2255  def spread (k : Nat) : Nat → Nat → Nat → Chart]
/-
/-- Low digit first. The tail of the recursion stores the residual quotient. -/
-/

-- [L2261, next L2262  def foldBack (k y : Nat) : List Cell → Nat × Nat]
/-
/-- The tail is decoded first, as required by the reverse traversal. -/
-/

-- [L2293, next L2294  def put (t : Nat) : Nat → List Cell → List Cell]
/-
/-- Insert the zero at the chosen position. -/
-/

-- [L2299, next L2300  def pull : List Cell → Option (Nat × Nat × List Cell)]
/-
/-- Pull out the first zero. A later validity check also rejects multiple zeros. -/
-/

-- [L2343, next L2344  def Within (k : Nat) (p : Chart) : Prop :=]
/-
/-- Physical validity of the ambient chart. Multiple zeros are excluded by decode. -/
-/

-- [L2352, next L2353  def decode (k : Nat) (p : Chart) : Option (Nat × Nat) := do]
/-
/-- Filtering by the round trip also rejects any malformed external chart. -/
-/

-- [L2417, next L2423  namespace OccupiedCube.Collector]
/- Collector -/

-- [L2419, next L2423  namespace OccupiedCube.Collector]
/-
/-!
A.2.4. The two signed images and all ordered paths of the same-copy bracket.
The coefficients below are multiplied by four to work in any additive group.
-/
-/

-- [L2581, next L2583  def mask (x : XBank) (j : Nat) : Nat → Nat]
/-
/-! Conjugating the binary auxiliary cube really performs pulse at its slot. -/
-/

-- [L2610, next L2612  theorem conjugate (p : Chart) (x : XBank) (k i b j : Nat) (hi : i < p.1.length)]
/-
/-- On every slot j, before and after flipping x_{ib}, conjugation gives the
same slot as the chart edit used in the path expansion. -/
-/

-- [L2622, next L2623  theorem stays_in_range (p : Chart) (x : XBank) (k d i b j : Nat)]
/-
/-- All intermediate XORs stay inside the chart when the radix is dyadic. -/
-/

-- [L2635, next L2637  namespace OccupiedCube.Rows]
/- CubeEnd -/

-- [L2820, next L2821  namespace OccupiedCube.Rows]
/- CubeConjugate -/

-- [L3004, next L3006  namespace OccupiedCube.Outer]
/- CubeOuter -/

-- [L3054, next L3057  namespace OccupiedCube.Physical]
/- CubePhysical -/

-- [L3056, next L3057  namespace OccupiedCube.Physical]
/-
/-! Local Pauli relations and both period-four signs on actual helper words. -/
-/

-- [L3227, next L3228  namespace OccupiedCube.Rows]
/- CubeBatch -/

-- [L3350, next L3351  namespace OccupiedCube.Copies]
/- CubeCopies -/

-- [L3596, next L3597  namespace OccupiedCube.Copies]
/- CubeFirst -/

-- [L3711, next L3713  def single (a : Bank K) : Prop :=]
/-
/-- A signed pullback has one source and one scalar per output, including
    a product over all copies. -/
-/

-- [L3745, next L3746  namespace OccupiedCube.Copies]
/- CubeGlobal -/

-- [L3933, next L3936  namespace OccupiedCube.Price]
/- CubePrice -/

-- [L3935, next L3936  namespace OccupiedCube.Price]
/-
/-! Arithmetic of the embedded recursions and both root halves. -/
-/

-- [L4056, next L4058  def price (over n : Nat) : Nat :=]
/-
/-- Price in scans. "over" includes the entire node's local work, taking
    account of the six-way expansion. Every child uses the same price function. -/
-/

-- [L4106, next L4107  namespace OccupiedCube.Copies]
/- CubeProgram -/

-- [L4133, next L4134  namespace OccupiedCube.Outer]
/- CubePulse -/

-- [L4172, next L4173  namespace OccupiedCube.Outer]
/- CubeRestore -/

-- [L4181, next L4182  theorem distribute (W : Nat → Nat → R) (k : Nat) :]
/-
/-- The same distribution law removes mixed copies in both shared squares. -/
-/

-- [L4408, next L4409  namespace OccupiedCube.Lenses]
/- CubeLenses -/

-- [L4434, next L4435  namespace OccupiedCube.Substitute]
/- CubeSubstitute -/

-- [L4456, next L4458  namespace OccupiedCube.Substitute]
/- CubeRecursive -/

-- [L4462, next L4463  structure Slice where]
/-
/-- A slice of occupied coordinates, chosen independently at every request size. -/
-/

-- [L4470, next L4471  namespace OccupiedCube.Spectators]
/- CubeSpectators -/

-- [L4565, next L4566  namespace Graph]
/- Direct coefficient recursion for Section 6. No series algebra is imported. -/

-- [L4572, next L4573  def sweep (x : A) (a : Nat → A) : Nat → A]
/-
/-- Y(X,t)(1+tX) = (1+tX)A(t) on every available coefficient. -/
-/

-- [L4631, next L4633  theorem leading (m : A) (link : Nat → A) (d : Nat)]
/-
/-- Adjacent links are unconstrained. The finish can fail to commute
    with the last link, or with the start when there are no links. -/
-/

-- [L4688, next L4690  theorem endpoints (a b g v : A) (rv : v*(a*b) = -(b*v))]
/-
/-- One rule for both the forward and decoder endpoints.
    The forward sign is in the start, the decoder sign is in the finish. -/
-/

-- [L4717, next L4719  namespace Graph.Paths]
/- Section 6. Lists retain multiplicities, even for parallel identical edges.
   The newest payload acts on the left throughout. -/

-- [L4808, next L4809  structure Strip (x w y p : A) : Prop where]
/-
/-- Only these three interchanges are used to strip the two payloads. -/
-/

-- [L4826, next L4828  structure LinkRule (g a : V → A) (e : Edge V A) (v : V) : Prop where]
/-
/-- On a miss the marker is disjoint in the same home or commutes
    with the whole pair, as happens across homes. -/
-/

-- [L4937, next L4939  theorem pathSum (g a b : V → A) (us : List (V × A)) (es : Nat → List (Edge V A))]
/-
/-- All paths are generated from the three operator lists. The conclusion
    remains valid without assuming that two is invertible. -/
-/

-- [L4980, next L4983  def layer (us : List (V × A)) (es : Nat → List (Edge V A)) : Nat → List V]
/- A sufficient criterion for the hypotheses about live paths, phrased
   entirely on single vertices, start positions and edge positions. -/

-- [L5042, next L5045  def Disjoint (x w y : A) : Prop := x*y = y*x ∧ w*y = y*w]
/-
/-- For layers with no common vertices, it suffices to check that
    the newer marker and payload each commute with the older marker.
    Local already checks both interchanges with the older payload. -/
-/

-- [L5065, next L5066  theorem scheduleSum (g a b : V → A) (us : List (V × A)) (es : Nat → List (Edge V A))]
/-
/-- No hypothesis refers to a path, a nested bracket or a sum of operators. -/
-/

-- [L5099, next L5100  namespace Graph.Slices]
/- The two ordered slice passes of §6, with exact input-output equations. -/

-- [L5532, next L5534  namespace Graph.Signed]
/- A payload summand is one reverse edit on a control word and one XOR.
   Disjointness is checked on the small word, with no test on the data. -/

-- ===== Submission/HalitZiyaKARTAL_02_DenseMapsAndShells.lean (38 comments) =====

-- [L3, next L6  section]
/-
/-! # 02 · Dense maps and shell construction -/
-/

-- [L5, next L6  section]
/-
/-! ## Proof03 -/
-/

-- [L126, next L128  inductive Expr (K : Type) where]
/- The semantic expansion here is never used to count paid Calls.
   Whole groups share a single transform at each side. -/

-- [L542, next L543  namespace Table]
/- One doubling loop for Boolean displacements and paired signs. -/

-- [L622, next L624  namespace Rows]
/- A stored record keeps complete blocks in a fixed nested order.
   All uses of the recursive handler are applied to saved, finite arrays. -/

-- [L813, next L814  namespace Graph.Signed]
/- All handles in this particular compiler have the same volume. -/

-- [L1225, next L1226  section]
/-
/-! ## Proof04 -/
-/

-- [L1229, next L1230  structure Codec (X : Type) where]
/- Finite full products, including the zero-length word. -/

-- [L1787, next L1788  def serial : Box K k m g where]
/-
/-- First a, then b. Even when one program is empty there is no copy row. -/
-/

-- [L1826, next L1827  def Same (k m : Nat) (x y : Bank K) :=]
/-
/-- An intermediate simulation only has to match addresses in the live bank. -/
-/

-- [L1892, next L1893  section]
/-
/-! ## Proof05 -/
-/

-- [L2491, next L2492  section]
/-
/-! ## Proof06 -/
-/

-- [L2855, next L2858  def scaled (d l r : Nat) := (2:Int)^(d-(l+r)) * Parity.coeff d d l r]
/-
/-- Closed rescaling of the existing signed coefficient recurrence.
    Shifted neighbors keep their original factor. The two-step term
    gains exactly a factor four. -/
-/

-- [L2909, next L2910  def letter : Box K k m :=]
/-
/-- Signed U on a line of occupied helper bits. -/
-/

-- [L3281, next L3282  section]
/-
/-! ## Proof07 -/
-/

-- [L3927, next L3928  section]
/-
/-! ## Proof08 -/
-/

-- [L4531, next L4532  section]
/-
/-! ## Proof09 -/
-/

-- [L5023, next L5024  namespace PaperCutoff]
/-
/-! §7. Weighted words for the two factorial-scaled triangle recurrences. -/
-/

-- [L5037, next L5038  inductive Words (F C : R) : Nat → R → Prop where]
-- Difference span of words with F of weight 1 and C of weight 2.

-- [L5085, next L5086  theorem Words.kill (h : Words F C n x) (Gap : Nat → R → Prop) (ell : Nat)]
-- Carry a prefix of known gap through the word. No weakening law is required.

-- [L5122, next L5123  def scale (m : Nat) (x : R) := @Nat.cast R Semiring.natCast m * x]
-- Nat scaling uses the given ring's own repeated addition.

-- [L5155, next L5156  theorem coefficients (D H : R) (ell : Nat) (Gap : Nat → R → Prop)]
-- The sole scalar hypothesis needed to remove the factorial at this degree.

-- [L5186, next L5188  namespace PaperCompact]
/-
/-! §7. The very same ordered convolution as the slice pass. Its carry law
composes two differential recurrences, without interchanging the factors. -/
-/

-- [L5214, next L5215  structure Division (R : Type) [Ring R] where]
/-
/-- Entry k divides by k+1. No factorial, commuting assumption or second inverse. -/
-/

-- [L5246, next L5247  def Link (X Y : R) (s : Nat) (f : Nat → R) :=]
/-
/-- A connection with an offset into the second stream. -/
-/

-- [L5258, next L5259  theorem carry (hf : Link X Y 0 f) (s : Nat) (hg : Link Y Z s g) (k : Nat) :]
/-
/-- The discarded prefix contributes exactly one incoming term. -/
-/

-- [L5318, next L5319  def triangle (A B : R) := dot (exp q A) (exp q B)]
/-
/-- Ordered formal coefficients, before evaluating the finite loops. -/
-/

-- [L5347, next L5348  def total (f : Nat → R) : Nat → R]
/-
/-- Prefix through k inclusive. -/
-/

-- [L5392, next L5393  theorem Through.product (hf : Through f n) (hg : Through g m) :]
/-
/-- Both the degree bound and the exact finite product follow from one split. -/
-/

-- [L5417, next L5418  theorem shorten (D H : R) (ell : Nat) (Gap : Nat → R → Prop)]
/-
/-- The first input has the page cutoff. The second has the strict-label cutoff. -/
-/

-- [L5457, next L5458  namespace PaperCompact]
/-
/-! §7. The increasing and decreasing factorial handles occupy a common loop. -/
-/

-- [L5489, next L5491  structure State (R : Type) where]
/-
/-- Run a complete r-step loop by requesting state r.
    The parameters j and r-j-1 index the two positive reciprocals. -/
-/

-- [L5548, next L5549  namespace PaperSupport]
/-
/-! §1.2 and §7. Support on a line of any cardinality. -/
-/

-- [L5560, next L5561  theorem laws (label : I → Nat) (act : R → (I → K) → I → K)]
-- Each hypothesis concerns the action on whole lines, including infinite inputs.

-- [L5593, next L5594  namespace PaperCompact]
/-
/-! Pages, labels, scalar inverses and the actual two correction loops. -/
-/

-- [L5606, next L5607  def Pages : List R → Prop]
/-
/-- Commutation with the remaining sum suffices. -/
-/

-- [L5678, next L5679  structure Action (R I K : Type) [Ring R] [Ring K] where]
/-
/-- The same whole-line action handles both the page and label counts. -/
-/

-- [L5688, next L5690  structure Supplier (a : Action R I K) (us : List R) (H : R) (ell : Nat) where]
/-
/-- Uncut hypotheses only. No sequence, factorial, vanishing-power, or
    target-product identity needs to be supplied by the caller. -/
-/

-- ===== Submission/HalitZiyaKARTAL_03_StationaryGridsAndWireLayouts.lean (57 comments) =====

-- [L3, next L6  section]
/-
/-! # 03 · Stationary grids and wire layouts -/
-/

-- [L5, next L6  section]
/-
/-! ## Proof10 -/
-/

-- [L7, next L9  namespace PaperCompact]
/-
/-! §7. The two cuts follow from the same forbidden crossing on a complete
line. The formulas describe masks in the uncut ring, before rank packing. -/
-/

-- [L19, next L21  structure Window (s : Supplier a us H ell) where]
/-
/-- Every moving grade has the same additive shift to make it natural.
    The two comparisons ignore labels, leaving their entire banks intact. -/
-/

-- [L35, next L38  theorem separated (u : I → Nat) (step : Gap u a.act 1 H)]
/-
/-- An input bounded below cannot reach an output strictly below the
    advanced threshold. The proof moves the factorial into the ring first,
    so it needs no separate action law for scalar division on lines. -/
-/

-- [L65, next L66  theorem Window.masks (k : Nat) :]
/-
/-- The left and right projection equations are instances of one separation. -/
-/

-- [L140, next L142  def store (H : R) (A : Nat → R) (z : R) : Nat → R × List R]
/-
/-- Save the live handle and all completed earlier ones, newest first.
    Each positive step applies H just once. -/
-/

-- [L172, next L174  def Window.run (x exterior : R) :=]
/-
/-- One operand for the remaining rectangle. Both corrections and both
    streams are executed here. The rectangle concerns the exterior alone. -/
-/

-- [L231, next L233  theorem across (cx : B*X=X*B) (cy : A*Y=Y*A)]
/-
/-- Read the source on the first frozen bank and the target on the second.
    The intermediate word can lie outside the original entrance gates. -/
-/

-- [L493, next L496  namespace PaperVolume]
/-
/-! Sixth moments on occupied words. Pair a complete bank with a copy of
    itself. Exchanging the right coordinates realizes independence, and a
    sign involution gives the two absolute sums. No probability space. -/
-/

-- [L558, next L560  structure Split (xs : List J) (p l r : J → Nat) where]
/-
/-- Local facts on the complete occupied words. The switch draws the right
    child from the second copy. The flip reverses its sign on the first. -/
-/

-- [L644, next L645  namespace PaperVolume]
/-
/-! One exact polynomial envelope for weighted signs and sparse ternary grades. -/
-/

-- [L648, next L650  def fourth (C M v : Nat) := 3*v^2 + M*C*v]
/-
/-- C is a common denominator for variances. M bounds the squared load of
    each elementary sign or grade, and v/C is the variance allowance. -/
-/

-- [L691, next L693  theorem join (s : Split xs p l r) (h : Bound xs l C M a) (k : Bound xs r C M b) :]
/-
/-- The coefficients of the majorants were chosen to compose exactly
    under a split, even when the two budgets are unequal. -/
-/

-- [L739, next L741  theorem tail (xs : List J) (p : J → Nat) (keep : J → Bool)]
/-
/-- Count actual filtered positions. Repeated entries and the empty bank
    are both allowed. The comparison is an exact rational threshold. -/
-/

-- [L846, next L847  section]
/-
/-! ## Proof11 -/
-/

-- [L848, next L849  namespace PaperCompact.Native]
/-
/-! Concrete operator action, reciprocals, threshold masks and every input line. -/
-/

-- [L1030, next L1032  structure Slice (J : Type) where]
/-
/-- A retained set can correlate the entire non-key state.
    The moving index is allowed to ignore any number of auxiliary digits. -/
-/

-- [L1212, next L1214  namespace PaperCompact.LocalSum]
/-
/-! A moving sum reads two entries per live destination. Each child is evaluated
    once on the sibling mark and recursed into once on the missed mark. -/
-/

-- [L1252, next L1254  abbrev markAt := LocalProduct.mark]
/-
/-- All computations have an integer radius. No power of the path length
    is required for a test or a stopping rule. -/
-/

-- [L1359, next L1360  theorem layout (p : Path) (d : Nat) (hp : p.length < m.height) (hd : 0 < d) :]
/-
/-- No separate estimate at the deep threshold is needed for a sum. -/
-/

-- [L1414, next L1416  def Moments (R : Nat) := ∀ p k d, p.length+(k+1) = m.height → d ≤ 2^(k+1) →]
/-
/-- One standard sixth-moment inequality per marked half with the other half
    a complete spectator. V is the length of the actual list, including repeats. -/
-/

-- [L1561, next L1563  namespace Graph.Signed.Stationary]
/-
/-! Construct the moving recursion directly from per-home signed tables.
    Only a single predecessor's effect on a different home's grade is tested. -/
-/

-- [L1695, next L1697  theorem share {R : Nat} {p : Bank masks} (grades : p.Grades xs R m.height)]
/-
/-- A product bank and a moving bank can share all moment certificates.
    The product operation itself is immaterial here. -/
-/

-- [L1719, next L1720  section]
/-
/-! ## Proof12 -/
-/

-- [L1721, next L1723  namespace Graph.Signed.Stationary.Route]
/-
/-! All rank changes use the same primitive. Zero destinations emit no record.
    Empty source banks can never be named by an admissible route. -/
-/

-- [L2155, next L2156  section]
/-
/-! ## Proof13 -/
-/

-- [L2501, next L2502  structure Packet (K : Type) (k m : Nat) where]
/-
/-- A single structural position, across every participating home. -/
-/

-- [L2518, next L2519  def Match := ∀ y, a.ok y → F y = true → ∀ j, j < p.n →]
/-
/-- Local tests concern one incidence, without quantifying over array contents. -/
-/

-- [L2646, next L2649  structure Supply (s : Homes view K) (a : Codec Control) (k : Nat) (c : K) (D B : Nat) where]
/-
/-- Slots at one node, already numbered in the chosen compiler order.
    Only single-edge tests are needed for the chart. Repeated occurrences
    count in the permutation even when their weights coincide. -/
-/

-- [L2712, next L2713  section]
/-
/-! ## Proof14 -/
-/

-- [L3173, next L3174  structure Column (a : Codec Control) (F : Route.Set) (pos : 0 < size a F)]
/-
/-- Only physical edits, their pivot bits and independence across distinct homes. -/
-/

-- [L3281, next L3282  section]
/-
/-! ## Proof15 -/
-/

-- [L3958, next L3959  section]
/-
/-! ## Proof16 -/
-/

-- [L4004, next L4007  namespace PaperVolume]
/-
/-! A concrete weighted bit score supplies the one-home estimate from the
    same even test as the tree. No independence between the extreme-score
    condition and the page selector is needed. -/
-/

-- [L4028, next L4029  def Bits (xs : List J) (M : Nat) : List (Bit J) → Prop]
/-
/-- Toggling the newest bit must preserve just the previous total score. -/
-/

-- [L4059, next L4060  def grade (bs : List (Bit J)) (page : J → Bool) (D : Nat) (i : J) :=]
/-
/-- Absolute value of the signed ternary grade in a difference interval. -/
-/

-- [L4679, next L4680  section]
/-
/-! ## Proof17 -/
-/

-- [L4779, next L4780  structure Grade (A : Type) [Ring A] where]
/-
/-- No term can enter the new low strip from a product of two positive entries. -/
-/

-- [L5020, next L5021  def On (r : X → X → Prop) (a : Op K X) :=]
/-
/-- A row depends only on related sources. This also works on arbitrary lines. -/
-/

-- [L5050, next L5051  structure Read (X : Type) where]
/-
/-- One distance covers all heights. -/
-/

-- [L5146, next L5147  def Acts (u : B (Op K I)) (a : Row K I) :=]
/-
/-- Evaluate nested operator entries at any common input. -/
-/

-- [L5216, next L5217  def Cross (a : Op K X) := ∀ ⦃Y : Type⦄ (u : Op K Y) (f : X → Y → K) x y,]
/-
/-- Independent operations interchange. Established structurally, including halves. -/
-/

-- [L5305, next L5306  def Pack.double {X : Type} (a : Pack X) : Pack (X × X) where]
/-
/-- Earlier children vary in the low field. The parent bit uses Pack.bit.pair. -/
-/

-- [L5418, next L5419  theorem merge {p : X → Bool} (u : l.ok t p a) {k : K} (half : k+k=1) :]
/-
/-- The same input record produces two reusable records on the actual parent word. -/
-/

-- [L5523, next L5527  namespace PhaseClock]
/-
/-!
A one-request clock using only additive laws. The horizon q is exclusive.
Votes may depend arbitrarily on their absolute tick.
-/
-/

-- [L5554, next L5555  def finish (V : Votes A) (t : Nat) (b l : Int) (x : A) : A :=]
/-
/-- V₊−V₋ is Z. The last sign l belongs to {-1,0,1} in a run. -/
-/

-- [L5558, next L5559  def clock (V : Votes A) : Nat → Nat → Int → Int → A → A]
/-
/-- All completed paths. An unfinished path contributes zero at the deadline. -/
-/

-- [L5602, next L5603  structure Sector (V : Votes A) (τ : Bool) (H q : Nat) where]
/-
/-- Good k contains states reached after at least k opposite votes. -/
-/

-- [L5655, next L5657  def run (V : Votes A) (G : Nat → Nat → A → A) : Nat → Nat → Int → Int → A → A]
/-
/-- The actual continuation is given its absolute start time and remaining ticks.
It is linear on zero, so an impossible completion never contributes. -/
-/

-- [L5665, next L5668  def Tail {V : Votes A} {τ : Bool} {H q : Nat} (S : Sector V τ H q)]
/-
/-- The sole interface with the induction hypothesis for the remaining suffix.
Once a request is at balance zero, k opposite votes pay for 2k ticks.
Tail correctness is required only on actual in-budget completion outputs. -/
-/

-- [L5754, next L5756  theorem bothSectors (L : Laws A) {V : Votes A} {H q B : Nat}]
/-
/-- Apply the ideal suffix F to T x = x₊ − x₋ on a single input x = x₊ + x₋.
The two sectors need only exist for this particular leaf. -/
-/

-- [L5773, next L5774  theorem mapZero (L : Laws A) {f : A → A} (a : Additive f) : f 0 = 0 := by]
/-
/-- An additive map respects zero. -/
-/

-- [L5781, next L5782  structure Request (A : Type) [Zero A] [Add A] [Neg A] (C : Nat → A → Prop) (q : Nat) where]
/-
/-- C h means every component has at most h hits left. -/
-/

-- [L5866, next L5867  theorem phaseClock (L : Laws A) (D : Nat) (w : List (Stage A C (256*D))) (x : A)]
/-
/-- The constants in §4 suffice for a whole ordinary word. -/
-/

-- [L5875, next L5877  def charge : List Nat → Nat → Nat]
/-
/-- Charge a block its low threshold, then charge its entire capacity again
if high. The resulting upper bound is intentionally loose. -/
-/

-- [L5891, next L5894  theorem survivor (counts : List Nat) (b D : Nat)]
/-
/-- Supply the two ceiling inequalities as products, avoiding division.
To use the first one the storage padding is at most one block.
For the second one the number of high blocks is below ceil(D/(64b)). -/
-/

-- ===== Submission/HalitZiyaKARTAL_04_ForestsAndPhaseClocks.lean (40 comments) =====

-- [L3, next L6  section]
/-
/-! # 04 · Forests and phase clocks -/
-/

-- [L5, next L6  section]
/-
/-! ## Proof18 -/
-/

-- [L40, next L41  structure Halving (W : Type) [Add W] [Neg W] [Zero W] extends Laws W where]
/-
/-- Unique halving and additive-group structure suffice for all ballot algebra. -/
-/

-- [L103, next L105  structure Shift (I : Type) where]
/-
/-- Coordinates of the proof register. A hit has at most one possible
predecessor at a fixed tick, permitting a literal pullback formula. -/
-/

-- [L246, next L248  def increment : Nat → List Nat → Option (List Nat)]
/-
/-- Increment a specified block or reject a missing block. Overflow of a live
count is handled separately, together with the threshold test. -/
-/

-- [L408, next L417  namespace Patch]
/-
/-!
A prefix check for the two ordered patch sweeps.

The shared short rank is projected to its optional fragment. None denotes
an ordinary block and some d denotes a flagged block advertising digit d.
An edge of either graph enforces the Pass rule at its own home. The last
counter is a genuine index of the relation, independent of any promise
about the number of flagged blocks. Both graphs traverse blocks low first.
-/
-/

-- [L452, next L453  theorem Pass.split (h : Pass z i c (xs ++ ys) t) :]
/-
/-- At any cut, both the intermediate value and the prefix checks are forced. -/
-/

-- [L504, next L505  theorem Pass.recover (h : Pass z i c xs t) :]
/-
/-- Prefix invariant including the unsigned high digits still to be seen. -/
-/

-- [L524, next L526  theorem two_sweeps (h : Pass z i 0 xs t) (k : Pass z j 0 xs u)]
/-
/-- A forward acceptance suffices. The return count is forced even before
its own finish test. The middle may reduce its recovered integer modulo q. -/
-/

-- [L543, next L544  theorem threshold_covers (D : Nat) (hb : 0 < b) :]
/-
/-- The exact ceiling expression used by the clock. -/
-/

-- [L560, next L562  theorem clock_capacity (hq : q ≤ 2^w) (hd : 64*w ≤ D) (hb : 0 < b) :]
/-
/-- It suffices to know an upper bound w on the number of home bits
and the single clock lower bound D ≥ 64w. -/
-/

-- [L620, next L622  structure Field where]
/-
/-- Low fields first. The list of widths is recoverable from the mask,
hence held fixed for the uniqueness lemma. A zero width encodes zero. -/
-/

-- [L673, next L675  def afterMark : Nat → List Bool → List Nat]
/-
/-- A tick mask within one block, distinct from a list of block flags.
After a marked tick, count elapsed unmarked ticks until the next one. -/
-/

-- [L723, next L724  theorem short_alias :]
/-
/-- Without enough flags the same physical tuple can pass at two homes. -/
-/

-- [L779, next L781  theorem patch_unique {bs cs : List Bool} {xs ys : List Field}]
/-
/-- The physical rank need not store a width table. Its first mask
selects the width schema for all remaining fields. -/
-/

-- [L813, next L816  inductive Walk : Nat → Nat → Ticks → Prop where]
/-
/-- The last active leaf and the number of blank ticks since that action.
Use the first requested leaf as initial x. Every action is marked or hidden.
The projections forget which absent entries were active. -/
-/

-- [L1004, next L1005  def contact (R : Bool → Nat → Nat → Prop) : List Bool → List Nat → List Nat → Prop]
/-
/-- Per-position short tests, independent of the scalar payload. -/
-/

-- [L1022, next L1024  theorem partial_block (R : Bool → Nat → Nat → Prop) (ts : Ticks)]
/-
/-- Before a partial block's boundary, the physical short relation R
can differ by sweep. After the boundary there is exactly one extension. -/
-/

-- [L1037, next L1039  namespace EntryClock]
/- Reserve ticks on entry to each nonempty group. The first tick
   executes its guard. All such ticks are idle only for the mark tape. -/

-- [L1077, next L1079  def Paid (t c d : Nat) := t*c + 8*d ≤ 17*(t*d)]
/-
/-- The number c includes eight prefix ticks at each entered node,
including the root, and a single request per active leaf. -/
-/

-- [L1176, next L1178  def Segment (S : Nat → Prop) (s : Nat) (a : Ticks) :=]
/-
/-- A fragment may use part of its own prefix to pay for the incoming address.
The original continuation also covers a completely empty fragment. -/
-/

-- [L1448, next L1450  structure Forest (K : Type) [Ring K] (t s k : Nat) where]
/-
/-- s is the number of local bits, k the number of binary doublings left.
A change of physical address never changes the invoice. -/
-/

-- [L1592, next L1593  theorem selected (r : Forest K (2^p) (8*p+8) 8) (l : 10 ≤ p)]
/-
/-- One actual nonzero coefficient gives both charges and the physical region. -/
-/

-- [L1624, next L1626  structure Recipe (K : Type) where]
/- The same control plan at g is shared for every tape length.
   The run-time form consists of finite edge lists. -/

-- [L1720, next L1721  section]
/-
/-! ## Proof19 -/
-/

-- [L1902, next L1903  namespace Pair]
/- The same four edges give every leaf, including non-adjacent halves. -/

-- [L2367, next L2368  structure Cursor (A : Type) [Zero A] [Add A] [Neg A] (C : Nat → A → Prop) (q : Nat) where]
/-
/-- One proof state per suffix, with no separate finish flag. -/
-/

-- [L2429, next L2430  structure Chart (A V W : Type) [Ring A] [DecidableEq V] [Zero W] [Add W] [Neg W]]
/-
/-- The suffix belongs to the proof, not to the physical vertex. -/
-/

-- [L2821, next L2822  structure Action (W : Type) [Add W] [Zero W] [Neg W] where]
/-
/-- A decision and its first payload take one and the same tick. -/
-/

-- [L3055, next L3056  section]
/-
/-! ## Proof20 -/
-/

-- [L4357, next L4358  section]
/-
/-! ## Proof21 -/
-/

-- [L5291, next L5292  section]
/-
/-! ## Proof22 -/
-/

-- [L5996, next L5997  section]
/-
/-! ## Proof23 -/
-/

-- [L6571, next L6572  section]
/-
/-! ## Proof24 -/
-/

-- [L6866, next L6867  structure Probe (F R : Nat → Prop) (z : A K Data) : Prop where]
/-
/-- F and R index the protected pages and registers. The data address is shared. -/
-/

-- [L6898, next L6899  theorem raiseProbe (v : V m) (u : Payload K) (hv : F v.1) (hu : ∀ p ∈ u, Uses p R) :]
/-
/-- A foreign page raise with arbitrary private predecessor edits. -/
-/

-- [L7088, next L7089  abbrev Mask := List Bool]
/- A true bit selects the corresponding hit. A None tick can only be skipped. -/

-- [L7127, next L7128  abbrev Block (α : Type) := List (Option α)]
/- All choices of one allowed mask for each block, ordinary masks included. -/

-- [L7248, next L7249  def enough (t : Nat) : List Mask → Bool]
/- Filter to exactly the blank bypass and the two required size tests. -/

-- [L7342, next L7344  namespace PhaseClock.Plan]
/- Relate the finite scalar sum, block by block, to the executable hit filter.
   A missing suffix of a block is treated as idle. -/

-- ===== Submission/HalitZiyaKARTAL_05_ContactsAndTicketRecords.lean (19 comments) =====

-- [L3, next L6  section]
/-
/-! # 05 · Contacts and ticket records -/
-/

-- [L5, next L6  section]
/-
/-! ## Proof25 -/
-/

-- [L882, next L883  section]
/-
/-! ## Proof26 -/
-/

-- [L1034, next L1035  def prepared (w : Nat) (e : Nat → Nat) (i j : Nat) (p : A K w) :=]
/-
/-- The two single-preparation forms share the very same raw translation. -/
-/

-- [L1452, next L1453  abbrev Slot (b : Nat) := Option (Fin (2^(4*b))) × Fin 16]
/-
/-- Marked leaf, if any, and the final short at this physical position. -/
-/

-- [L1528, next L1529  def padded (ys : Tape b) (us : List (Fin 16)) : Tape b :=]
/-
/-- Unmarked suffix positions are actual occupied inputs, copied unchanged. -/
-/

-- [L1696, next L1698  abbrev Route := Option (Nat × Nat)]
/-
/-- The list of candidate return homes is a proof enumeration.
    The two coordinates are the passing home and the middle's decoded home. -/
-/

-- [L1864, next L1865  section]
/-
/-! ## Proof27 -/
-/

-- [L2056, next L2059  structure Line (K : Type) [CommRing K] (w g : Nat) (a : K) where]
/-
/-- One choice of source and destination shorts and the coefficients of a fixed
    expanded clock history. Nonhits use the diagonal a I + b T, including the
    identity and zero specializations. The suffix outside the clock is idle. -/
-/

-- [L2335, next L2337  structure Rel (L A X U : R) : Prop where]
/-
/-- Relate a complete subexpression and the same subexpression evaluated on
    one common bank. L and A are proof masks, never runtime arguments. -/
-/

-- [L2473, next L2474  section]
/-
/-! ## Proof28 -/
-/

-- [L2618, next L2619  def indexed (R : Defect I K) (get : I → B) (set : B → I) (n : Nat) :]
/-
/-- A call at an inactive tick is zero. The entire private cell and reserve remain fixed. -/
-/

-- [L3085, next L3086  section]
/-
/-! ## Proof29 -/
-/

-- [L3198, next L3201  namespace Rows]
/- Pay on the control rank before replicating over the passive/data index.
   These counts are for Rows.run. A native instruction implementation must
   still bound the cost per ordinary operation and its setup. -/

-- [L3916, next L3917  section]
/-
/-! ## Proof30 -/
-/

-- [L4004, next L4005  def sequence (a : K) (g w k : Nat) (x : Nat → K) : Nat → Nat → K]
/-
/-- Apply a run of full equal-width blocks at consecutive offsets. -/
-/

-- [L4198, next L4199  inductive Piece (p : Phases K) : (Data J K → Nat → K) → Prop]
/-
/-- Proof language for one output cell. All phases use the same data library. -/
-/

-- [L4591, next L4593  theorem normalized (u : K) (hu : u*Int.cast factor = 1)]
/-
/-- Supplying normalized diagonal entries does not cost an additional row.
    No multiplication order assumption on K is needed. -/
-/

-- [L4631, next L4632  section]
/-
/-! ## Proof31 -/
-/

-- ===== Submission/HalitZiyaKARTAL_06_FamiliesAndShortCharts.lean (7 comments) =====

-- [L3, next L6  section]
/-
/-! # 06 · Families and short charts -/
-/

-- [L5, next L6  section]
/-
/-! ## Proof32 -/
-/

-- [L1060, next L1061  section]
/-
/-! ## Proof33 -/
-/

-- [L1687, next L1688  section]
/-
/-! ## Proof34 -/
-/

-- [L2881, next L2882  section]
/-
/-! ## Proof35 -/
-/

-- [L3871, next L3872  section]
/-
/-! ## Proof36 -/
-/

-- [L4895, next L4896  section]
/-
/-! ## Proof37 -/
-/

-- ===== Submission/HalitZiyaKARTAL_07_SweepsAndPairedSlots.lean (3 comments) =====

-- [L3, next L6  section]
/-
/-! # 07 · Sweeps and paired slots -/
-/

-- [L5, next L6  section]
/-
/-! ## Proof38 -/
-/

-- [L2046, next L2047  section]
/-
/-! ## Proof39 -/
-/

-- ===== Submission/HalitZiyaKARTAL_08_StaticContactsAndEdgeSchedules.lean (3 comments) =====

-- [L3, next L6  section]
/-
/-! # 08 · Static contacts and edge schedules -/
-/

-- [L5, next L6  section]
/-
/-! ## Proof40 -/
-/

-- [L4280, next L4281  section]
/-
/-! ## Proof41 -/
-/

-- ===== Submission/HalitZiyaKARTAL_09_ExternalBandBounds.lean (3 comments) =====

-- [L3, next L6  section]
/-
/-! # 09 · External band and schedule bounds -/
-/

-- [L5, next L6  section]
/-
/-! ## StageA -/
-/

-- [L3700, next L3701  section]
/-
/-! ## StageB -/
-/

-- ===== Submission/HalitZiyaKARTAL_10_EndpointCorrectionsAndClipping.lean (3 comments) =====

-- [L3, next L6  section]
/-
/-! # 10 · Endpoint corrections and clipping -/
-/

-- [L5, next L6  section]
/-
/-! ## StageC -/
-/

-- [L3207, next L3208  section]
/-
/-! ## StageD -/
-/

-- ===== Submission/HalitZiyaKARTAL_11_ResidualIdentities.lean (3 comments) =====

-- [L3, next L6  section]
/-
/-! # 11 · Residual identities and main assembly -/
-/

-- [L5, next L6  section]
/-
/-! ## StageE -/
-/

-- [L2077, next L2078  section]
/-
/-! ## Main -/
-/

-- ===== Submission/HalitZiyaKARTAL_12_StreamCostsAndCentralBands.lean (44 comments) =====

-- [L3, next L6  section]
/-
/-! # 12 · Stream costs and central bands -/
-/

-- [L5, next L6  section]
/-
/-! ## Costs -/
-/

-- [L7, next L8  namespace EntryClock.Instance]
-- StreamRate

-- [L65, next L66  namespace EntryClock.Instance]
-- TimeBill

-- [L159, next L160  namespace EntryClock.Instance]
-- PrefixPrice

-- [L201, next L202  namespace EntryClock.Instance]
-- AreaBill

-- [L303, next L304  namespace EntryClock.Instance]
-- TwoPrice

-- [L346, next L347  namespace EntryClock.Instance]
-- TwoBill

-- [L385, next L386  namespace EntryClock.Instance]
-- ZeroBill

-- [L482, next L483  namespace EntryClock.Instance]
-- BothBill

-- [L520, next L521  section]
/-
/-! ## Band -/
-/

-- [L522, next L523  namespace EntryClock.Instance]
-- PrivateBandFilter

-- [L593, next L594  namespace EntryClock.Instance]
-- PrivateBandCenter

-- [L693, next L694  namespace EntryClock.Instance.Ribbon]
-- PrivateBandJoin

-- [L734, next L735  namespace PaperCompact.OneTail]
-- PrivateBandSeed

-- [L778, next L779  namespace EntryClock.Instance.Family]
-- PrivateBandFinish

-- [L809, next L810  namespace EntryClock.Instance]
-- PrivateBandProgram

-- [L893, next L894  namespace EntryClock.Instance.Ribbon]
-- PrivateBandWholeBill

-- [L917, next L918  namespace EntryClock.Instance]
-- PrivateBandBudget

-- [L1022, next L1023  section]
/-
/-! ## Streams -/
-/

-- [L1024, next L1025  namespace EntryClock.Instance]
-- LabelPlusSeed

-- [L1073, next L1074  namespace EntryClock.Instance]
-- LabelSeedRead

-- [L1124, next L1125  namespace PaperCompact.OneTail]
-- LabelDownOp

-- [L1144, next L1145  namespace EntryClock.Instance]
-- LabelDescent

-- [L1220, next L1221  namespace EntryClock.Instance]
-- LabelSink

-- [L1320, next L1321  namespace EntryClock.Instance]
-- LabelSinkBox

-- [L1399, next L1400  namespace EntryClock.Instance]
-- LabelSinkRead

-- [L1502, next L1503  namespace EntryClock.Instance]
-- LabelSinkDone

-- [L1579, next L1580  namespace EntryClock.Instance.Ribbon]
-- LabelScatter

-- [L1620, next L1621  namespace EntryClock.Instance]
-- LabelRise

-- [L1704, next L1705  namespace PaperCompact.OneTail]
-- LabelRiseOp

-- [L1722, next L1723  namespace EntryClock.Instance]
-- LabelRiseRead

-- [L1815, next L1816  namespace EntryClock.Instance]
-- LabelHistory

-- [L1903, next L1904  namespace EntryClock.Instance]
-- LabelRiseGood

-- [L2002, next L2003  namespace EntryClock.Instance.Ribbon]
-- LabelParcel

-- [L2046, next L2047  namespace EntryClock.Instance.Ribbon]
-- LabelCollector

-- [L2089, next L2090  namespace EntryClock.Instance]
-- LabelDepot

-- [L2141, next L2142  namespace EntryClock.Instance]
-- LabelArchive

-- [L2247, next L2248  namespace EntryClock.Instance]
-- LabelArchiveRead

-- [L2352, next L2353  namespace EntryClock.Instance]
-- LabelRiseDone

-- [L2454, next L2455  namespace EntryClock.Instance]
-- LabelStreams

-- [L2544, next L2545  namespace EntryClock.Instance]
-- LabelLocalBill

-- [L2629, next L2630  namespace EntryClock.Instance]
-- LabelSinkCost

-- [L2731, next L2732  namespace EntryClock.Instance]
-- LabelRiseCost

-- ===== Submission/HalitZiyaKARTAL_13_WindowProductsAndDispatch.lean (57 comments) =====

-- [L3, next L6  section]
/-
/-! # 13 · Window products, frozen children and dispatch -/
-/

-- [L5, next L6  section]
/-
/-! ## Exterior -/
-/

-- [L7, next L8  namespace EntryClock.Instance.Ribbon]
-- PrivateRim

-- [L60, next L61  namespace EntryClock.Instance.Ribbon]
-- PrivateRimGrid

-- [L107, next L108  namespace EntryClock.Instance.Ribbon]
-- PrivateRimGate

-- [L153, next L154  namespace EntryClock.Instance.Ribbon]
-- PrivateRimFive

-- [L223, next L224  namespace EntryClock.Instance.Ribbon]
-- PrivateRimTree

-- [L281, next L282  section]
/-
/-! ## Short -/
-/

-- [L288, next L289  def shortAtom (i : I) :=]
/-
/-- Pin one occupied home in its own label order and return to the common bank. -/
-/

-- [L294, next L295  def shortChain : List I → Port.Box K k m g]
/-
/-- Execute rightmost factors first. Repeated occurrences are charged separately. -/
-/

-- [L345, next L346  section]
/-
/-! ## Width -/
-/

-- [L411, next L412  section]
/-
/-! ## ChartWidth -/
-/

-- [L426, next L427  theorem chartCapStrict (hel : 0<ell) (cut : v.markers q (v.barrier low n) ≤ C q) :]
/-
/-- The scheduled chart uses the old, smaller marker alphabet. -/
-/

-- [L449, next L450  def poolChart : List Control := (Homes.ranks (AL)).map Deck.atRank]
/-
/-- The physical chart includes every marker in the shared pool. -/
-/

-- [L508, next L509  section]
/-
/-! ## Connect -/
-/

-- [L616, next L617  section]
/-
/-! ## PhysicalMesh -/
-/

-- [L639, next L640  def maskView : Ribbon.View K (Space S) ((Wid) U) where]
/-
/-- Ranks vary with the filter. The label, record, and key order stays fixed. -/
-/

-- [L686, next L687  def maskRow (w : Nat) (he : 0<ell) (ptr : Nat) (live : 0<(Len) V) : Port.Row K :=]
/-
/-- A width-zero gather across arbitrary masks. Empty sources give zero rows. -/
-/

-- [L783, next L785  def physicalMesh (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)]
/-
/-- At every predicate use the exact shared marker pool. The transfer may
change the mask in either direction. Its gate must imply the input mask. -/
-/

-- [L807, next L808  section]
/-
/-! ## Bundle -/
-/

-- [L942, next L943  section]
/-
/-! ## MeterBridge -/
-/

-- [L947, next L949  theorem bandBounds (p : PhaseClock.Plan) {H J R V b B a slots D u z x y : Nat}]
/-
/-- Convert a full band bill. H counts copies of its scan bill, while
    the child bill already includes multiplicity J. V is the reference size. -/
-/

-- [L1005, next L1007  theorem closedOfBounds {K : Type} (P : Rows.Recipe K) (s m b a prep slots : Nat)]
/-
/-- The schedule, plan witnesses and setup limits of Meter.Large are retained.
    A numerical bound on every charged cell and scan block suffices. -/
-/

-- [L1041, next L1042  section]
/-
/-! ## ExternalCheck -/
-/

-- [L1048, next L1052  theorem externalResidual {K S : Type} [CommRing K] (v : Instance K) (q : Plan)]
/-
/-- Chapter 3 on the external bank. The uncut H sums every input, intermediate
and output label. Each outerTerm includes ordinary entry and return via
`throughFull` and the transfer back to the external channel. Gap 1 means an input
supported at labels ≥ a gives residual output supported at labels ≥ a+1. -/
-/

-- [L1072, next L1073  theorem planResidual {K : Type} [CommRing K] (v : Instance K) (q : Plan)]
/-
/-- The actual common bank for each generated plan. No assumed page agreement. -/
-/

-- [L1090, next L1091  section]
/-
/-! ## SupplyBridge -/
-/

-- [L1095, next L1097  theorem tableBound {x s m b a bits : Nat}]
/-
/-- The counted scan blocks already pay for one full copy of their tables.
    The exponent condition leaves space for the square-root factor. -/
-/

-- [L1121, next L1122  theorem generationBound {gen c q degree a s : Nat}]
/-
/-- A sufficient bound for the separately counted generator. -/
-/

-- [L1134, next L1135  theorem tableRoom {bits s : Nat} (h : bits ≤ g s) : bits*2+s ≤ (2*g s)*2 := by]
/-
/-- In particular, g lane bits leave enough room for the tables. -/
-/

-- [L1144, next L1146  structure Supply (half : K) (s bits a gen : Nat) (p : Port.Box K (2*g s) (2^bits) (g s)) where]
/-
/-- Data required only at a large width g = 2^s. The generator charge
    excludes the scan-sized table copy added by Rows.Raw.setup. -/
-/

-- [L1226, next L1228  theorem paidOfSupply (w fuel : Nat) (dy : Rows.dyadic w) (room : w<fuel)]
/-
/-- Paired kernel on every supported tape. Below G the finite branch uses
    Pair.plan. Only the large dyadic programs need a supply certificate. -/
-/

-- [L1251, next L1252  section]
/-
/-! ## Thresholds -/
-/

-- [L1301, next L1303  theorem branchAt {s m b : Nat} (low : Nat → Bool)]
/-
/-- The actual generated window supplies the global threshold and both local
alternatives at any height up to the chosen root. -/
-/

-- [L1335, next L1336  section]
/-
/-! ## Horner -/
-/

-- [L1341, next L1342  def shortTail (j : Nat) : Nat → R]
/-
/-- The unrolled tail starting at j, with n divisions left. -/
-/

-- [L1374, next L1375  def shortHorner (j : Nat) : Nat → Port.Box K k m g]
/-
/-- Section II.4. The skip arm retains the original input at every descent. -/
-/

-- [L1413, next L1415  theorem shortPinned (st : stable D) (wt : weightedRead D)]
/-
/-- Each step includes the label pins, one scalar pass and one addition.
The full pass bound charges up to nine extra scans per uncut call. -/
-/

-- [L1464, next L1466  theorem shortExternal (inv : Division K) (c : K)]
/-
/-- The full supplier can be provided at any height, including height zero.
The external gap, exact diagonal and product law are discharged here. -/
-/

-- [L1493, next L1494  section]
/-
/-! ## Uncut -/
-/

-- [L1495, next L1496  namespace EntryClock.Instance]
/- Clock zero on a positive-height interval. No tail geometry is needed. -/

-- [L1775, next L1776  section]
/-
/-! ## UncutJoin -/
-/

-- [L1853, next L1854  section]
/-
/-! ## UncutPrice -/
-/

-- [L1855, next L1856  namespace EntryClock.Instance]
/- Full-radius pricing never calls the sparse-tail estimate. -/

-- [L2070, next L2071  section]
/-
/-! ## UncutProduct -/
-/

-- [L2168, next L2170  include hp zero ok space lo high big len bd cut d size room useRow z hc hg hel inv in]
/- At every positive height, the actual uncut interval, pins and Horner
rows run on the same external bank. Both prices are normalized separately. -/

-- [L2198, next L2199  section]
/-
/-! ## Frozen -/
-/

-- [L2206, next L2207  def pick {U V : Type} {a : Codec U} {b : Codec V} (e : Recode a b)]
/-
/-- A physical rank in the parent chart selected by the frozen copy and child rank. -/
-/

-- [L2211, next L2212  structure Frozen (s : Meter K) (idx : X → I) (H : Filter I) (D : View K X n)]
/-
/-- All copies run the same box. Their origins and semantic slices may differ. -/
-/

-- [L2297, next L2298  def Mesh.ChildPlans (scan child depth : Nat) := ∀ (p : Path) j, p.length+(j+1)=depth →]
/-
/-- Only nonempty masks require a sibling computation. -/
-/

-- [L2360, next L2361  theorem restrictCall (p : Path) (point : Y → Space S) (page : Path → Op K Y)]
/-
/-- To restrict the actual opposite subtree it suffices to transport each page. -/
-/

-- [L2379, next L2380  section]
/-
/-! ## PackedBundle -/
-/

-- [L2505, next L2506  section]
/-
/-! ## PositiveTail -/
-/

-- [L2563, next L2565  def Mesh.PositivePlans (R scan child depth : Nat) := ∀ (p : Path) j, p.length+(j+1)=depth →]
/-
/-- Nonempty opposite banks are requested only at child height at least seven.
    The threshold hypotheses hold for the parent d before either gate is selected. -/
-/

-- [L2667, next L2668  section]
/-
/-! ## PositiveBundle -/
-/

-- [L2793, next L2794  section]
/-
/-! ## Dispatch -/
-/

-- [L2881, next L2883  theorem planProduct (widthEq : v.b = Rate.lg u) (hg : 0 < h)]
/-
/-- The generated window determines the short or long execution. Only the long
branch uses smaller complete products, and only at the reached positive heights. -/
-/

-- ===== Submission/HalitZiyaKARTAL_14_PageRanksAndOccupiedLayouts.lean (109 comments) =====

-- [L3, next L6  section]
/-
/-! # 14 · Page ranks and common occupied layouts -/
-/

-- [L5, next L6  section]
/-
/-! ## ActualPlan -/
-/

-- [L66, next L68  theorem generatedProduct (hg : 0<h) (hel : 0<ell) :]
/-
/-- Specialize the product to the generated plan, common memory, exact tape
widths and network. The long branch requests only reached frozen slices. -/
-/

-- [L94, next L95  section]
/-
/-! ## Interval -/
-/

-- [L99, next L100  structure Block (H N : Nat) where]
/-
/-- A half-open interval in the enclosing home numbering. -/
-/

-- [L186, next L187  def Independent (U : Control → Bool) : Prop := ∀ x y, U (a.fill x y) = U x]
/-
/-- Independence is a pointwise identity, including invalid child words. -/
-/

-- [L235, next L236  section]
/-
/-! ## SplitRank -/
-/

-- [L246, next L247  def accepts (x : Control) :=]
/-
/-- Exactly one representative of each outside assignment, with all active homes blank. -/
-/

-- [L297, next L298  def keep {A B X Y : Type} {a : Codec A} {b : Codec B} {x : Codec X} {y : Codec Y}]
/-
/-- The label, short records and shared keys stay with the child. -/
-/

-- [L354, next L355  section]
/-
/-! ## SplitView -/
-/

-- [L437, next L438  section]
/-
/-! ## SplitCall -/
-/

-- [L505, next L506  def localFamily : Family v S where]
/-
/-- Local path t uses its actual parent path t ++ p, including phase addresses. -/
-/

-- [L547, next L548  section]
/-
/-! ## SiblingPlans -/
-/

-- [L614, next L616  def Products (R depth : Nat) :=]
/-
/-- One complete, unmasked program per smaller subtree. No gate, frozen position
    or copied program is an input. The phase addresses are the original ones. -/
-/

-- [L637, next L638  section]
/-
/-! ## GeneratedChildren -/
-/

-- [L675, next L677  theorem generatedFromChildren (hg : 0<h) (hel : 0<ell) :]
/-
/-- The generated parent uses one complete program per smaller subtree.
    No mask predicate, rank bijection, or page restriction is a premise. -/
-/

-- [L696, next L697  section]
/-
/-! ## Placed -/
-/

-- [L725, next L727  theorem transportFits {A B : Op K (Space S)} {fee cost : Nat}]
/-
/-- Relocating a whole body needs no new rows. Translation pulls back the
    data coordinate only, so the same argument works for every control mask. -/
-/

-- [L779, next L780  section]
/-
/-! ## CompleteHeights -/
-/

-- [L839, next L840  section]
/-
/-! ## AcrossHeights -/
-/

-- [L877, next L879  theorem generatedAcross (hg : 0<h) (hel : 0<ell)]
/-
/-- Strong induction on height. The only translation hypothesis concerns
    individual pages on the actual network. No child program is assumed. -/
-/

-- [L902, next L903  section]
/-
/-! ## PathAgreement -/
-/

-- [L909, next L910  def pull (φ : Nat → Nat) (x : Data J K) : Data J K := fun j d => x j (φ d)]
/-
/-- Pull back only the row argument. No invertibility is required. -/
-/

-- [L924, next L926  inductive Aligned : List (List (Word (Data J K))) → List (List (Word (Data J K))) → Prop]
/-
/-- Keep every occurrence in the same position. A repeated word is charged
    and evaluated at every occurrence, even if other occurrences coincide. -/
-/

-- [L997, next L998  section]
/-
/-! ## PageAgreement -/
-/

-- [L1042, next L1044  theorem slotBounds (u a : Nat)]
/-
/-- Only a true guard can demand a phase address. Invalid guard coordinates
    have zero payload, so no range assumption about those traces is needed. -/
-/

-- [L1075, next L1076  section]
/-
/-! ## ViaAgreement -/
-/

-- [L1120, next L1121  section]
/-
/-! ## PagePlacement -/
-/

-- [L1128, next L1130  theorem localPages (room : w*(2^h*2^(2*v.b+64*v.m)) ≤ g) :]
/-
/-- The actual labeled family at its original phase addresses. Each local
    leaf t runs at the global phase address for t ++ path. -/
-/

-- [L1141, next L1142  section]
/-
/-! ## GeneratedPages -/
-/

-- [L1179, next L1181  theorem generatedPages (hg : 0<h) (hel : 0<ell) :]
/-
/-- The actual generated product. The smaller product, bank splitting and
    translation obligations have all been discharged for this construction. -/
-/

-- [L1198, next L1199  section]
/-
/-! ## ConcreteInputs -/
-/

-- [L1210, next L1211  def cubeConstants : Scalars K where]
/-
/-- The cube constants use no more division data than the product. -/
-/

-- [L1250, next L1251  section]
/-
/-! ## RankOrder -/
-/

-- [L1255, next L1257  theorem traversal (path : Path) (j : Nat) :]
/-
/-- With the implementation's prepended paths and Raw.number, traversal is
    consecutive. This specifies the physical convention used by phaseAt. -/
-/

-- [L1268, next L1269  def labels (q : Plan) := 2^Rate.lg (Shared.count q)]
/-
/-- Least power-of-two number of occupied labels for this window. -/
-/

-- [L1285, next L1286  def rankBits :=]
/-
/-- Active data rank bits. These exclude the separate passive multiplicity. -/
-/

-- [L1311, next L1312  section]
/-
/-! ## ActualHeight -/
-/

-- [L1337, next L1339  theorem atHeight (en : v.Encoded low) :]
/-
/-- The actual root and the least dyadic label count. Rows, sources, cube
    constants, all subtrees, and their phase addresses are internal. -/
-/

-- [L1359, next L1360  section]
/-
/-! ## WindowBox -/
-/

-- [L1383, next L1385  def Window (mem : q ∈ Forest.plans v.m v.b low v.large hp) :=]
/-
/-- One complete product expressed in the units used by Meter.Supply.
    Each transfer and each smaller call is inside the two bills. -/
-/

-- [L1425, next L1426  section]
/-
/-! ## ConcreteWindow -/
-/

-- [L1476, next L1478  theorem actualWindow (n : Fin (plans u large low).length)]
/-
/-- For each actual window and arbitrary occupied auxiliary inputs, obtain
    its physical box and both bills. No extra scalar or layout witness. -/
-/

-- [L1491, next L1492  section]
/-
/-! ## RankRoom -/
-/

-- [L1581, next L1582  section]
/-
/-! ## PaddedWindow -/
-/

-- [L1662, next L1663  section]
/-
/-! ## UniformWindow -/
-/

-- [L1675, next L1678  theorem paddedWindow (n : Fin (plans u large low).length)]
/-
/-- At a given width the same total number of physical control slots works
    for every plan. The active prefix and passive multiplicity depend on the
    plan. This does not yet compose successive windows on a common layout. -/
-/

-- [L1692, next L1693  section]
/-
/-! ## CommonRank -/
-/

-- [L1755, next L1756  section]
/-
/-! ## FixedNetwork -/
-/

-- [L1790, next L1792  def homeStep (v : Instance K) {g w : Nat} (fit : w ≤ g) (k : Nat)]
/-
/-- The exact branch at home k, with independent phase slots, the
    opening, all upper and guard factors, and no auxiliary coordinates. -/
-/

-- [L1813, next L1815  theorem fixedFold (x : Space (Aux (W) 0 0) → K) (y : Control) (d : Nat) :]
/-
/-- Applying every actual window is the numbered home fold evaluated on
    the original input, holding the outside coordinates fixed. -/
-/

-- [L1832, next L1833  section]
/-
/-! ## LowerWrappers -/
-/

-- [L1876, next L1878  theorem executeLower (G C : A) (cc : C*C=1) (law : G*C*(G*C)=1) :]
/-
/-- Execution list (2) uses three identical live lower calls, including
    the first and last occupied-bit reversals. -/
-/

-- [L1926, next L1927  theorem executeGuard (G C h : A) (cc : C*C=1) (law : G*C*(G*C)=1) (hh : h+h=1) :]
/-
/-- Guard list of §3. All three live calls use the same positive part. -/
-/

-- [L1942, next L1943  section]
/-
/-! ## PageLocal -/
-/

-- [L1952, next L1954  theorem replaceValid (v : Instance K) (hp : 0<v.b) {p : Path}]
/-
/-- A page predecessor never exits the occupied page and register digit.
    There is no test or size constraint on the markers. -/
-/

-- [L2010, next L2012  theorem pageLocal (hp : 0<v.b) (same : sameMenu q low n f f')]
/-
/-- Cross-auxiliary equality for one complete product. Only the page
    and register coordinates have to agree, for every data entry. -/
-/

-- [L2043, next L2044  section]
/-
/-! ## SectionRead -/
-/

-- [L2057, next L2059  theorem exactWidth (pos : 0 < v.b) : 4 * Raw.width v.bits = v.bits := by]
/-
/-- An actual generated private word fills the entire register.
    Thus discarding the bits above the word does not alias active ranks. -/
-/

-- [L2082, next L2083  theorem recoverShort (s : A) (r : Ranks q) (hr : (shortChart q).ok r) (u : AllKeys w) :]
/-
/-- The last partial block uses the stored nibbles after the real ticks. -/
-/

-- [L2096, next L2098  theorem recoverKeys (t : Shorts) (u : AllKeys w) (hu : (All).ok u)]
/-
/-- Expand every key of every admitted tick. Both out-of-range portions
    of the logical bank are already blank by codec validity. -/
-/

-- [L2111, next L2112  def unpackPoint (i : Space S) : Fin ell × Ranks q × AllKeys w × Control × Nat :=]
/-
/-- Decode a logical point into its external fields, preserving its data index. -/
-/

-- [L2117, next L2118  theorem unpackSource (pos : 0 < v.b) (i : Space S) (j : Fin ell)]
/-
/-- Left inverse on the actual occupied chart, with any auxiliary complement. -/
-/

-- [L2125, next L2127  def sectionRead (src : Port.Bank K) (l : Nat) (i : Space S) : K :=]
/-
/-- Extend a physical section to a logical vector. Values off the chart
    follow the same read function and need no hypotheses. -/
-/

-- [L2142, next L2143  section]
/-
/-! ## SerialWindows -/
-/

-- [L2152, next L2153  theorem invoices (xs : List (Box K k m g)) :]
/-
/-- Both invoices count occurrences, including repeated boxes. -/
-/

-- [L2161, next L2163  def Implements (k m g : Nat) (c : K) (J : Nat) (rate : Nat → Nat)]
/-
/-- Only live data rows and live control ranks are observed. Equality outside
    the bank is never assumed when connecting adjacent programs. -/
-/

-- [L2172, next L2173  theorem schedule (xs : List I)]
/-
/-- Compose in execution order with the same representation and list for both bills. -/
-/

-- [L2192, next L2193  theorem pages (xs : List I)]
/-
/-- Inside a single product the rightmost home acts first. -/
-/

-- [L2226, next L2227  theorem allPlans (qs : List Plan) (j : Nat)]
/-
/-- Between generated windows the head plan acts first, as in Family.applyAll. -/
-/

-- [L2281, next L2282  theorem fromIndices (qs : List Plan)]
/-
/-- The plan-index interface used by occupiedWindow. -/
-/

-- [L2298, next L2299  section]
/-
/-! ## BitWrappers -/
-/

-- [L2375, next L2377  theorem branchEval :]
/-
/-- Evaluate the actual two generated branch records, with the lower
    record used at both of its occurrences. -/
-/

-- [L2391, next L2392  section]
/-
/-! ## PlanFees -/
-/

-- [L2406, next L2407  section]
/-
/-! ## SectionRanks -/
-/

-- [L2430, next L2431  def rootChart (w : Nat) :=]
/-
/-- The actual chart in the physical ordering of outerNumber. -/
-/

-- [L2457, next L2459  theorem rootValue {g : Nat} {src : Port.Bank K} {x : Nat → Space S → K} {origin : Nat → Space S}]
/-
/-- Recover the value at any legal external rank, not only at indices
    presented as tuples of fields. -/
-/

-- [L2486, next L2487  section]
/-
/-! ## CommonSection -/
-/

-- [L2503, next L2505  def commonRep (src : Port.Bank K) (x : Nat → Space T → K) :=]
/-
/-- A logical lane encodes both the outside lane and the high auxiliary rank.
    This interface has no dependence on the current plan. -/
-/

-- [L2557, next L2559  def auxPoint (s : S) (j : Fin (labels q)) (r : Ranks q) (u : AllKeys w) :=]
/-
/-- A complete logical chart entry keeps its auxiliary coordinate
    independent of the page, register and data row. -/
-/

-- [L2580, next L2582  theorem transferBox (pos : 0<v.b) (room : rankBits v q h w ≤ g)]
/-
/-- One physical box may re-interpret every auxiliary digit, including
    the outside copy. Only the bottom page/register digit is shared. -/
-/

-- [L2610, next L2611  section]
/-
/-! ## OccupiedWindow -/
-/

-- [L2624, next L2626  def occupiedProduct (src : Port.Bank K) : Port.Bank K :=]
/-
/-- Logical action read back in the physical order. The source is arbitrary
    on every passive copy, including all external labels and private words. -/
-/

-- [L2688, next L2690  theorem occupiedWindow (n : Fin (plans u large low).length)]
/-
/-- All physical inputs for every generated window, with both metered bounds.
    Each choice of auxiliary complement may have its own program. -/
-/

-- [L2703, next L2704  section]
/-
/-! ## PhaseWrappers -/
-/

-- [L2762, next L2763  theorem onReverse :]
/-
/-- Signs act on the original terminal bits even in the lifted product. -/
-/

-- [L2805, next L2807  theorem packedGuard (x : Data (Addr r U G) K) (j : Addr r U G) (d : Nat) :]
/-
/-- The very same guard operation used in the packed product is the live
    lower call in guardRestore, at both values of the guard direction. -/
-/

-- [L2830, next L2831  section]
/-
/-! ## PlanTotals -/
-/

-- [L2836, next L2838  theorem samePlans (m b : Nat) (l : 10≤m) (hp : 0<b) (x y : Nat → Bool)]
/-
/-- The two low positions have separate occurrences, but the plan list for
    any word is determined by its last low level. -/
-/

-- [L2863, next L2864  theorem asSpan (f : Nat × Plan → Nat) (qs : List Plan) (d n : Nat)]
/-
/-- Extend the invoice with zeroes to the common count of slots. -/
-/

-- [L2921, next L2922  def keyFee (i : Nat) := atIndex (planCalls u) (plans u large (singleLow i))]
/-
/-- One true supplier per level and window. Missing windows have price zero. -/
-/

-- [L2969, next L2970  section]
/-
/-! ## ColumnReverse -/
-/

-- [L3091, next L3092  section]
/-
/-! ## CommonWindows -/
-/

-- [L3136, next L3138  theorem allWindows :]
/-
/-- All generated plans in physical execution order. Both bills use
    exactly that indexed list, including every repeated occurrence. -/
-/

-- [L3147, next L3148  section]
/-
/-! ## ForestInvoices -/
-/

-- [L3152, next L3153  def markAt (a : Nat) (flag : Bool) (low : Nat → Bool) (t : Nat) :=]
/-
/-- Replace just the current merge selector. -/
-/

-- [L3169, next L3171  def words : Nat → List (Nat → Bool)]
/-
/-- Each merge is low, high, low. The two low occurrences remain distinct
    list positions even when they select the same program. -/
-/

-- [L3223, next L3225  theorem allCalls :]
/-
/-- The exact child total on four ternary digits and all merge words.
    Connecting this list to the physical outer substitutions is separate. -/
-/

-- [L3278, next L3280  theorem allScans :]
/-
/-- Supply-compatible ordinary block count. This prices only generated
    windows. The rest of the forest still needs its own ordinary allowance. -/
-/

-- [L3297, next L3298  section]
/-
/-! ## PaidHomeFold -/
-/

-- [L3330, next L3332  def idealBranch (src : Port.Bank K) (l d k : Nat) : K :=]
/-
/-- The target has just a numbered fold of the ideal home operations.
    The high coordinate is read unchanged, independently of the plan. -/
-/

-- [L3347, next L3349  theorem paidHomeFold :]
/-
/-- No logical input witness or auxiliary starting value is required.
    Both bounds apply to the same program on the whole occupied bank. -/
-/

-- [L3371, next L3372  section]
/-
/-! ## ForestScript -/
-/

-- [L3414, next L3416  def execute : (Stage) → Port.Bank K → Port.Bank K :=]
/-
/-- The wrapper entries are physical programs. Each other entry is
    the ideal numbered fold, before substitution. -/
-/

-- [L3446, next L3447  theorem mount (xs : List (Stage)) (a : Nat)]
/-
/-- Chronology matters in the action. Only the invoice uses a permutation. -/
-/

-- [L3466, next L3469  theorem supplyFromScript (xs : List (Stage)) (a gen : Nat)]
/-
/-- The outer program still has to give the concrete chronological list,
    its kernel equality and wrapper bills. The numerical setup bound here
    is an explicit premise, not a constructor for a native generator. -/
-/

-- [L3493, next L3494  section]
/-
/-! ## PhysicalStrip -/
-/

-- [L3578, next L3579  theorem readStrip (src : Port.Bank K) (l d high : Nat) (z : (V).Strip)]
/-
/-- The same arbitrary high copy is used on every predecessor. -/
-/

-- [L3591, next L3593  theorem paidStrip :]
/-
/-- Uniform implementation for all legal strips simultaneously. The
    unused three quarters of the control bits are still occupied. -/
-/

-- ===== Submission/HalitZiyaKARTAL_15_ParallelWalshStripsAndGuards.lean (74 comments) =====

-- [L3, next L6  section]
/-
/-! # 15 · Parallel strips, Walsh transforms and guards -/
-/

-- [L5, next L6  section]
/-
/-! ## SeriesData -/
-/

-- [L87, next L88  section]
/-
/-! ## NestedAction -/
-/

-- [L246, next L247  theorem packedReverse :]
/-
/-- The packed upper product is reversed by the parity of its upper direction bits. -/
-/

-- [L283, next L284  section]
/-
/-! ## ParallelAt -/
-/

-- [L351, next L352  section]
/-
/-! ## StripAddress -/
-/

-- [L401, next L402  abbrev Sections := Nat → Nat → EntryClock.Data v.Strip K]
/-
/-- Unrestricted logical data per lane and high copy. -/
-/

-- [L426, next L427  section]
/-
/-! ## WalshIdentity -/
-/

-- [L428, next L431  namespace EntryClock.EarlyWalsh]
/- Early binary controls. One call on 2w bits, with polarization undone by
   exchanging its two w-bit halves. Neither this identity nor the layer
   interpretation requires division by anything besides 2. -/

-- [L489, next L490  def W (n : Nat) (x : Nat → K) (t : Nat) : K :=]
/-
/-- The unnormalized Walsh matrix on n simultaneous binary coordinates. -/
-/

-- [L513, next L514  section]
/-
/-! ## WalshScript -/
-/

-- [L530, next L531  theorem expandLive (xs : List (Step A)) (f : Low → List (Step A)) (g : Low → List Low)]
/-
/-- Local expansion retains all occurrences, including duplicate words. -/
-/

-- [L606, next L608  def script (p : Nat) :=]
/-
/-- Chronological positive-call projection. Signed or diagonal companions of
    the merge, guard, upper and initial substitution are separate. -/
-/

-- [L646, next L647  section]
/-
/-! ## ParallelSigned -/
-/

-- [L719, next L720  section]
/-
/-! ## StripMove -/
-/

-- [L736, next L738  def gather (hp : 0<v.b) (room : trackBits v h ≤ g) : Port.Box K (2*g) (2^g) g where]
/-
/-- One ordinary row. An entry has one predecessor and one scalar
    coefficient. Its source uses the same high copy and the same data row. -/
-/

-- [L775, next L776  section]
/-
/-! ## WalshBox -/
-/

-- [L780, next L782  structure Order (g : Nat) where]
/-
/-- The chosen controls occupy the low 2w bits in packed order. The
    physical array need not be in that order at either end of the layer. -/
-/

-- [L829, next L830  theorem truncSign (w x y : Nat) :]
/-
/-- Only low 2w bits contribute. -/
-/

-- [L866, next L868  def box (a : Admitted g w) (p : Order g) (z : Nat) (scale : K) :]
/-
/-- Gathering and pre-chirp share the child row. The scatter row also
    performs the half exchange, final chirp and chosen normalization. -/
-/

-- [L926, next L927  section]
/-
/-! ## ParallelWrap -/
-/

-- [L994, next L995  section]
/-
/-! ## StripFold -/
-/

-- [L1061, next L1062  section]
/-
/-! ## WalshTensor -/
-/

-- [L1097, next L1099  def tensor (half : K) (back : Bool) : Nat → (Nat → K) → Nat → K]
/-
/-- Tensor evaluated one binary coordinate at a time, using the literal
    2x2 operators from the chronological merge and guard expressions. -/
-/

-- [L1130, next L1131  section]
/-
/-! ## ParallelSeven -/
-/

-- [L1212, next L1213  section]
/-
/-! ## StripSigns -/
-/

-- [L1257, next L1258  section]
/-
/-! ## WalshWidth -/
-/

-- [L1263, next L1265  theorem admission {u b m i : Nat} (base : 10≤m) (lo : 2^(8*m) ≤ b)]
/-
/-- At height i, there are two controls per unit of paired width, across all
    homes. The aligned child call reserves a further two bits per unit. -/
-/

-- [L1336, next L1337  section]
/-
/-! ## ParallelPages -/
-/

-- [L1368, next L1369  theorem pageStrip (hs : List Nat) (nd : hs.Nodup) (x : Data v.Strip K) :]
/-
/-- Four simultaneous signed pulls separated by exactly three passes of the numbered home fold. -/
-/

-- [L1383, next L1384  section]
/-
/-! ## WalshInvoice -/
-/

-- [L1450, next L1452  def merged (place : Nat → Low → Order (G)) (i : Nat) (l : Low) (back : Bool) : (Box) :=]
/-
/-- The packed order is selected independently for each merge word and the
    guard. The bound on i in the generated spine makes the fallback unreachable. -/
-/

-- [L1507, next L1508  section]
/-
/-! ## WalshOrder -/
-/

-- [L1559, next L1561  def grouped : Pack (Private X q u r) where]
/-
/-- Gather all existing guard bits, leaving the page, upper, terminal and
    higher external coordinates as passive data. -/
-/

-- [L1599, next L1600  section]
/-
/-! ## ParallelPacking -/
-/

-- [L1665, next L1666  section]
/-
/-! ## ScriptBlock -/
-/

-- [L1719, next L1720  section]
/-
/-! ## WalshStrip -/
-/

-- [L1814, next L1815  section]
/-
/-! ## WalshUpper -/
-/

-- [L1831, next L1832  def upperProgram := expand (Spine) upper]
/-
/-- As in program, with the complete upper wrapper at each guard leaf. -/
-/

-- [L1876, next L1877  section]
/-
/-! ## ParallelUppers -/
-/

-- [L1945, next L1946  section]
/-
/-! ## WalshGuard -/
-/

-- [L2021, next L2024  theorem actualGuard (back : Bool) (x : Port.Bank K) (l d high : Nat)]
/-
/-- At the actual clock dimensions, on the same physical page strip, every
    occupied guard is transformed once. Page, upper, forest and high fields
    are held fixed. This includes both directions of the guard Walsh. -/
-/

-- [L2041, next L2042  section]
/-
/-! ## ParallelLift -/
-/

-- [L2099, next L2100  section]
/-
/-! ## WalshFocus -/
-/

-- [L2196, next L2197  section]
/-
/-! ## ParallelNine -/
-/

-- [L2227, next L2229  theorem upperStrip (hs : List Nat) (nd : hs.Nodup) (x : Data v.Strip K) :]
/-
/-- The second simultaneous substitution. Every upper in every private register
    is restored by the same three calls of the simultaneous page triple. -/
-/

-- [L2245, next L2246  section]
/-
/-! ## WalshForest -/
-/

-- [L2302, next L2303  section]
/-
/-! ## PageBlocks -/
-/

-- [L2368, next L2369  section]
/-
/-! ## ParallelSandwich -/
-/

-- [L2435, next L2436  section]
/-
/-! ## WalshMerge -/
-/

-- [L2479, next L2480  section]
/-
/-! ## LiveScripts -/
-/

-- [L2556, next L2557  section]
/-
/-! ## ParallelGuard -/
-/

-- [L2636, next L2637  section]
/-
/-! ## WalshMergeEval -/
-/

-- [L2683, next L2685  theorem actualMerge (back : Bool) (x : Port.Bank K) (l d high : Nat)]
/-
/-- The private registers vary only at the parent controls of height i.
    The external index high includes the page field. -/
-/

-- [L2708, next L2709  section]
/-
/-! ## PaidUpper -/
-/

-- [L2730, next L2732  theorem payRepeated (xs : List (Stage)) (n a : Nat)]
/-
/-- Any homogeneous list of leaves with its concrete signed rows. Each
    occurrence is paid, even when several have the same selector. -/
-/

-- [L2776, next L2777  section]
/-
/-! ## ParallelGuardWaves -/
-/

-- [L2825, next L2826  section]
/-
/-! ## ParallelCanonical -/
-/

-- [L2910, next L2911  section]
/-
/-! ## PricedProjection -/
-/

-- [L2964, next L2966  def projection : List (Stage) := EarlyWalsh.upperProgram inv u large place]
/-
/-- This projection includes the physical page and upper rows. It omits
    the outer signed and diagonal rows, so only its bills are used here. -/
-/

-- [L2993, next L2994  section]
/-
/-! ## ParallelCompress -/
-/

-- [L3053, next L3054  section]
/-
/-! ## ParallelTwentySeven -/
-/

-- [L3107, next L3109  theorem guardStrip (hs : List Nat) (nd : hs.Nodup) (x : Data v.Strip K) :]
/-
/-- All guards of all upper words of all homes, with the two simultaneous
    Walsh factors and the three nine-pass calls. -/
-/

-- [L3122, next L3123  section]
/-
/-! ## ParallelFactor -/
-/

-- [L3187, next L3188  section]
/-
/-! ## ParallelWalsh -/
-/

-- [L3256, next L3257  section]
/-
/-! ## ParallelStrip -/
-/

-- [L3323, next L3324  section]
/-
/-! ## ParallelBranch -/
-/

-- [L3331, next L3333  def terminalStep (k : Nat) (x : Data v.Strip K) : Data v.Strip K :=]
/-
/-- Terminal action on every guard word, with page, upper, and guard bits preserved.
    Coordinates are packed only at the boundary. -/
-/

-- [L3383, next L3384  section]
/-
/-! ## StripDiagonal -/
-/

-- [L3427, next L3428  section]
/-
/-! ## GuardScalars -/
-/

-- [L3479, next L3480  section]
/-
/-! ## GuardProgram -/
-/

-- [L3512, next L3513  def guardProgram : List (Stage) :=]
/-
/-- Chronological guard schedule, including the ordinary companions of both Walsh calls. -/
-/

-- [L3544, next L3545  section]
/-
/-! ## PricedGuards -/
-/

-- [L3576, next L3578  def guards : List (Stage) := EarlyWalsh.expand (X) (guardProgram inv u large)]
/-
/-- Concrete guard programs in every leaf of the merge Walsh schedule.
    Merge and outer signed companions still need to be inserted. -/
-/

-- ===== Submission/HalitZiyaKARTAL_16_WindowConstructionAndBudget.lean (41 comments) =====

-- [L3, next L6  section]
/-
/-! # 16 · Window construction and the active budget -/
-/

-- [L5, next L6  section]
/-
/-! ## BuildRoutes -/
-/

-- [L7, next L8  namespace EntryClock.Instance.Ribbon]
-- PrivateRim

-- [L54, next L55  namespace EntryClock.Instance.Ribbon]
-- PrivateRimGrid

-- [L93, next L94  section]
/-
/-! ## ExplicitUncut -/
-/

-- [L155, next L157  set_option maxHeartbeats 520000 in]
/- At every positive height, the actual uncut interval, pins and Horner
rows run on the same external bank. Both prices are normalized separately. -/

-- [L184, next L185  section]
/-
/-! ## GlobalSupply -/
-/

-- [L191, next L192  def threshold (a : Nat) := 2^(2^a)]
/-
/-- At or above 2^(2^a), the dyadic exponent j of w satisfies lg j ≥ a. -/
-/

-- [L207, next L209  structure Builder (inv : Division K) where]
/-
/-- The program field can be instantiated directly by an explicit builder.
    The proof of correctness is only requested on the large dyadic branch. -/
-/

-- [L224, next L226  def program (w : Nat) : Plan K w :=]
/-
/-- A total width-indexed family. Rows.Raw.choose discards the default
    branch below the cutoff. Non-dyadic widths are not recursive calls. -/
-/

-- [L279, next L280  section]
/-
/-! ## ActiveBudget -/
-/

-- [L336, next L338  theorem paddedSetup (big : 20≤B) (c d total : Nat) (hc : c≤Z) (hd : d≤Z)]
/-
/-- A fixed polynomial in the small table size can be spent separately
    for every rank of the padded control bank. -/
-/

-- [L351, next L352  section]
/-
/-! ## BuildLevel -/
-/

-- [L353, next L354  namespace EntryClock.Instance.Ribbon]
-- PrivateRimGate

-- [L403, next L404  namespace EntryClock.Instance.Ribbon]
-- PrivateRimFive

-- [L467, next L468  section]
/-
/-! ## BuilderSpine -/
-/

-- [L476, next L478  def Checked (k m g : Nat) (c : K) (J : Nat) (rate : Nat → Nat)]
/-
/-- Only live data rows and live control ranks are observed. Equality outside
    the bank is never assumed when connecting adjacent programs. -/
-/

-- [L505, next L506  def checkedPlans : (qs : List Plan) → (j : Nat) →]
/-
/-- Index the tail directly, without choosing witnesses from membership proofs. -/
-/

-- [L539, next L540  section]
/-
/-! ## ActiveCutoff -/
-/

-- [L544, next L545  def limit (c d : Nat) := threshold (max (2^80) (max c d))]
/-
/-- Fix the implementation and its bounds before setting the cutoff. -/
-/

-- [L588, next L589  section]
/-
/-! ## BuildSend -/
-/

-- [L664, next L665  section]
/-
/-! ## BuilderSupply -/
-/

-- [L705, next L706  def checkedMount (xs : List (Stage)) (a : Nat)]
/-
/-- Chronology matters in the action. Only the invoice uses a permutation. -/
-/

-- [L725, next L728  def checkedSupply (xs : List (Stage)) (a gen : Nat)]
/-
/-- The outer program still has to give the concrete chronological list,
    its kernel equality and wrapper bills. The numerical setup bound here
    is an explicit premise, not a constructor for a native generator. -/
-/

-- [L752, next L753  section]
/-
/-! ## BuildTail -/
-/

-- [L763, next L765  def Mesh.PlansData (R scan child depth : Nat) := ∀ (p : Path) j, p.length+(j+1)=depth →]
/-
/-- Nonempty opposite banks are requested only at child height at least seven.
    The threshold hypotheses hold for the parent d before either gate is selected. -/
-/

-- [L869, next L870  section]
/-
/-! ## BuilderHeight -/
-/

-- [L928, next L929  section]
/-
/-! ## LinearSupply -/
-/

-- [L979, next L980  section]
/-
/-! ## BuildCenter -/
-/

-- [L1082, next L1083  section]
/-
/-! ## BuildSiblings -/
-/

-- [L1142, next L1144  def ProductData (R depth : Nat) :=]
/-
/-- One complete, unmasked program per smaller subtree. No gate, frozen position
    or copied program is an input. The phase addresses are the original ones. -/
-/

-- [L1166, next L1167  section]
/-
/-! ## BuildStreams -/
-/

-- [L1261, next L1262  section]
/-
/-! ## BuilderWindow -/
-/

-- [L1285, next L1287  def BuiltWindow (mem : q ∈ Forest.plans v.m v.b low v.large hp) :=]
/-
/-- One complete product expressed in the units used by Meter.Supply.
    Each transfer and each smaller call is inside the two bills. -/
-/

-- [L1325, next L1326  section]
/-
/-! ## BuildPaidLayer -/
-/

-- [L1431, next L1432  section]
/-
/-! ## BuildSmall -/
-/

-- [L1445, next L1447  def transportData {A B : Op K (Space S)} {fee cost : Nat}]
/-
/-- Relocating a whole body needs no new rows. Translation pulls back the
    data coordinate only, so the same argument works for every control mask. -/
-/

-- [L1525, next L1526  section]
/-
/-! ## BuilderPadded -/
-/

-- [L1603, next L1604  section]
/-
/-! ## BuildPricedLayer -/
-/

-- [L1711, next L1712  section]
/-
/-! ## BuilderWindows -/
-/

-- [L1829, next L1830  section]
/-
/-! ## BuilderHomes -/
-/

-- ===== Submission/HalitZiyaKARTAL_17_SignedSweepsAndForestAscent.lean (53 comments) =====

-- [L3, next L6  section]
/-
/-! # 17 · Signed sweeps and the ascent through the forest -/
-/

-- [L5, next L6  section]
/-
/-! ## AscentAtom -/
-/

-- [L73, next L74  section]
/-
/-! ## ScriptModel -/
-/

-- [L97, next L99  theorem locality (xs : List (Stage)) {x y : Port.Bank K} (e : (Same) x y) :]
/-
/-- Congruence for an entire list, even when the list contains ideal
    calls. A single compiled box witnesses the congruence. -/
-/

-- [L137, next L138  section]
/-
/-! ## WalshPair -/
-/

-- [L182, next L183  section]
/-
/-! ## AscentGrid -/
-/

-- [L225, next L226  section]
/-
/-! ## AscentTree -/
-/

-- [L280, next L281  section]
/-
/-! ## GuardModel -/
-/

-- [L359, next L360  section]
/-
/-! ## SeedFrame -/
-/

-- [L437, next L438  section]
/-
/-! ## WalshHits -/
-/

-- [L467, next L468  section]
/-
/-! ## WalshLift -/
-/

-- [L473, next L475  def Acts (half : K) (back : Bool) (p : Pack X) (a : Local K J) (embed : X → J) : Prop :=]
/-
/-- On the selected control coordinates, the logical operator is exactly
    the dyadic Walsh tensor. The embedding fixes all pass-through data. -/
-/

-- [L513, next L515  structure Layout (s n : Nat) (slots : Fin n → X → J) (f : (Fin n → X) → Nat → J) : Prop where]
/-
/-- Layout of a complete interval inside a stream. Values outside the
    interval are passive, including the shared page and any high copies. -/
-/

-- [L587, next L588  section]
/-
/-! ## AscentGridMul -/
-/

-- [L674, next L675  section]
/-
/-! ## AscentWord -/
-/

-- [L778, next L779  section]
/-
/-! ## AtomDisplay -/
-/

-- [L875, next L876  section]
/-
/-! ## LeafFrame -/
-/

-- [L960, next L961  section]
/-
/-! ## WalshGang -/
-/

-- [L1020, next L1021  section]
/-
/-! ## AscentStep -/
-/

-- [L1073, next L1074  section]
/-
/-! ## AscentPhase -/
-/

-- [L1147, next L1148  section]
/-
/-! ## AtomWalsh -/
-/

-- [L1250, next L1251  section]
/-
/-! ## LeafSweep -/
-/

-- [L1305, next L1306  section]
/-
/-! ## WalshHomes -/
-/

-- [L1369, next L1370  section]
/-
/-! ## AtomFocus -/
-/

-- [L1377, next L1378  def pointwise (half : K) (back : Bool) (z : Local K a.X) :=]
/-
/-- One logical operator acts only on the specified parent bits. -/
-/

-- [L1422, next L1423  section]
/-
/-! ## SweepTwists -/
-/

-- [L1479, next L1480  section]
/-
/-! ## WalshRead -/
-/

-- [L1541, next L1542  section]
/-
/-! ## AscentAll -/
-/

-- [L1607, next L1608  section]
/-
/-! ## AtomWalshBridge -/
-/

-- [L1666, next L1668  theorem walsh (fit : a.width U G q ≤ g) (ad : Admitted g w)]
/-
/-- Every live physical rank matches the nested product over all occupied
    controls of the focused logical operator. No padding assumptions on x. -/
-/

-- [L1697, next L1698  section]
/-
/-! ## LeafExecution -/
-/

-- [L1730, next L1731  section]
/-
/-! ## WalshBridge -/
-/

-- [L1743, next L1745  theorem guardWalsh (x : Sections (V)) (b : Bool) :]
/-
/-- Genuine positive child call on the physical bank, equal at every live
    rank to the nested logical wave on the occupied guard coordinates. -/
-/

-- [L1759, next L1760  section]
/-
/-! ## AscentBand -/
-/

-- [L1827, next L1828  section]
/-
/-! ## AtomSigned -/
-/

-- [L1881, next L1883  def signBox (k : Nat) : Port.Box K k (2^g) g where]
/-
/-- A single ordinary row realizes the simultaneous product of signs and
    movement at all terminal positions. -/
-/

-- [L1924, next L1925  section]
/-
/-! ## GuardClose -/
-/

-- [L1998, next L1999  theorem paidGuard :]
/-
/-- The full physical guard block evaluated on arbitrary occupied input. -/
-/

-- [L2012, next L2013  section]
/-
/-! ## AscentFree -/
-/

-- [L2084, next L2085  section]
/-
/-! ## GuardInterface -/
-/

-- [L2141, next L2142  section]
/-
/-! ## SweepProgress -/
-/

-- [L2147, next L2148  def OnData (a : Local K X) (f : (Nat → K) → Nat → K) : Prop :=]
/-
/-- A local transform with all coordinates except the data lane fixed. -/
-/

-- [L2240, next L2241  section]
/-
/-! ## AscentPhysical -/
-/

-- [L2303, next L2304  section]
/-
/-! ## SweepKernel -/
-/

-- [L2354, next L2356  theorem finalSweep (m b h : Nat)]
/-
/-- Every strip coordinate sees one contiguous sweep of all g pairs.
    The guard and upper lists are reversed and the home list is forward. -/
-/

-- [L2373, next L2374  section]
/-
/-! ## AscentWidth -/
-/

-- [L2421, next L2422  section]
/-
/-! ## SweepDisplay -/
-/

-- [L2455, next L2456  section]
/-
/-! ## SweepLift -/
-/

-- [L2517, next L2518  section]
/-
/-! ## AscentStepModel -/
-/

-- [L2569, next L2570  section]
/-
/-! ## SweepFinal -/
-/

-- [L2627, next L2628  section]
/-
/-! ## AscentJoin -/
-/

-- [L2668, next L2669  section]
/-
/-! ## AscentRun -/
-/

-- [L2724, next L2725  section]
/-
/-! ## AscentJoinBill -/
-/

-- ===== Submission/HalitZiyaKARTAL_18_ForestAssemblyAndRecursiveCost.lean (33 comments) =====

-- [L4, next L7  section]
/-
/-! # 18 · Product dispatch, forest assembly and recursive cost -/
-/

-- [L6, next L7  section]
/-
/-! ## ExplicitLong -/
-/

-- [L133, next L134  section]
/-
/-! ## ExplicitDispatch -/
-/

-- [L221, next L223  def explicitDispatch (widthEq : v.b = Rate.lg u) (hg : 0 < h)]
/-
/-- The generated window determines the short or long execution. Only the long
branch uses smaller complete products, and only at the reached positive heights. -/
-/

-- [L254, next L255  section]
/-
/-! ## ExplicitProduct -/
-/

-- [L292, next L294  def explicitProduct (hg : 0<h) (hel : 0<ell) :]
/-
/-- Specialize the product to the generated plan, common memory, exact tape
widths and network. The long branch requests only reached frozen slices. -/
-/

-- [L320, next L321  section]
/-
/-! ## ExplicitChildren -/
-/

-- [L358, next L360  def explicitChildren (hg : 0<h) (hel : 0<ell) :]
/-
/-- The generated parent uses one complete program per smaller subtree.
    No mask predicate, rank bijection, or page restriction is a premise. -/
-/

-- [L379, next L380  section]
/-
/-! ## ExplicitAcross -/
-/

-- [L417, next L419  def explicitAcross (hg : 0<h) (hel : 0<ell)]
/-
/-- Strong induction on height. The only translation hypothesis concerns
    individual pages on the actual network. No child program is assumed. -/
-/

-- [L450, next L451  section]
/-
/-! ## ExplicitPages -/
-/

-- [L488, next L490  def explicitPages (hg : 0<h) (hel : 0<ell) :]
/-
/-- The actual generated product. The smaller product, bank splitting and
    translation obligations have all been discharged for this construction. -/
-/

-- [L507, next L508  section]
/-
/-! ## LeadBox -/
-/

-- [L587, next L588  section]
/-
/-! ## AscentFork -/
-/

-- [L661, next L662  section]
/-
/-! ## LeadEnd -/
-/

-- [L729, next L730  section]
/-
/-! ## BuildLayers -/
-/

-- [L814, next L815  section]
/-
/-! ## ForestKernel -/
-/

-- [L869, next L870  section]
/-
/-! ## LayerBill -/
-/

-- [L955, next L956  section]
/-
/-! ## ForestBill -/
-/

-- [L1041, next L1042  section]
/-
/-! ## BuilderGlobal -/
-/

-- [L1048, next L1050  def RowSource :=]
/-
/-- A height source emits one actual program for each generated window.
    The window index is in its finite plan list. -/
-/

-- [L1063, next L1065  def buildForest : Global.Builder inv where]
/-
/-- The constructor emits the rows independently of the
    proposition asserting that some box exists. -/
-/

-- [L1090, next L1091  section]
/-
/-! ## PairedComplete -/
-/

-- [L1097, next L1100  theorem available : Global.Pointwise inv := by]
/-
/-- The full chronological script and all three row invoices give
    the required supply for every large dyadic exponent. The setup
    argument reserves the full allowance for native generation. -/
-/

-- [L1115, next L1117  theorem pairedComplete (w fuel : Nat) (dy : Rows.dyadic w) (room : w<fuel)]
/-
/-- Recursive tape theorem, including both the answer and total
    accounting cost at 56. Native machine realization is separate. -/
-/

-- [L1130, next L1131  section]
/-
/-! ## BuilderActual -/
-/

-- [L1156, next L1158  def explicitHeight (en : v.Encoded low) :]
/-
/-- The actual root and the least dyadic label count. Rows, sources, cube
    constants, all subtrees, and their phase addresses are internal. -/
-/

-- [L1174, next L1175  section]
/-
/-! ## BuilderRows -/
-/

-- [L1181, next L1183  def rowSource : RowSource inv := by]
/-
/-- Produce one root product for every plan using the actual phase
    layout, chart, cube constants and pricing parameters. -/
-/

-- [L1207, next L1208  section]
/-
/-! ## BuilderComplete -/
-/

-- [L1213, next L1215  def explicitChosen := Rows.Raw.choose (inv.inv 1) Global.cutoff (explicitRows inv)]
/-
/-- The chosen family uses a direct recipe below the cutoff and the
    explicit builder (with all subtrees constructed) above it. -/
-/

-- [L1240, next L1241  section]
/-
/-! ## RunRecipe -/
-/

-- [L1264, next L1266  def runRecipe (w : Nat) : Rows.Recipe K :=]
/-
/-- The huge cutoff occurs only in erased proofs. The runtime test is
    two bit-length computations followed by a comparison with 2^80. -/
-/

-- ===== Submission/HalitZiyaKARTAL_19_NativeMachineAndWordCosts.lean (21 comments) =====

-- [L6, next L9  section]
/-
/-! # 19 · Native machine and word costs -/
-/

-- [L8, next L9  section]
/-
/-! ## Submission.WordBench -/
-/

-- [L439, next L440  def Small (B F : ι → Nat) : Prop := ∃ d : Nat, ∀ i, F i ≤ (B i + 2)^d]
/-
/-- A uniform degree for the entire input family. -/
-/

-- [L485, next L486  def Dom (W F : ι → Nat) : Prop := ∃ c : Nat, ∀ i, F i + 1 ≤ c * (W i + 1)]
/-
/-- One rate pays the work and setup on every input. -/
-/

-- [L681, next L682  structure Bank (r : Port) (ι : Type U) where]
/-
/-- Resource assumptions and the actual handler for each input. -/
-/

-- [L699, next L701  inductive Able (m : Bool) (b : Bank r ι) (s t : Ty)]
/-
/-- A single program, work rate and degree must cover all inputs.
    The rate pays for setup and ordinary work. Extra work is charged once. -/
-/

-- [L707, next L708  def Can (m : Bool) (B : ι → Nat) (s t : Ty)]
/-
/-- In graded mode one exponent applies to the entire family of work budgets. -/
-/

-- [L962, next L963  private theorem contract (op : Nat → Nat → Nat) (limit : ∀ x y, op x y ≤ x)]
/-
/-- Contracting binary operations inherit the degree of their left input. -/
-/

-- [L1020, next L1021  private def attachDuring (b : Bench m ι) (n : ι → Nat) (t : Ty)]
/-
/-- Reuse the outer environment at each iteration and append its local data. -/
-/

-- [L1167, next L1168  section]
/-
/-! ## Submission.EngineCost -/
-/

-- [L1278, next L1279  private abbrev activeRadix {l : ι → Nat} (r : ι → Axes) (d : During l) : Nat :=]
/-
/-- The scan position selects the active radix before any inner indexing. -/
-/

-- [L1697, next L1698  section]
/-
/-! ## Submission.CostCalculus -/
-/

-- [L1953, next L1954  abbrev Plan.Task (P:Plan scale) (m:Bool) (N L:Nat→Nat) {X:Type}]
/-
/-- The work invoice and the result tape may use different lengths. -/
-/

-- [L2403, next L2404  section]
/-
/-! ## Submission.WorkModulus -/
-/

-- [L2650, next L2651  def steps (a : Nat) := 2^((a+1)/2)]
-- The first iterate at most one is counted, then the sum stops.

-- [L2668, next L2669  section]
/-
/-! ## Submission.JointRate -/
-/

-- [L3777, next L3778  section]
/-
/-! ## Submission.SparseWalsh -/
-/

-- [L4154, next L4156  theorem rollingCharged {work G V:ι→Nat} (task : ι → Row → Row) (dest : ι → Row → Row)]
/- Gather and execute a child on each row. The legacy rate interface
   specializes this operation to zero direct child work. -/

-- [L5047, next L5048  section]
/-
/-! ## Submission.Hinge -/
-/

-- [L5778, next L5779  section]
/-
/-! ## Submission.SpinPlan -/
-/

-- [L6965, next L6966  section]
/-
/-! ## Submission.BareRadial -/
-/

-- ===== Submission/HalitZiyaKARTAL_20_ClockChartsAndTensorAxes.lean (66 comments) =====

-- [L4, next L7  section]
/-
/-! # 20 · Clock charts and tensor axes -/
-/

-- [L6, next L7  section]
/-
/-! ## Submission.PencilData -/
-/

-- [L638, next L639  section]
/-
/-! ## FiniteRows -/
-/

-- [L649, next L651  theorem choose {ι : Type u} {r : Port} {bank : Bank r ι} {k W Z : ι → Nat} {s t : Ty}]
/- A bounded runtime index can select from finitely many native programs.
   Every branch is charged to the same fixed additive constant. -/

-- [L781, next L782  section]
/-
/-! ## Submission.Q64Install -/
-/

-- [L938, next L939  structure Plan (κ : Type) where]
/-
/-- Finite labels for the tasks sharing a paid recursion. -/
-/

-- [L1087, next L1088  section]
/-
/-! ## MarkClock -/
-/

-- [L1102, next L1107  def scale (r:Nat) : Nat → σ.K]
/- Clock-free truncated exponential for an indexed sum of raising operators.
   The strict prefix recurrence is the dense part, separated from
   both compact streams.
   The proof identifies each first difference with a scaled Native2 sweep. -/

-- [L1106, next L1107  def scale (r:Nat) : Nat → σ.K]
/-
/-- Inverse product of the j consecutive factors starting at r + 1. -/
-/

-- [L1143, next L1145  def stream (r:Nat) : Nat→Op]
/-
/-- In a forward run of length t, r=t-j is the number of steps left.
    The recursive definition traverses exactly one diagonal of the (r,j) table. -/
-/

-- [L1172, next L1174  private def degree (r j:Nat):Op:=scale r j • partialSweep X E (r+j) j]
/- One partial binomial expansion gives the moving degree and the
   first difference of the strict prefix. -/

-- [L1207, next L1210  structure Slots (m:Nat) where]
/-
/-- A local criterion for simultaneous marked exponentiation.
    X_i=½(E_aa(i)-E_bb(i)) U_i and M_i=E_ab(i) satisfy these laws
    when different slots commute and U_i ignores the exterior registers. -/
-/

-- [L1265, next L1270  theorem streamPaid {A:ι→Op} {W:ι→Nat}]
/-
/-- A single timed loop computes the strict prefix and its degree
    correction against a compact operator A. On input v, the two left
    accumulators finish at prefix(v)+degree(Av) and degree(v). The two
    right powers feed both and a running prefix of exterior terms.
    Each tick runs X four times and E twice. -/
-/

-- [L1368, next L1371  open Pro8.JordanWigner (generator)]
/- An occupied exterior return.
   One skew bank is used only at the endpoint. W_i may already include
   its full payload, so no skewed generator is needed inside the tick. -/

-- [L1383, next L1386  namespace Ladder]
/- Rotate a product of binary phases into translations by a polynomial
   in one commutator. p (j+1) collects the terms with j translations.
   Keeping the zero coefficient p 0 simplifies the boundary law. -/

-- [L1458, next L1460  def Table (A B:ι→Op) (d:Nat) (P:Nat→ι→Op):Prop:=]
/- P stores successive Horner tails in the left argument. Each row
   must be a pointwise expression in the right powers of A after B. -/

-- [L1580, next L1583  theorem horner (d:Nat) (hw:Small bank.B N) (a:Executes mode cl bank N head A R F)]
/- Right powers are built once and kept as a typed stack. The left
   Horner pass then consumes the stack without recomputing any power.
   Degree d uses d right and d left calls, and d+1 diagonal scans. -/

-- [L1633, next L1635  def across (A:Nat→Op):Nat→Op]
/- Build each slice as a circuit of commuting two-bit operations.
   The full-width circuit is identified with K on the Walsh basis. -/

-- [L1650, next L1652  def filtered (p f A:Nat):Op:=T p f+Y f A*T p f*Y f A]
/- Project away only the highest bit of the second half. The exterior
   clock will annihilate the unwanted constant term of the first half. -/

-- [L1714, next L1718  def polarity (x i:Nat) : σ.K := if x.testBit i then 1 else -1]
/- The four-way tree, with signed address routing.
A source-count commutator retains and orients the matching parents.
Conjugating by the matching involution adds exactly the child bit flip.
The two gauges supply the intervening signs. -/

-- [L1858, next L1859  section]
/-
/-! ## ShortMark -/
-/

-- [L1871, next L1873  section]
/- Only the matching source bits are needed. Their table gives the
   two XOR masks and the commutator weight in the same pass. -/

-- [L2039, next L2041  theorem rootTwo:CliffordCNOT.Signed mode cl bank (fun _=>2) (fun _ _=>0):=]
/- Full ordinary-cube to signed-standard reduction for Native2, including
   the width-two base, signed routing and the table setup. -/

-- [L2139, next L2141  theorem adL (M:Nat→Op) (n:Nat) (A:Op):ad (S M n) A=S (fun i=>ad (M i) A) n:=by]
/- Bilinear separation of the two brackets. Both the marker and translation
   calls below are whole sums. There is no loop over payload bits in raw. -/

-- [L2219, next L2221  def gain (p:Nat):σ.K:=2*Nat.cast p]
/- Every occupied row has the same binary parity change.
   One nonzero selector offset suffices. -/

-- [L2256, next L2258  def word (v:Nat→Bool) (n:Nat):=Hinge.pack 1 n (fun i=>if v i then 1 else 0)]
/- The last selector is all positive. All others are indexed by a position
   and a symbol. Their sum at a pair is 2(p-distance), in the base field. -/

-- [L2278, next L2280  def choose (miss:σ.K) (m Q:Nat) (code:Nat→Nat→Nat) (h a:Nat):σ.K:=]
/- Both row signs and helper coefficients use the same digit test. A
   mismatch contributes −1 in a row and 0 in a helper. -/

-- [L2341, next L2344  omit σ in]
/- The high counter determines the observer mask; the low q bits are arbitrary.
   V is a pull on rows, so t maps the output counter to an input counter. -/

-- [L2354, next L2357  structure Layout where]
/- Counter input to the X/Z construction. A single signed unit response at
   the observed payload bit suffices. The distance-p sites are unrestricted. -/

-- [L2442, next L2445  theorem adPaid (hw:Small bank.B N) (x:Executes mode cl bank N head A U F)]
/- Uniform nested loops for the two selectors. No reindexing
   of the scalar input is free; each operand is charged at every call. -/

-- [L2452, next L2455  theorem sameTape (x:Executes mode cl bank N head A U F)]
/- Includes formation of scalar factors from address words. The cost of
   conjugation, the weight diagonal and routing are explicit input prices. -/

-- [L2495, next L2496  def digit (a h i:Nat):Nat:=h/2^(a*i)%2^a]
/- Packed binary counter supports. Each live subset addresses one occupied bit. -/

-- [L2619, next L2621  def ways : Nat→Nat→Nat]
/- A transposed parity test for triple restrictions. Here the weight is an arbitrary 2^s−1.
   Pascal's table is indexed from one to keep a zero boundary column. -/

-- [L2748, next L2750  theorem observe_site {p m r:Nat} (a q i j:Nat) (hr:r<2^m):]
/- Read this actual padded address. Untouched words may contribute to
   the offset. They never contribute to the response. -/

-- [L2823, next L2824  section]
/-
/-! ## MatchedChart -/
-/

-- [L2939, next L2941  variable [σ:Venue] {mode:Bool} {ι:Type u} {B:Bench mode ι}]
/- Occupied marker masks are generated
   in time polynomial in the width, for the actual row labels. -/

-- [L3022, next L3024  structure Ready (B:Bench mode ι) (V:ι→Node):Prop where]
/- The indexed contract supports arbitrary reindexing and both dynamically
   supplied selector indices. All code words and supports are computed. -/

-- [L3110, next L3112  def s (v:Node) (j x:Nat) : Nat→σ.K]
/- Binary phase table on the helper bits. Each live mask reads one
   bit, so the table can be compiled before touching the payload. -/

-- [L3175, next L3178  def tone (r b x:Nat):σ.K:=Match.phase (Match.countBits x b+r)]
/- The oriented cube is a single ordinary cube flanked by signs. The
   period-four sequence +,+,−,− evaluates each sign from Hamming weight.
   This works over the base field without adjoining a fourth root. -/

-- [L3297, next L3299  open OAI.PowerSaving.Modulus]
/- One occupied bit at every physical site. The parity response only
   depends on the XOR displacement, so every helper row is usable. -/

-- [L3361, next L3364  open Slab]
/- Transfer the payload from any consecutive field of the wire address
to any other, preserving all unrelated wires as a reversible reindexing.
The two rotations in each direction are fused into one scalar pull. -/

-- [L3524, next L3525  section]
/-
/-! ## CheckWidth -/
-/

-- [L3549, next L3550  theorem upperBend (bound:∀y,y<2^a→∀i,i<n→W y i<2^l)]
-- Variant of Native2 BareRadial.lean / Motion.bend_all, with the cast on the upper slab.

-- [L3757, next L3760  structure Big (k:Nat):Prop where]
/- Asymmetric parent split. The marker child receives more bits but
   avoids the two indexed sweeps paid by the counter child. -/

-- [L3783, next L3786  def lit (j x:Nat):σ.K:=if x.testBit j then 1 else 0]
/- A table for sums of bit products. Both indices are computed.
   The diagonal can play the role of ordinary weight
   or occupied-control times weight. -/

-- [L3791, next L3792  theorem readings {b:Bench mode ι} {x j S:ι→Nat} (q:SpinBlock.Ready b k)]
/-
/-- The two scalar readings of a bit share the same power and quotient. -/
-/

-- [L3809, next L3811  theorem readingsPaid (q:SpinBlock.Ready (antimix mode bank head) k)]
/- The occupied clock is a sum over pairs of bits. The sign of one
   selected list is a product. Both use the same table layout. -/

-- [L3937, next L3938  theorem shearPaid [Venue.Char0] (q:SpinBlock.Ready (antimix mode bank head) k)]
/- The same skew sum drives the helper rotation and the marked shear. -/

-- [L3972, next L3975  def flag (f i:Nat):Nat:=2*f*i+f-1]
/- Assemble the actual occupied slots of the clock-free marked sweep.
   The two unused bits of each f-pair are the flag and its spectator.
   The exterior has one distinct occupied bit per slot. -/

-- [L4073, next L4075  theorem clockTwo (n:Nat) (r s:Nat→Nat):clock n r s=S (fun i=>lamp (r i)*lamp (s i)) n:=by]
/- The aggregate diagonal reads an occupied exterior times the weight of
   its own flags. Two differences isolate the raising direction. -/

-- [L4179, next L4181  theorem firstClock [Venue.Char0] {p:Nat} (hf:1≤f) (length:m*q≤p) (fit:2*f*p≤a):]
/- On an active pair the surviving operator is low + hit. Every low
   piece commutes with the clock, as do all unused child pairs. -/

-- [L4242, next L4244  def dense (m q f a t:Nat):Op:=]
/- Supply both the strict prefix and the normalized degree.
   No field factorial oracle is used. -/

-- [L4264, next L4266  def ink (a m:Nat) (x:Nat→Op):Op:=S (fun i=>mark (a+i)*x i) m]
/- Single occupied-bit marked kernels. Each payload leaves the exterior
   grades untouched, and opposite slots commute where the product is used. -/

-- [L4286, next L4288  def mass (f q i x:Nat):Nat:=Bill.total]
/- An occupied low list with independent high rows. Ranking is by
   address, and each rank keeps its entire unmodified high suffix. -/

-- [L4367, next L4369  def tally (u:Nat→Nat) (n x:Nat):Nat:=]
/- An occupied low list with independent high rows. Ranking is by
   address, and each rank keeps its entire unmodified high suffix. -/

-- [L4421, next L4423  structure Lot where]
/- An occupied low list with independent high rows. Ranking is by
   address, and each rank keeps its entire unmodified high suffix. -/

-- [L4482, next L4483  section]
/-
/-! ## Submission.GroupPrefix -/
-/

-- [L5343, next L5344  theorem PrimeList.Square.complete {x:PrimeList} {n bound:Nat} (sq:x.Square) (parity:x.vol%2=1)]
/-
/-- Complete any admissible odd grid with the smallest covering binary axis. -/
-/

-- [L5675, next L5676  section]
/-
/-! ## Submission.TensorAxis -/
-/

-- [L5683, next L5685  def plane (d:Nat)(u:F.K)(x:Tape F.K):Nat→Tape F.K]
/- One iterative dyadic engine handles the final tensor axis and the
   larger padded transforms used by the coefficient filters. -/

-- [L5795, next L5797  def strip (t:Nat)(h:Line):=Tape.tab (span t) fun j=>h ((j+2*t-span t)%t)]
/- The last two periods of the padded filter contain all lags that
   contribute to the requested outputs. Read them at inverse offsets. -/

-- [L6263, next L6265  by_cases low:∀i,t i=1]
/- A single-symbol alphabet uses the scalar header directly. The
     coefficient FFT is reserved for the general alphabet. -/

-- [L6374, next L6375  let b:Bench m ι:=⟨b.size,p w (p (a sc) (a sc)),fun i=>]
/- Generate both coefficient tapes once, before the convolution loops. -/

-- [L6558, next L6559  section]
/-
/-! ## Submission.TensorLanes -/
-/

-- [L6931, next L6932  theorem reduce (k:b.PolyWord t)(j:b.PolyWord n)(X Y:ι→Nat→Line)]
/- Sum and product both fold whole tapes, visiting each summand once. -/

-- [L7047, next L7049  let Y i:=rest (t i) (A i)]
/- The product over all conjugates is a scalar. Cache the original
     polynomial and the omitted-factor product before decoding it. -/

-- ===== Submission/HalitZiyaKARTAL_21_OuterGridsAndCubeRouting.lean (107 comments) =====

-- [L4, next L7  section]
/-
/-! # 21 · Outer grids and cube routing -/
-/

-- [L6, next L7  section]
/-
/-! ## Submission.WeightedAdjacencyClosed -/
-/

-- [L356, next L359  open Parcel PlainAxis Dual]
/- Native2 WeightedAdjacencyClosed, Staged.bunch generalized to arbitrary
   occupied multiplicities and active layers for the grid transfer in
   §8 of the marked Walsh proposal. -/

-- [L388, next L390  def orientSlot (neg:Bool) (n k:Nat):=if neg then negFiberIndex n k else k]
/- The inverse transform uses the same child scripts. Reverse the
   frequency within each occupied lane in the final CRT lookup. -/

-- [L1022, next L1023  section]
/-
/-! ## Submission.FivePrograms -/
-/

-- [L2104, next L2106  def bits (n:Nat):=((2*n-1)/(largeOddPart n).vol).log2]
/- The last CRT axis was selected as a power of two. Run it directly
   with the same dyadic engine used for coefficient convolutions. -/

-- [L2594, next L2595  section]
/-
/-! ## CompactOuterGrid -/
-/

-- [L2775, next L2777  open Nat (le_of_eq le_of_lt le_refl le_trans lt_of_le_of_lt lt_of_lt_of_le mul_le_mul]
/- Shrink a balanced CRT deck until its binary budget reaches the cutoff. -/

-- [L2783, next L2785  namespace Pro9.B10.Q64.Grid63]
/- Two fixed decks and a movable cut. Parameters depend only on the
   binary budget P. Geometric part of a balanced outer grid. -/

-- [L3005, next L3006  section]
/- RAM construction of the two prime pools and a selected radix. -/

-- [L3134, next L3136  theorem glued_safe {x y:PrimeList} (hx:Safe x.q x.l) (hy:Safe y.q y.l)]
/- The two deck prefixes and the successive grid layers both use
   disjoint prime bands, in opposite orders. -/

-- [L3361, next L3363  theorem descend (h:Valid n r) (u:i≤r) :]
/-
/-- Descending a layer preserves the remaining proof, its divisibility
    into the initial deck, and the common bound on the levels. -/
-/

-- [L3473, next L3475  theorem lengths (n r:Nat):(deck n r).l+1≤width n r ∧ width n r≤bits n r:=by]
/-
/-- Width is a product of (one plus each deck length), so it pays for
    the total number of odd axes as well as the radix mask. -/
-/

-- [L3634, next L3636  open Nat (le_of_eq le_of_lt le_refl le_trans lt_of_le_of_lt lt_of_lt_of_le mul_le_mul]
/- Build root tables and run the plate loop at all selected levels. -/

-- [L3644, next L3646  namespace OAI.PowerSaving.RAM.Bench]
/- Root projections on the common alphabet for synchronized occupied grids.
   Adapted from Native2 FivePrograms lens_prim, axisRootTone and Shop.raw. -/

-- [L3686, next L3688  namespace OAI.PowerSaving.RAM.Bench]
/- A uniform loop for noncanonical proof witnesses. The RAM carries the
   encoded state only, while dependent types track its meaning. -/

-- [L3724, next L3726  namespace Pro9.B10.Q64.Grid63]
/- Two additional scales for the original all-length CRT front end.
   The terminal primitive remains Native2's Script.plate. -/

-- [L3758, next L3760  abbrev partsTy:=Ty.p primeListTy (Ty.p Ty.w Ty.w)]
/- Each level keeps its numerical parameters on the same tape as a
   single woven festival. Its parent may reuse them at every radix. -/

-- [L3922, next L3924  theorem advance (j:b.Grid t g K o) (v:b.PolyWord fun i=>axisBudget (n i))]
/- One child program serves every admissible parent radix. Its tensor
   product has already been woven, so a lookup needs only the CRT maps. -/

-- [L3952, next L3953  let N i:=(2^W (f i))^l (f i)]
/- Restart Hall.plates over the common alphabet at this new radix. -/

-- [L4061, next L4063  def stage (n r k:Nat):=stepN (layer n (r-k))]
/- In the backward pass k counts layers of work already finished.
   The remaining forward index therefore decreases with every step. -/

-- [L4085, next L4087  namespace Pro9.B10.Q64.Grid63]
/- Construct and deliver the occupied grid on the compact Board. -/

-- [L4146, next L4148  theorem deckRead (v:b.PolyWord fun i=>axisBudget (n i)) (p:b.PolyWord r)]
/- Right fold whose endpoint and all intermediate subproblems can be
   reconstructed from only the original width and a RAM loop index. -/

-- [L4228, next L4230  have M:=(H.grain C.size).pow2 (G.span.mono fun i=>width_mask (P i).safe)]
/- Keep the common mask and decoder through the whole backwards pass.
     No symbolic coefficient needs to reconstruct its own lookup table. -/

-- [L4249, next L4251  theorem rows]
/- Compile rows from the smallest nonempty deck back to the first one.
   The input length sets the number of RAM iterations. -/

-- [L4302, next L4304  namespace Pro9.B10.Q64.Grid63.Chain]
/- Installation of arbitrarily many precomputed levels on the original Board.
   All setup is charged to polynomial work in axisBudget. -/

-- [L4376, next L4377  section]
/-
/-! ## CompactPrice -/
-/

-- [L4378, next L4382  open Nat (le_trans le_of_lt le_of_eq le_refl le_mul_of_pos_right mul_le_mul mul_le_mul_left]
/- Compact price for the streamed
   panel dimensions in R5.5.2. Ceiling logarithms follow the binary tower
   convention of Iterated.lean. The reserve of 26 makes each child fit
   one exact log step, so no separate price recurrence has to be solved. -/

-- [L4474, next L4475  def scaleBill (t:Nat):=t*mass (lg t)]
-- Kept for the independent rate comparison.

-- [L4496, next L4498  theorem growth {A:Nat} (fee:A*226≤2^66*199):]
/-
/-- Streamed panels with the reference dimension bound use a single
    child factor. The finite prefix matters only for the eventual fee. -/
-/

-- [L4520, next L4521  theorem invoice_one : invoice 1=2:=by]
/-
/-- One common allowance covers both the Walsh input and the grid bookkeeping. -/
-/

-- [L4525, next L4526  def budgetRoot (n:Nat) := (mass (lg n)).sqrt]
/-
/-- One common allowance covers both the Walsh input and the grid bookkeeping. -/
-/

-- [L4559, next L4560  section]
/-
/-! ## CompactCost -/
-/

-- [L4561, next L4564  open Nat (le_trans le_of_lt le_of_eq le_refl le_mul_of_pos_left le_mul_of_pos_right]
/- Charge Plan.total directly, using
   the same payment to bound the RAM word sizes and the finite prefix. -/

-- [L4662, next L4663  section]
/-
/-! ## CompactOuter -/
-/

-- [L4700, next L4702  open Pro9.B10.LineWalsh]
/- Charge the padded transform directly to the compact logarithm product. -/

-- [L4739, next L4740  theorem time_bound (k:GoodCut K) (h:HighBudget N) (hi:N≤2*n):]
/-
/-- The padded length contributes no extra recursive layer. -/
-/

-- [L4761, next L4762  theorem overhead (k:GoodCut K) (h:HighBudget N)]
/-
/-- A single binary budget controls both the grid and the dyadic roots. -/
-/

-- [L4777, next L4778  theorem meterBound (k:GoodCut K) (h:HighBudget N) (hi:N≤2*n)]
/-
/-- Compare every term of the actual fare against one allowance. -/
-/

-- [L4848, next L4850  open OAI.PowerSaving RAM Bench ReelKit Spectral Modulus]
/- Install the recursively balanced
   grid on the compact Board and discharge its cost for either RAM mode. -/

-- [L4871, next L4872  section]
/-
/-! ## Cyclic68 -/
-/

-- [L4947, next L4948  section]
/-
/-! ## Receiver -/
-/

-- [L4949, next L4950  open Pro9.B10 LineWalsh]
/- Exact DFT, linear convolution and cyclic convolution on one plan. -/

-- [L5043, next L5044  private theorem wireAt [Venue.Char0] (he:46≤E) (bounds:Prices d) (span:∀n,n≤N n ∧ N n≤2*n)]
/-
/-- Close preprocessing and execution together, for arbitrary output length. -/
-/

-- [L5104, next L5105  section]
/-
/-! ## TightDrop -/
-/

-- [L5115, next L5119  theorem binomial (x e n:Nat):x*(x+e)^n≤x*x^n+n*(e*(x+e)^n):=by]
/- A sharper fixed exponent for the last logarithm. The 17 extra
   bits from childDrop are a fixed additive change at every step.
   Absorb them once on a parameter tail instead of weakening the
   asymptotic ratio of 1/2 to 3/4. -/

-- [L5144, next L5147  def repairB:Nat:=256^2]
/- Price the existing Halo.repair controller with the new panel widths.
   The allowance multiplier is independent of the controller's setup
   constant, scalar coefficient, exponent, paint and mode. -/

-- [L5164, next L5166  inductive Kind where | walsh | sign | pencil]
/- Three jobs on a single typed RAM socket. The unweighted middle pencil costs one
   panel invocation, not a complete repair. -/

-- [L5193, next L5195  def horner (P U:Op) (c:Nat):Nat→Op]
/- The compact tail and the missing low-input to high-output rectangle.
   Only the flag coordinates are transposed. -/

-- [L5213, next L5215  theorem reverseHorner (P U:Op) (c n:Nat):]
/- Exact triangular tails for the compact sweep. The same coefficient
   chain works on either side of a projection. -/

-- [L5283, next L5284  theorem commuteAdd (h:Commute A B) (k:Commute A C):Commute A (B+C):=by]
/- Single-flag identities for the restricted sweep. -/

-- [L5347, next L5350  def Site (f i:Nat) (A:Op):Prop:=∀{C:Op},Commute C (lamp (flag f i))→]
/- Raise one-bit identities to a whole interval of commuting sites. -/

-- [L5348, next L5350  def Site (f i:Nat) (A:Op):Prop:=∀{C:Op},Commute C (lamp (flag f i))→]
/-
/-- A site acts inside the algebra generated by its lamp, toggle and hit,
    expressed by preservation of their common commutant. -/
-/

-- [L5441, next L5443  theorem termNil (X:Op)(j:Nat)(e:X^j=0):term X j=0:=by]
/- Exponential of a commuting sum of square-zero directions, with
   exact scalar coefficients. -/

-- [L5506, next L5508  theorem comboInv (hf:1≤f) (q i:Nat):combo f q i*combo f q i=1:=by]
/- The direct flag identity avoids enumeration over incidences.
   The same calculation gives the three-shear return. -/

-- [L5634, next L5636  def clip (f q i s:Nat):Op:=diag (fun x=>if mass f q i x<s then 1 else 0)]
/- Open balls include the empty projection at zero. The same shift
   therefore handles the two end faces as well as the interior. -/

-- [L5839, next L5841  theorem acrossFlip (g:Nat→Nat) {n s:Nat} (h:n≤s) (x:Line) (t:Nat):]
/- A staggered flag list is tabulated once. Its simultaneous toggle costs
   one pass, even when the list itself is much longer than the degree. -/

-- [L5934, next L5936  theorem lowerMark (i:Nat):lower i*mark i=void i:=(returnPair (flipLamp i) (flipInv i)).2]
/- A two-state occupied return. The Jordan-Wigner bank is used once
   at the end of the sweep. -/

-- [L5973, next L5976  structure Budget (mode:Bool) (cl:Paint) (bank:Bank port ι) (N:ι→Nat)]
/- Common work envelope for a finite program. Composition preserves that
   envelope via Dom with explicit constant factors. The recursive fee is
   an exact pointwise bound at each composition. -/

-- [L6046, next L6049  theorem adMatch (h:Apart m x y):ad (S x m) (S y m)=S (fun i=>ad (x i) (y i)) m:=by]
/- A single occupied bit suffices for each marked slot. The cheap
   factors enter through one projection, and the sandwich through a
   double commutator. -/

-- [L6165, next L6166  theorem acrossInv (h:Apart m g g) (z:∀j<m,g j*g j=1):]
/- Simultaneous conjugation for families of local involutions. -/

-- [L6399, next L6401  theorem switches (g:SpinBlock.Ready (antimix mode bank head) k)]
/- Price simultaneous and individual-slot complement and parity,
   including the final operator left by the signed three-shear return. -/

-- [L6465, next L6467  def lim (s:Lot):Nat:=s.k+2^s.a]
/- An occupied low list with independent high rows. Ranking is by
   address, and each rank keeps its entire unmodified high suffix. -/

-- [L6520, next L6522  def Thin {ι:Type u} (s:ι→Lot):Prop:=∀d:Nat,∃C:Nat,∀i,d*(s i).a≤(s i).k+C]
/- Precompute the two directions of the low rank and membership.
   These three tables never contain a high row. -/

-- [L6562, next L6564  structure Catalog (mask:Bool) where]
/- Shared bounded-rank packing. The same three tables carry either
   a routing anchor or a mask, together with rank and select. -/

-- [L6743, next L6745  def Run [σ:Venue] {m:Bool} {ι:Type u} (b:Bench m ι) (cl:Paint)]
/- A charged row program with independently specified input and output
   counts. Only the retained length is revisited in a compact loop. -/

-- [L6818, next L6819  section]
/-
/-! ## ThinBounds -/
-/

-- [L6828, next L6830  open Nat (mul_le_mul_right le_trans le_of_lt le_refl le_mul_of_pos_left le_mul_of_pos_right]
/- Only a short address width is needed to build the center lookup.
   The full noncompact chart may be much too large for this family. -/

-- [L6866, next L6868  structure ThinStock (b:Bench mode ι)(K:ι→Nat)(C:ι→Panel):Prop where]
/- The generic
   Gear code only needs a polynomial bound on the label volume. -/

-- [L7131, next L7132  theorem products (A:Nat→Op) (n:Nat) (h:∀j<n,Commute s.view.proj (A j)):]
/-
/-- A common product law for compressed slices, slots and phases. -/
-/

-- [L7538, next L7540  def rest (m q f r i:Nat):Op:=K r (2*f*(m*q)+2*r*i)]
/- Residual pairs occupy the interval immediately following the flag
   chunks. They are independent of all marked terms and the exterior. -/

-- [L7550, next L7552  omit [Venue.Char0] in]
/- A constant number of calls to one marked shear, with all residue,
   mask and occupied return work charged. -/

-- [L7570, next L7572  def downEnd (f q c t i:Nat):Op:=horner (ball f q i (c-t)) (downSector f q i) c (c-t)]
/- Assemble the full shear from a single prefix, two degree calls and
   three compact factors. The reflected term is in reverse order. -/

-- [L7619, next L7621  theorem three (A X:Op):]
/- The same clock works twice, since the exterior lamps are idempotent.
   Compile the resulting quadratic with three applications of X. -/

-- [L7672, next L7673  theorem collect {P:Op} (inv:P*P=1) (X A B:Op):]
/- Use one degree bracket for the sum of the two compact terms. -/

-- [L7709, next L7711  open JordanWigner (generator square skew)]
/- Form one marked triple and close it with a single odd anticommutator.
   Only the two orders of the last product need to agree. -/

-- [L7806, next L7807  theorem Budget.economyFinish (b:Budget mode cl bank (fun i=>2^k i) head W)]
/- The Jordan-Wigner return directly executes the final leaf factors. -/

-- [L7885, next L7886  section]
/-
/-! ## WalshLocal -/
-/

-- [L7917, next L7922  structure Grid where]
/- A simultaneous relocation of all paired payload bits. First lay
   out m pairs of b-bit halves followed by 2*m*q spare bits. Move each
   full chunk into an f-1 bit lane of a padded pair. The two spare
   bits become the unused high lane positions. Put the residual pairs
   after all padded pairs. No fresh storage is assumed. -/

-- [L8061, next L8063  def lowWord (n:Nat) (p:Nat→Nat) (x:Nat):Nat:=]
/- Tabulate only the low field, preserving every higher bit. The
   inverse is verified before use, including both unused flag lanes. -/

-- [L8191, next L8193  def plane (x y:Nat):Op:=]
/- Reassemble each Walsh pair from its adjacent chunks, then its
   residual block, conjugating the full sum by the same bit movement. -/

-- [L8261, next L8264  theorem move (q:SpinBlock.Ready (antimix mode bank head) k)]
/- The two code tables have 2^n entries for n≤k-k/4. Computing each
   entry via n word operations, installing the tables, and applying
   the two low-field permutations are all charged. -/

-- [L8330, next L8332  open OAI.PowerSaving hiding Line]
/- Execute the strict child on every row with the physical base of
   the active pencil fixed at zero. -/

-- [L8383, next L8384  section]
/-
/-! ## CubeRouting -/
-/

-- [L8394, next L8399  def scale (u:Nat):=u.log2/11]
-- BatchCore

-- [L8395, next L8399  def scale (u:Nat):=u.log2/11]
/- Static sizing for the five-sum schedule.
One large deck reserves widthCap (scale u) positions for controls. A partial last column needs
only the extra slot already present in the binary helper bound. -/

-- [L8471, next L8475  namespace Pro8.CounterSupport.Batch]
-- StatusEdges

-- [L8472, next L8475  namespace Pro8.CounterSupport.Batch]
/- Occupied branch tags and status fields.
   Index j = copy * W + branch.  Codes 0 and 1 mean start and finish,
   and the code for branch a is a+2.  No status is assumed clean. -/

-- [L8492, next L8494  def H:=2^(v.p-1)]
/- One extra bit per status doubles the alphabet size while keeping
   the same number of copies. Six occupied batches now suffice. -/

-- [L8530, next L8532  theorem stride {n y:Nat} (h:y<2^n) (a i j x:Nat):]
/- A packed update touches only its own lane, in either a status field
   or a helper block. -/

-- [L8576, next L8577  def accept (out:Bool) (x j:Nat):Prop:=v.atLane x j = if out then 1 else v.choice j]
/- true means the exit edge (finish code 1), false the entry edge (start code 0). -/

-- [L8815, next L8816  def len (n:Nat) := n.log2+1]
-- The same logarithmic contraction applies to the three recursive widths.

-- [L8817, next L8819  def grade (n:Nat):=max 1 (len n-150)]
/- Shifting the logarithm absorbs the additive width allowance:
   11*(28+9*a-150) ≤ 9*(11*a+1-150). -/

-- [L8837, next L8840  namespace Pro9.B10.Q64.CubePrice]
-- PolySign

-- [L8838, next L8840  namespace Pro9.B10.Q64.CubePrice]
/- Use the existing Native2 tree conjugation on a *closed* polylog-price
   ordinary cube. Only one power of the bit length is lost. -/

-- [L8866, next L8868  theorem liftPoly (e:Nat)]
/- Widths below eight are evaluated directly. Above this threshold use
   the tree conjugations of Lift, with all masks included in that price. -/

-- [L8912, next L8914  structure Deck where]
-- StatusRows

-- [L8913, next L8914  structure Deck where]
/- The weighted and unweighted occupancy diagonals select all row coefficients. -/

-- [L9185, next L9189  def deck7 {u n:Nat} (ha:44≤scale u) (fit:n+widthCap (scale u)≤u):Deck:=]
-- SevenCharge

-- [L9186, next L9189  def deck7 {u n:Nat} (ha:44≤scale u) (fit:n+widthCap (scale u)≤u):Deck:=]
/- Numerical integration of the nested brackets, all six occupied
   batches and the local charges for placement. An arbitrary fixed number
   of further full-array passes can be included in the multiplier. -/

-- [L9236, next L9237  def rate128 (n:Nat):Nat:=(len n)^128]
-- PerEntry

-- [L9266, next L9269  theorem status_density {p:Nat} (large:7≤p) :]
-- StatusDensity

-- [L9267, next L9269  theorem status_density {p:Nat} (large:7≤p) :]
/-
/-- Split the status word into 32 blocks. With twice as many
    codes as lanes, each block loses a factor of at most 63/61. -/
-/

-- [L9306, next L9307  variable (v:EdgeFrame)]
-- StatusCount

-- [L9398, next L9402  def active (v:EdgeFrame) (x:Nat):Bool:=decide (v.tally false x=1 ∧ v.tally true x=0)]
-- StatusRank

-- [L9399, next L9402  def active (v:EdgeFrame) (x:Nat):Bool:=decide (v.tally false x=1 ∧ v.tally true x=0)]
/- Occupied status-rank RAM tables for the seven-digit copy layout.
   As in the Flag Lot of Native2, all addresses above the table are
   independent rows. The polynomial setup cost is charged below. -/

-- [L9404, next L9406  def anchor (v:EdgeFrame) (s:Nat):Nat:=Bill.total (fun i=>i*v.entry false s i) v.H%v.H]
/- On admissible addresses this is the unique selected copy. Elsewhere a bounded
   arbitrary copy suffices, since these addresses are never read back. -/

-- ===== Submission/HalitZiyaKARTAL_22_NativeTemplatesAndCoherentLift.lean (178 comments) =====

-- [L4, next L7  section]
/-
/-! # 22 · Native templates and coherent lift -/
-/

-- [L6, next L7  section]
/-
/-! ## CubeRows -/
-/

-- [L22, next L23  open Bare]
-- PaidStatus

-- [L232, next L233  noncomputable section]
-- PayloadCover

-- [L235, next L237  theorem correct_cube {A:Op} {u n:Nat} (h:v.tags+v.bits≤u)]
/- Packing acts below the payload. It commutes with each payload
   flip, so the generic catalog recovers the entire cube. -/

-- [L268, next L269  def chosen (x:Nat):Nat:=v.anchor (v.field x)]
-- StatusReset

-- [L348, next L349  noncomputable section]
-- ResetPaid

-- [L396, next L398  variable (v:EdgeFrame)]
-- Master

-- [L397, next L398  variable (v:EdgeFrame)]
/- The two sides use actual RAM status fields. No tag starts clean. -/

-- [L443, next L445  def destination (out:Bool) (i x:Nat):=if out then v.source true i x else x]
/- The guard and the exit use the same transition rule.
   Crossing the matching entry gives a new entry or a finished copy. -/

-- [L497, next L498  structure Private (A:Nat→Op):Prop where]
/-
/-- A private letter leaves the tag and status fields alone. -/
-/

-- [L543, next L545  theorem bracket (a:v.Private A) (b:v.Private B) (sep:v.Apart A B):]
/- Distinct copies commute. Within one copy, mutually exclusive
   guards multiply to zero. Thus letters preserve Lie brackets. -/

-- [L618, next L620  variable (d:Deck)]
-- StatusLetters

-- [L619, next L620  variable (d:Deck)]
/- In parallel, convert every occupied helper word from phases to translations. -/

-- [L634, next L636  variable (d:Deck)]
-- Payload

-- [L635, next L636  variable (d:Deck)]
/- Connect the indexed status algebra to both RAM payload families. -/

-- [L836, next L839  variable (d:Deck)]
-- StatusHelpers

-- [L837, next L839  variable (d:Deck)]
/- Parallel weighted helper sums. A fixed polynomial in one
   commutator rotates the 35 observed sites in each mask at once. -/

-- [L977, next L979  def tagAt (a j:Nat):σ.K:=d.v.l.selector (j%d.v.q) a]
/- One branch per ordered pair. The two row diagonals use the
   quotient and remainder of its label. The helper uses both. -/

-- [L1086, next L1087  section]
/-
/-! ## CubeCalls -/
-/

-- [L1102, next L1103  variable [σ:Venue]]
-- ChosenFive

-- [L1137, next L1139  variable [σ:Venue] (d:Deck)]
-- StatusCollapse

-- [L1138, next L1139  variable [σ:Venue] (d:Deck)]
/- Local double bracket with the matched-site v4 selection law. -/

-- [L1238, next L1240  variable (d:Deck)]
-- Lift

-- [L1239, next L1240  variable (d:Deck)]
/- Use selected status to toggle helpers. -/

-- [L1319, next L1322  variable [σ:Venue] (d:Deck)]
-- RepairPayload

-- [L1320, next L1322  variable [σ:Venue] (d:Deck)]
/- Recover the desired XT component from the local double bracket
   and a single extra application of the helper routine. -/

-- [L1393, next L1395  variable (d:Deck)]
-- LiftPaid

-- [L1394, next L1395  variable (d:Deck)]
/- Charge the helper restoration and all precomputation. -/

-- [L1468, next L1470  omit σ in]
/- The reserved coordinates cover the polynomial setup of a full
   change table even when the payload fills almost the entire cube. -/

-- [L1526, next L1529  variable [σ:Venue] [Venue.Char0] {mode:Bool} {ι:Type u} {cl:Paint} {r:Port}]
-- PackedCube

-- [L1527, next L1529  variable [σ:Venue] [Venue.Char0] {mode:Bool} {ι:Type u} {cl:Paint} {r:Port}]
/- Cost of the entire occupied cube step, including the placement and
   retrieval, a separate helper call, extraction of the scalar and lifts. -/

-- [L1562, next L1563  variable [σ:Venue] {mode:Bool} {ι:Type u} {r:Port} {bank:Bank r ι}]
/- A single header serves the deck and reserved coordinates. -/

-- [L1594, next L1597  def bill (u:Nat):Nat:=2^u*rate46 u]
-- CubeBill

-- [L1595, next L1597  def bill (u:Nat):Nat:=2^u*rate46 u]
/- Local and recursive charges for one ordinary cube. Call.use
   charges each strict subcall entirely to the fee, with a common scalar budget. -/

-- [L1647, next L1650  def ready (u:Nat):Prop:=44≤scale u]
-- Cube46

-- [L1648, next L1650  def ready (u:Nat):Prop:=44≤scale u]
/- Complete ordinary cube, including the small-width program and recursive
   calls on the branch, row, helper and reserved widths. -/

-- [L1660, next L1662  def ordinaryJob:Call.Plan Unit:=]
/- A one-job specialization of the existing tagged recursion. The tag is
   constant, and every cube width is legal, including zero. -/

-- [L1764, next L1767  section]
-- Meter128

-- [L1765, next L1767  section]
/- Reprice the exterior driver and both marked branches using the
   seven-digit cube. -/

-- [L1843, next L1845  variable {m f k t j x s:Nat}]
-- MeterBudget

-- [L1844, next L1845  variable {m f k t j x s:Nat}]
/- Mark204.Tight invoice adjusted to local pencil cost and polylog cube. -/

-- [L1846, next L1848  def invoice (k m f t x:Nat):Nat:=]
/- A concrete common envelope. The number of recursive calls is
   accounted for separately from ordinary work. -/

-- [L1896, next L1897  def L (c:Pro8.Label.Panel):=32*c.M*c.b]
-- AmbientPilot

-- [L1904, next L1905  variable [σ:Venue] [Venue.Char0]]
-- Cubes

-- [L1915, next L1916  section]
/-
/-! ## RowStream -/
-/

-- [L1930, next L1932  variable [σ:Venue]]
-- StreamStep

-- [L1931, next L1932  variable [σ:Venue]]
/- A polynomial reader for the two score tables. -/

-- [L2029, next L2030  abbrev Letters:=Nat→Nat→Nat→Nat→Op]
-- StreamWord

-- [L2163, next L2164  theorem zeroR (x:Op):Commute x 0:=by rw [Commute,mul_zero,zero_mul]]
-- StreamChart

-- [L2241, next L2243  def test (s:Option Bool) (h r g v:Nat):σ.K:=if v=g then (if done s h r then 0 else 1) else 0]
-- StreamGroups

-- [L2317, next L2319  def home (m d t:Nat):=states d t*m*t+d*((2*t+1)*(t+1))*m]
-- StreamPaid

-- [L2405, next L2407  def unitSign (s:Option Bool)(j:Nat):σ.K:=if s=none then 1 else if j=0 then 1 else -1]
-- StreamSigns

-- [L2449, next L2453  structure Dense where]
-- DenseRadix

-- [L2450, next L2453  structure Dense where]
/- Dense upper marks. The unused digits of the alphabet represent
   unrestricted data. No per-position carry bit is needed. -/

-- [L2524, next L2527  variable (v:Dense)]
-- DenseRead

-- [L2525, next L2527  variable (v:Dense)]
/- A reverse-order label decoder. Reverse addresses count positive
   letters strictly above the current position, matching Stream238.route. -/

-- [L2637, next L2641  variable [σ:Venue] (c:Panel) (v:Dense) (p:Route)]
-- DenseArm

-- [L2638, next L2641  variable [σ:Venue] (c:Panel) (v:Dense) (p:Route)]
/- Upper marks and matrix units on the existing private XOR rails.
   'front' writes the query stripes, 'back' reads them in reverse.
   Adapted from Native2 PencilData. -/

-- [L2748, next L2750  namespace Wire]
-- StreamPin

-- [L2843, next L2845  namespace Wire]
-- StreamMesh

-- [L2938, next L2940  namespace Wire]
-- StreamStockPay

-- [L2977, next L2979  namespace Wire]
-- StreamAxes

-- [L3081, next L3083  namespace Wire]
-- StreamUnitPay

-- [L3144, next L3146  namespace Wire]
-- StreamCloth

-- [L3313, next L3315  namespace Wire]
-- StreamIndex

-- [L3375, next L3377  namespace Wire]
-- StreamRaw

-- [L3432, next L3433  variable [σ:Venue]]
-- StreamLinks

-- [L3438, next L3441  include q]
/- The dock swap and slab relocation use
   Stock.spun and Stock.mount in Submission.PencilData. For the streamed
   geometry we use Wire.Stock from the actual outer schedule. -/

-- [L3503, next L3504  section]
/-
/-! ## DensePanel -/
-/

-- [L3519, next L3522  variable [σ:Venue] (c:Panel) (b:Dense) (p:Route)]
-- DenseWalk

-- [L3520, next L3522  variable [σ:Venue] (c:Panel) (b:Dense) (p:Route)]
/- Specialize the stream's top-first traversal to the dense matrix
   units. The partial row proof follows Native2 PencilData.scan. -/

-- [L3661, next L3664  def word (p:Route) (i x:Nat):=route (letters c b p) c.L i x c.t 0]
-- DenseSelect

-- [L3662, next L3664  def word (p:Route) (i x:Nat):=route (letters c b p) c.L i x c.t 0]
/- Exact selector and pivot on the occupied rows, retaining the indexed
   gain. Based on Native2 compactSelect and compactPivot. -/

-- [L3745, next L3748  variable {c:Panel} {b:Dense} {i x y w n:Nat}]
-- DenseSolve

-- [L3746, next L3748  variable {c:Panel} {b:Dense} {i x y w n:Nat}]
/- Exact selector and pivot on the occupied rows, retaining the indexed
   gain. Based on Native2 compactWorks. -/

-- [L3837, next L3838  variable (v:Dense)]
-- DenseCount

-- [L3933, next L3937  structure Seat extends Dense where]
-- DensePack

-- [L3934, next L3937  structure Seat extends Dense where]
/- Two rank-contiguous copies suffice for the unmarked base. Adapted
   from the occupied-status RAM transport in StatusPack. -/

-- [L3956, next L3957  def lim (v:Seat):Nat:=v.k+2^v.bits]
-- DenseRank

-- [L4005, next L4006  open Batch.EdgeFrame]
-- DenseCover

-- [L4080, next L4081  variable [σ:Venue] (c:Panel) (b:Dense)]
-- DenseTax

-- [L4189, next L4192  variable [σ:Venue] {m:Bool} {ι:Type _} {b:Bench m ι} {x j:ι→Nat} {c:ι→Panel} {v:ι→Dense}]
-- DenseGear

-- [L4190, next L4192  variable [σ:Venue] {m:Bool} {ι:Type _} {b:Bench m ι} {x j:ι→Nat} {c:ι→Panel} {v:ι→Dense}]
/- Polynomial table construction for the reverse-order dense decoder.
   Adapted from Native2 Label.Panel.Gear in Hinge. -/

-- [L4265, next L4266  variable [σ:Venue]]
-- DenseCenter

-- [L4273, next L4275  include q]
/- The generic
   Gear code only needs a polynomial bound on the label volume. -/

-- [L4319, next L4322  def triWork (K U:Nat):=2*(3*U+16*2^K)]
-- DenseTri

-- [L4320, next L4322  def triWork (K U:Nat):=2*(3*U+16*2^K)]
/- Common fee contract for three streamed paths, center selection,
   empty-word correction and two reversible occupancy passes. -/

-- [L4324, next L4325  noncomputable def Arm.tune [σ:Venue] (plain:Bool) (c:Panel):Gains:=]
/-
/-- The same three legs serve the two outputs. Only the gain changes. -/
-/

-- [L4338, next L4339  variable [σ:Venue]]
-- DenseWeighted

-- [L4442, next L4443  section]
/-
/-! ## StreamRoute -/
-/

-- [L4451, next L4454  def z (k:Nat):=Y (Y k)]
-- StreamSchedule

-- [L4452, next L4454  def z (k:Nat):=Y (Y k)]
/- An integer schedule for the first streamed panel. This module supplies geometry, not a paid stream. -/

-- [L4522, next L4523  theorem layout (k : Nat) :]
/- The elementary area bound is unconditional, including all small jobs. -/

-- [L4624, next L4626  variable {k:Nat}]
-- StreamRoom

-- [L4625, next L4626  variable {k:Nat}]
/- The streamed layout has to fit alongside every occupied data cell. -/

-- [L4720, next L4723  def wing (k:Nat):=3*steps (order k)/2]
-- StreamStock

-- [L4721, next L4723  def wing (k:Nat):=3*steps (order k)/2]
/- Compute the new integer schedule on the actual RAM. Adapted from
   Native2 ThinBounds.mountWing. -/

-- [L4728, next L4730  theorem formulas (hk:b.PolyWord k) (h:∀i,Good (k i)):]
/- Direct compact header, adapted from the existing Q64.mount. No array
   of seven legacy boards is needed in this construction. -/

-- [L4787, next L4790  variable {k:Nat} (h:Good k)]
-- StreamPilot

-- [L4788, next L4790  variable {k:Nat} (h:Good k)]
/- The streamed panel uses a new order, but the inner pilot, its cost,
   and its recursive transaction are the already checked ones. -/

-- [L4844, next L4845  variable [σ:Venue]]
-- StreamNeed

-- [L4876, next L4877  variable {k:Nat}]
-- StreamInvoice

-- [L4924, next L4925  theorem wide (k:Nat):(home k).Wide (panel k).m:=by]
-- StreamSupply

-- [L4952, next L4953  variable [σ:Venue]]
-- StreamLeg

-- [L5040, next L5043  variable [σ:Venue] [Venue.Char0]]
-- RootStream

-- [L5041, next L5043  variable [σ:Venue] [Venue.Char0]]
/- Streamed outer panel with polynomial state. The reconstruction, machine and accounting
   here all use Native2's characteristic-zero exact RAM interface. -/

-- [L5067, next L5068  section]
/-
/-! ## PanelLayout -/
-/

-- [L5079, next L5082  def L (c:Panel):=32*c.M*c.b]
-- NestedConfig

-- [L5080, next L5082  def L (c:Panel):=32*c.M*c.b]
/- First nested polynomial-state panel. Keep the compact inner workspace
   and use the streamed schedule there. Geometry adapted from Ambient.Pilot. -/

-- [L5136, next L5138  def grid (h:Config c k):Grid where]
/- Inner input data and bounds shared by setup and the two physical
   relocations. The residual pairs occupy their own part of L. -/

-- [L5197, next L5202  def Deep (k:Nat):Prop:=]
-- NestedSetup

-- [L5198, next L5202  def Deep (k:Nat):Prop:=]
/- First nested polynomial-state panel. Keep the compact inner workspace
   and use the streamed schedule there. Geometry adapted from Ambient.Pilot. -/

-- [L5201, next L5202  def Deep (k:Nat):Prop:=]
/- These are exactly the child hypotheses used by the restarted panel. -/

-- [L5293, next L5294  section]
-- NestedPay

-- [L5297, next L5299  theorem compute (h:∀i,Config (C i) (k i))]
/- Compute f and the sweep budget using polynomial work in k, with the
   original length 2^k paying this preparation once per panel. -/

-- [L5334, next L5336  theorem board (h:∀i,Config (C i) (k i)) (g:ThinStock b k C)]
/- The parity extraction is applied to every row of the single strict
   child. Its fee carries the parent socket scale exactly once. -/

-- [L5383, next L5384  variable [σ:Venue] {mode:Bool} {ι:Type} {b:Bench mode ι} {k:ι→Nat} {C:ι→Panel}]
-- Restart

-- [L5389, next L5390  omit σ in]
/- Pay the sweep on the actual grid, including the return of its residual pairs. -/

-- [L5459, next L5460  section]
/-
/-! ## StreamCosts -/
-/

-- [L5468, next L5471  variable {k:Nat}]
-- FineBudget

-- [L5469, next L5471  variable {k:Nat}]
/- Refinement of StreamSchedule. The existing signed and center terms
   incur no power of z after the outer wing is included. -/

-- [L5525, next L5528  def W (G:Nat→Nat) (k:Nat):=(power G k).sqrt+1]
-- FinePlan

-- [L5526, next L5528  def W (G:Nat→Nat) (k:Nat):=(power G k).sqrt+1]
/- A variable Walsh rate for the streamed root. Based on the proof of
   Stretch.Plan, with the same old pencil and signed tariffs. -/

-- [L5594, next L5596  variable {k:Nat}]
-- FineInvoice

-- [L5595, next L5596  variable {k:Nat}]
/- Generic StreamInvoice with variable pilot charge. -/

-- [L5676, next L5677  section]
/-
/-! ## RecursivePanel -/
-/

-- [L5689, next L5693  variable {k:Nat} (h:Good k) (d:Deep k)]
-- NestedCap

-- [L5690, next L5693  variable {k:Nat} (h:Good k) (d:Deep k)]
/- A streamed core inside the compact pilot. Charge the actual inner full
   sum and the marker transform before scaling the ticks. -/

-- [L5722, next L5726  def gateC:=(9+1)^2]
-- RestartCap

-- [L5723, next L5726  def gateC:=(9+1)^2]
/- Arbitrary smaller plain panel. The scale argument g absorbs both
   the local coefficient and the smaller recurrence. -/

-- [L5775, next L5778  def price (G:Nat→Nat) (k:Nat):=Nat.sqrt ((panel k).f * Y k * G k)]
-- RestartPrice

-- [L5776, next L5778  def price (G:Nat→Nat) (k:Nat):=Nat.sqrt ((panel k).f * Y k * G k)]
/- A single sufficient growth inequality covers the ordinary and fee
   estimates, including the work needed to wrap the inner stream. -/

-- [L5836, next L5838  private theorem smaller {r k a:Nat}(d:Fine.Plan)(h:r≤k)(e:a^2*4*(r+1)≤k):a*d.cost r≤d.cost k:=by]
-- FineRepair

-- [L5837, next L5838  private theorem smaller {r k a:Nat}(d:Fine.Plan)(h:r≤k)(e:a^2*4*(r+1)≤k):a*d.cost r≤d.cost k:=by]
/- StreamRepair with Fine.Plan. No auxiliary powers of z are used. -/

-- [L5903, next L5905  private theorem readout {k q:Nat} (d:Fine.Plan) (h:Good k)]
/- The same readout serves both jobs. Its factor two reserve cancels
   the four in the square-area bound before either charge is scaled. -/

-- [L6046, next L6047  section]
/-
/-! ## SharedCalls -/
-/

-- [L6048, next L6050  section]
/- The same recursive bank supplies
   the center Walsh and the unweighted child to either panel readout. -/

-- [L6160, next L6162  variable [σ:Venue] [Venue.Char0]]
/- Build the charged job plan once. The public Walsh solver and
   the compact row proof both use this same recursive body. -/

-- [L6235, next L6236  section]
/-
/-! ## Native2DFT63Explicit -/
-/

-- [L6273, next L6274  def ExactWith (work:Nat→Nat→Nat) (mode:Bool) (N:Nat→Nat) {X:Type} (t:Ty) (cl:Paint)]
/-
/-- Program and output guarantees shared by all cost presentations. -/
-/

-- [L6335, next L6336  section]
/-
/-! ## End -/
-/

-- [L6374, next L6375  section]
/-
/-! ## NativePaid -/
-/

-- [L6379, next L6380  def BoundedBy (work : Nat → Nat → Nat) (W : Nat → Nat) : Prop :=]
/-
/-- The same cost contract works for every rate family. -/
-/

-- [L6392, next L6393  def HalfPlus (W : Nat → Nat) : Prop :=]
/-
/-- Integer comparison for the verifier. The work function is fixed before q. -/
-/

-- [L6427, next L6428  private def weight (x : Nat) := 2^(138*star x) * lower x]
-- Squaring the coefficient-69 allowance contributes 138 bits per level.

-- [L6435, next L6437  private theorem bounded (q : Nat) : Tail fun x => weight x ^ q ≤ x^(q+2) := by]
-- Charge the first factor x once. At every fixed q, all remaining factors

-- [L6436, next L6437  private theorem bounded (q : Nat) : Tail fun x => weight x ^ q ≤ x^(q+2) := by]
-- including the exponential in the number of levels fit in x^(2/q).

-- [L6500, next L6502  theorem program_of_cost [F : Venue] [Quarter] [PhaseLaw] {work : Nat → Nat → Nat}]
/-
/-- Keep the order and solver fixed and cap any certified price by the
    polynomial budget. This step is independent of the price formula. -/
-/

-- [L6549, next L6550  theorem paid {W:Nat→Nat} (h:Within W) :]
/-
/-- Recover the earlier integer comparison from the common estimate at q = 2. -/
-/

-- [L6575, next L6576  section]
/-
/-! ## Flat -/
-/

-- [L6875, next L6876  section]
/-
/-! ## FlatLift -/
-/

-- [L6891, next L6892  theorem slow (A E:Nat) : Tail fun n => A * 2^(E*star n) ≤ n := by]
/-
/-- Every fixed exponential in log-star fits below the argument. -/
-/

-- [L6948, next L6950  theorem normalize [F:Venue] {W : Nat → Nat} {C E:Nat} (run:Runs W)]
/-
/-- An arbitrary finite prefix or constant in the Walsh implementation
    does not change the exponent in the eventual DFT bill. -/
-/

-- [L6978, next L6979  section]
/-
/-! ## ClockCost -/
-/

-- [L6994, next L6996  theorem drop {T g x:Nat} (t:0<T) (big:8*T+4≤g.log2.log2)]
/-
/-- One true drop for every input up to the next paired width,
    even at a plateau of the original log-star. -/
-/

-- [L7037, next L7039  inductive Paid (T C : Nat) : Nat → Nat → Nat → Prop where]
/-
/-- mass uses one common integer denominator for the whole tree. A
    sub-batch can therefore be charged at its exact relative volume. -/
-/

-- [L7093, next L7095  theorem toDft [F:Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]]
/-
/-- Conditional interface. A derivation of Paid for an actual Walsh program
    is required. This theorem alone supplies no such program. -/
-/

-- [L7107, next L7108  section]
/-
/-! ## WidthBody -/
-/

-- [L7252, next L7253  section]
/-
/-! ## ChirpKernel -/
-/

-- [L7266, next L7267  abbrev K (g : Nat) : Op := Bare.K g 0]
/-
/-- The normalized paired convolution used by the scalar correction circuit. -/
-/

-- [L7338, next L7339  theorem programs (mode : Bool) (cl : Paint) (x : ι → Line) (fit : ∀ i, 2*g i ≤ k i) :]
/-
/-- Each pass builds its power and parity tables once. -/
-/

-- [L7367, next L7369  theorem convert [Char0]]
/-
/-- A single call to the paired kernel yields the ordinary Walsh pencil at the
    same invoice. All high (spectator) bits stay in their original positions. -/
-/

-- [L7398, next L7399  section]
/-
/-! ## MoveBlock -/
-/

-- [L7498, next L7499  section]
/-
/-! ## OneBit -/
-/

-- [L7567, next L7568  section]
/-
/-! ## ChunkPrice -/
-/

-- [L7625, next L7627  def fee (j : Nat) : Nat :=]
/-
/-- The recursive fee charges positive widths only. An idle call after
    all the bits have been transformed has fee zero. -/
-/

-- [L7640, next L7642  def potential (j : Nat) := (256*j).sqrt]
/-
/-- Work with a scaled argument inside the square root, so the potential
    still pays for those steps where root j equals root (j-takeBits j). -/
-/

-- [L7701, next L7703  theorem feePrefix {k : Nat} (r : Nat → Nat) (init : r 0 = k)]
/-
/-- Any implementation storing the remaining width can charge an arbitrary
    prefix of its schedule using the exact fee left after that prefix. -/
-/

-- [L7741, next L7742  section]
/-
/-! ## Unmark -/
-/

-- [L7753, next L7754  def replace (g c t : Nat) :=]
/-
/-- Replace the two exterior bits above the paired payload by c. -/
-/

-- [L7785, next L7787  def Single (A : Job → Op) (K : Nat → Op) : Prop :=]
/-
/-- The one-slot law fixes the exterior coordinates, including arbitrary
    occupied bits. The directed matrix unit acts after the paired kernel. -/
-/

-- [L7792, next L7794  theorem single_of_slot {A : Job → Op} {K : Nat → Op}]
/-
/-- Connect the XOR matrix-unit formula of Flat.read_slot at index zero
    to the quotient and remainder addresses used by the final gather. -/
-/

-- [L7854, next L7855  private theorem selectFour {b : Bench mode ι} {c : ι → Nat} (idx : b.FreeWord c)]
/-
/-- Select one of four already computed tapes. All tests are on words. -/
-/

-- [L7881, next L7883  private theorem stitch {g k : ι → Nat} (room : ∀i, 2*g i+2 ≤ k i)]
/-
/-- At each address read only from the tape whose job used that column.
    The payload and all other occupied spectator bits remain unchanged. -/
-/

-- [L7914, next L7917  theorem unmark (body : Body mode cl A (price T)) (spec : Single A K)]
/-
/-- Four calls on the original tape, each receiving a distinct occupied
    exterior column. The output gather implements the sum of the four
    diagonal matrix units with no clean auxiliary positions. -/
-/

-- [L7965, next L7966  section]
/-
/-! ## ChunkStep -/
-/

-- [L8115, next L8116  section]
/-
/-! ## ChunkLoop -/
-/

-- ===== Submission/HalitZiyaKARTAL_23_RowInterpreterAndCopying.lean (59 comments) =====

-- [L5, next L8  section]
/-
/-! # 23 · Row interpreter, copying and inner boxes -/
-/

-- [L7, next L8  section]
/-
/-! ## ActiveRank74 -/
-/

-- [L73, next L74  section]
/-
/-! ## HalitZiyaKARTALNormalization71 -/
-/

-- [L81, next L83  def division [Char0] : PaperCompact.Division F.K where]
/-
/-- The arithmetic used by the paired construction, with k indexing the
    positive denominator k+1. -/
-/

-- [L131, next L132  section]
/-
/-! ## HalitZiyaKARTALRows71 -/
-/

-- [L154, next L156  def reference (w : Nat) (t : Rows.Tape F.K) : Rows.Tape F.K :=]
/-
/-- Ground truth for a recursive request, used to specify an output only.
    A native caller has to execute the request through its paid handler. -/
-/

-- [L192, next L193  section]
/-
/-! ## HalitZiyaKARTALFuel71 -/
-/

-- [L194, next L196  open OAI.PowerSaving hiding Line]
/- The depth interpreter for unmarked recursion needs only the header
   (k,g). There are no marked columns or slot count. -/

-- [L297, next L299  def NativeBody (mode : Bool) (cl : Paint) := Body mode cl action price]
/-
/-- The gap still to be filled by an executable row generator and its evaluator.
    Recursive requests receive an arbitrary endpoint handler with the smaller-job law. -/
-/

-- [L330, next L331  section]
/-
/-! ## HalitZiyaKARTALBase71 -/
-/

-- [L351, next L353  theorem xorFixed (read : b.FreeWord z) (t : Nat) :]
/-
/-- A fixed XOR mask can be compiled into finitely many word instructions.
    Only the low bits through the last nonzero bit of the mask are needed. -/
-/

-- [L396, next L398  theorem fixedKernel [Char0] (g : Nat) {k : ι → Nat}]
/-
/-- For a fixed g the complete paired kernel is a native linear-time scan.
    The code size and constant here may depend arbitrarily on g. -/
-/

-- [L430, next L431  section]
/-
/-! ## HalitZiyaKARTALOuter71 -/
-/

-- [L432, next L435  open OAI.PowerSaving hiding Line]
/- The unmarked dyadic body runs between the two chirp passes.
   The cost includes occupied block rotation and the cumulative chunk
   estimate. This argument needs no marked dispatch or panel assumption. -/

-- [L633, next L635  theorem unmarkedDFT [Quarter] [PhaseLaw] [Dual] [Reflect]]
/-
/-- Finite, native DFT from one unmarked dyadic paired body in each mode.
    The price of the body includes every local step and smaller call. -/
-/

-- [L649, next L650  section]
/-
/-! ## HalitZiyaKARTALNativeRows71 -/
-/

-- [L670, next L674  def Realizes (mode : Bool) (cl : Paint) (f : Nat → Rows.Recipe F.K) (prep : Nat → Nat) :=]
/-
/-- A native implementation of exactly the local row semantics. Its input
    contains only the two width words and the data tape. In particular this
    premise includes generation, validated reads, and a uniform peak bound.
    The work allowance and smaller-call cost are the two actual row counts. -/
-/

-- [L749, next L750  section]
/-
/-! ## HalitZiyaKARTALDispatch71 -/
-/

-- [L760, next L762  theorem below (G : Nat) {ι : Type} (u : ι → Job) (x : ι → Line) (h : ∀ i, (u i).g<G) :]
/-
/-- One finite dispatcher for every width less than a fixed threshold.
    No upper bound on tape length or recursive handler is required. -/
-/

-- [L790, next L793  def LargeCode (mode : Bool) (cl : Paint) (G : Nat)]
/-
/-- The large-width code receives only the numeric header and the tape.
    Smaller jobs remain available through the same abstract handler, at
    their full recursive cost. -/
-/

-- [L843, next L844  section]
/-
/-! ## HalitZiyaKARTALStore71 -/
-/

-- [L934, next L935  section]
/-
/-! ## HalitZiyaKARTALFetch71 -/
-/

-- [L1010, next L1011  section]
/-
/-! ## HalitZiyaKARTALDot71 -/
-/

-- [L1105, next L1106  section]
/-
/-! ## HalitZiyaKARTALLine71 -/
-/

-- [L1194, next L1195  section]
/-
/-! ## HalitZiyaKARTALRequest71 -/
-/

-- [L1285, next L1286  section]
/-
/-! ## HalitZiyaKARTALTab71 -/
-/

-- [L1375, next L1376  section]
/-
/-! ## HalitZiyaKARTALColumn71 -/
-/

-- [L1451, next L1452  section]
/-
/-! ## HalitZiyaKARTALSave71 -/
-/

-- [L1515, next L1516  section]
/-
/-! ## HalitZiyaKARTALAppend71 -/
-/

-- [L1583, next L1584  section]
/-
/-! ## HalitZiyaKARTALLoop71 -/
-/

-- [L1647, next L1648  section]
/-
/-! ## HalitZiyaKARTALToll71 -/
-/

-- [L1705, next L1706  section]
/-
/-! ## HalitZiyaKARTALExecute71 -/
-/

-- [L1789, next L1790  section]
/-
/-! ## HalitZiyaKARTALShape71 -/
-/

-- [L1859, next L1860  section]
/-
/-! ## HalitZiyaKARTALOffset71 -/
-/

-- [L1881, next L1883  theorem opcodeCopy (r : Row) (n a : Nat) (sh : Port.Shape) :]
/-
/-- Only legal lanes are ever materialized. No width history is needed
to rebase a single copy of a row. -/
-/

-- [L1965, next L1966  section]
/-
/-! ## HalitZiyaKARTALShift71 -/
-/

-- [L2095, next L2096  section]
/-
/-! ## HalitZiyaKARTALJoin71 -/
-/

-- [L2208, next L2209  section]
/-
/-! ## HalitZiyaKARTALCopyShape74 -/
-/

-- [L2302, next L2303  section]
/-
/-! ## HalitZiyaKARTALCopy74 -/
-/

-- [L2370, next L2371  section]
/-
/-! ## HalitZiyaKARTALRowCopy74 -/
-/

-- [L2439, next L2440  section]
/-
/-! ## HalitZiyaKARTALAcross74 -/
-/

-- [L2511, next L2512  section]
/-
/-! ## HalitZiyaKARTALIO71 -/
-/

-- [L2626, next L2627  section]
/-
/-! ## HalitZiyaKARTALActiveTrace74 -/
-/

-- [L2631, next L2633  abbrev Profile := List (Nat × Nat)]
/-
/-- A row records a recursive width (zero for ordinary arithmetic)
    and the exact active rank count at that point. -/
-/

-- [L2676, next L2678  structure Pieces (K : Type) (k m g : Nat) where]
/-
/-- Complete decomposition of a long product in its original active dimensions.
    The low projection occurs twice and the two final joins are explicit. -/
-/

-- [L2714, next L2715  section]
/-
/-! ## HalitZiyaKARTALActiveBase74 -/
-/

-- [L2815, next L2816  section]
/-
/-! ## HalitZiyaKARTALSupply71 -/
-/

-- [L2832, next L2835  theorem supplyDFT [Quarter] [PhaseLaw] [Dual] [Reflect]]
/-
/-- Both obligations are explicit. Supply controls semantics and prices
    above G. Realizes requires a fixed native implementation, paying for
    any generation it uses and for every smaller call. -/
-/

-- [L2858, next L2860  theorem largeDFT [Quarter] [PhaseLaw] [Dual] [Reflect]]
/-
/-- The small branch is fully implemented by fixed arithmetic circuits,
    with the threshold tested in the native language. -/
-/

-- [L2875, next L2876  section]
/-
/-! ## HalitZiyaKARTALChain71 -/
-/

-- [L2988, next L2989  section]
/-
/-! ## HalitZiyaKARTALQuery71 -/
-/

-- [L3045, next L3046  section]
/-
/-! ## HalitZiyaKARTALLookup71 -/
-/

-- [L3097, next L3098  section]
/-
/-! ## HalitZiyaKARTALBuild71 -/
-/

-- [L3172, next L3173  section]
/-
/-! ## PadRows74 -/
-/

-- [L3227, next L3228  section]
/-
/-! ## InnerBits74 -/
-/

-- [L3260, next L3261  section]
/-
/-! ## InnerPrivate74 -/
-/

-- [L3303, next L3304  section]
/-
/-! ## HeightSourceRows74 -/
-/

-- [L3328, next L3329  section]
/-
/-! ## InnerEntry74 -/
-/

-- [L3368, next L3369  section]
/-
/-! ## InnerBox74 -/
-/

-- ===== Submission/HalitZiyaKARTAL_24_OccupiedProductsAndActiveHeights.lean (20 comments) =====

-- [L4, next L7  section]
/-
/-! # 24 · Occupied products and active heights -/
-/

-- [L6, next L7  section]
/-
/-! ## HalitZiyaKARTALActiveParts74 -/
-/

-- [L123, next L124  section]
/-
/-! ## HalitZiyaKARTALActiveLong74 -/
-/

-- [L259, next L260  section]
/-
/-! ## HalitZiyaKARTALActiveDispatch74 -/
-/

-- [L384, next L385  section]
/-
/-! ## HalitZiyaKARTALActiveProduct74 -/
-/

-- [L461, next L462  section]
/-
/-! ## HalitZiyaKARTALActiveChildren74 -/
-/

-- [L530, next L531  section]
/-
/-! ## HalitZiyaKARTALActiveAcross74 -/
-/

-- [L617, next L618  section]
/-
/-! ## HalitZiyaKARTALActivePages74 -/
-/

-- [L676, next L677  section]
/-
/-! ## HalitZiyaKARTALActiveHeight74 -/
-/

-- [L734, next L735  section]
/-
/-! ## HalitZiyaKARTALActiveBaseBox74 -/
-/

-- [L795, next L796  section]
/-
/-! ## HalitZiyaKARTALActiveCalls74 -/
-/

-- [L845, next L846  section]
/-
/-! ## HalitZiyaKARTALActiveInner74 -/
-/

-- [L916, next L917  section]
/-
/-! ## HalitZiyaKARTALActiveMotion74 -/
-/

-- [L942, next L943  section]
/-
/-! ## HalitZiyaKARTALActiveProject74 -/
-/

-- [L1052, next L1053  section]
/-
/-! ## HalitZiyaKARTALActiveHMotion74 -/
-/

-- [L1097, next L1098  section]
/-
/-! ## HalitZiyaKARTALActiveOrbit74 -/
-/

-- [L1140, next L1141  section]
/-
/-! ## HalitZiyaKARTALActiveFilter74 -/
-/

-- [L1198, next L1199  section]
/-
/-! ## HalitZiyaKARTALActiveSelect74 -/
-/

-- [L1310, next L1311  section]
/-
/-! ## HalitZiyaKARTALActiveHCenter74 -/
-/

-- [L1359, next L1360  section]
/-
/-! ## HalitZiyaKARTALActiveCenter74 -/
-/

-- ===== Submission/HalitZiyaKARTAL_25_PlanSelectionAndRowGeneration.lean (75 comments) =====

-- [L4, next L7  section]
/-
/-! # 25 · Plan selection and row generation -/
-/

-- [L6, next L7  section]
/-
/-! ## HalitZiyaKARTALWidth71 -/
-/

-- [L13, next L15  abbrev widthTy := p w (p w w)]
/-
/-- The plan header contains the dyadic exponent, the bit count used
    for the alphabet, and the merge height index. -/
-/

-- [L39, next L41  theorem recoverHeader (read : Can mode B s w x g W) (sg : Small B g)]
/-
/-- Bounded division loops suffice, with linear work in g, polynomial
    peak in B, and no recursive calls. Works at g = 0 and g = 1 too. -/
-/

-- [L61, next L62  theorem widthCode (job : ι → Job) :]
/-
/-- Native plan parameters from the interpreter's unmarked (k,g) key. -/
-/

-- [L82, next L83  section]
/-
/-! ## HalitZiyaKARTALPlanIndex71 -/
-/

-- [L93, next L95  def bits (n : Nat) := n.log2 + (if 0<n then 1 else 0)]
/-
/-- Number of doublings before an increasing geometric sequence reaches
    its cap. The first term need not divide the cap. -/
-/

-- [L175, next L176  section]
/-
/-! ## HalitZiyaKARTALPlanAxis71 -/
-/

-- [L188, next L190  structure Axis (c : Bench mode ι) (u : ι → Nat) : Prop where]
/-
/-- Geometric metadata is computed on the scale g, with the exponent u
    recovered from the input word g = 2^u. -/
-/

-- [L259, next L260  section]
/-
/-! ## HalitZiyaKARTALPlanBand71 -/
-/

-- [L337, next L338  section]
/-
/-! ## HalitZiyaKARTALPlanCatalog71 -/
-/

-- [L354, next L355  def item (b D q j : Nat) : itemTy.Cell :=]
/-
/-- Row fields b, D, block count, threshold, density, and home window. -/
-/

-- [L425, next L427  theorem catalogPlan (k : Nat) (hk : k<(P).length) :]
/-
/-- The selected table has the exact length of the plan list, and each
    lookup returns its actual fields and the billing window for that index. -/
-/

-- [L448, next L449  section]
/-
/-! ## HalitZiyaKARTALPlanGeometry71 -/
-/

-- [L464, next L466  def layer (v i : Nat) : (p w w).Cell :=]
/-
/-- At each level, store both the dyadic paired Walsh width and total
    count of controls. The table includes the guard level i=m. -/
-/

-- [L523, next L524  section]
/-
/-! ## HalitZiyaKARTALPlanCode71 -/
-/

-- [L535, next L537  theorem planPoly {c : Bench mode ι} {u : ι → Nat} (a : Axis c u) :]
/-
/-- The entire generator for geometry and plans uses polynomial work in g
    before changing the ambient bound to the parent transform's size. -/
-/

-- [L559, next L562  theorem planCode (job : ι → Job) :]
/-
/-- Fully native enumeration of all windows of all distinct low levels
    for one job, with no recursive calls. Lookup correctness is given by
    Planner.catalogPlan, Planner.catalogLength and Planner.catalogMetadata. -/
-/

-- [L573, next L574  section]
/-
/-! ## HalitZiyaKARTALPlanWords71 -/
-/

-- [L585, next L586  def flag (n k : Nat) := decide ((n / 3^k)%3 ≠ 1)]
/-
/-- Ternary positions 0 and 2 both select low. Position 1 selects high. -/
-/

-- [L648, next L649  section]
/-
/-! ## HalitZiyaKARTALPlanDigits71 -/
-/

-- [L731, next L732  section]
/-
/-! ## HalitZiyaKARTALPlanSchedule71 -/
-/

-- [L751, next L753  def schedule (m : Nat) : scheduleTy.Cell :=]
/-
/-- The low-high-low traversal, retaining duplicate positions. The first
    word of each entry addresses the matching band in the catalog. -/
-/

-- [L806, next L807  section]
/-
/-! ## HalitZiyaKARTALPlanChronology71 -/
-/

-- [L929, next L930  section]
/-
/-! ## HalitZiyaKARTALPlanVisits71 -/
-/

-- [L999, next L1000  section]
/-
/-! ## HalitZiyaKARTALPlanLive71 -/
-/

-- [L1020, next L1022  theorem liveChronology :]
/-
/-- Exact chronological selector stream with each duplicated occurrence,
    including all three leading calls and all 27 guard calls per visit. -/
-/

-- [L1056, next L1057  section]
/-
/-! ## HalitZiyaKARTALStage74 -/
-/

-- [L1087, next L1089  def decode (z : Tag) : StageAt K u :=]
/-
/-- A descriptor resolves into the actual boxed operation or a live
    selector. The remaining arguments just index the finite subprograms. -/
-/

-- [L1104, next L1105  def initial : List Tag :=]
/-
/-- Four lead signs with three unresolved positions. -/
-/

-- [L1137, next L1138  section]
/-
/-! ## HalitZiyaKARTALStageBag74 -/
-/

-- [L1227, next L1228  section]
/-
/-! ## HalitZiyaKARTALStageLoop74 -/
-/

-- [L1293, next L1294  section]
/-
/-! ## HalitZiyaKARTALStageMask74 -/
-/

-- [L1361, next L1362  section]
/-
/-! ## HalitZiyaKARTALStagePieces74 -/
-/

-- [L1425, next L1426  section]
/-
/-! ## HalitZiyaKARTALStageCount74 -/
-/

-- [L1483, next L1484  section]
/-
/-! ## HalitZiyaKARTALStageLaws74 -/
-/

-- [L1564, next L1565  section]
/-
/-! ## HalitZiyaKARTALStageDecode74 -/
-/

-- [L1636, next L1637  section]
/-
/-! ## HalitZiyaKARTALStageExpand74 -/
-/

-- [L1692, next L1693  section]
/-
/-! ## HalitZiyaKARTALStageProgram74 -/
-/

-- [L1769, next L1770  section]
/-
/-! ## HalitZiyaKARTALFits74 -/
-/

-- [L1823, next L1824  section]
/-
/-! ## HalitZiyaKARTALQueryRate71 -/
-/

-- [L1877, next L1878  section]
/-
/-! ## HalitZiyaKARTALSquare71 -/
-/

-- [L1925, next L1926  section]
/-
/-! ## HalitZiyaKARTALDouble71 -/
-/

-- [L1981, next L1982  section]
/-
/-! ## HalitZiyaKARTALXor71 -/
-/

-- [L2033, next L2034  section]
/-
/-! ## HalitZiyaKARTALSource71 -/
-/

-- [L2106, next L2107  section]
/-
/-! ## HalitZiyaKARTALRun71 -/
-/

-- [L2175, next L2176  section]
/-
/-! ## HalitZiyaKARTALBackend71 -/
-/

-- [L2231, next L2232  section]
/-
/-! ## HalitZiyaKARTALInterpreter71 -/
-/

-- [L2304, next L2307  theorem generatedDFT [Quarter] [PhaseLaw] [Dual] [Reflect]]
/-
/-- From a verified family of large paired recipes and a uniform generator
    of their finite edge tables. All native reads, loops, smaller calls,
    the small branch and the outer transform are compiled in this chain. -/
-/

-- [L2323, next L2324  section]
/-
/-! ## HalitZiyaKARTALQueries71 -/
-/

-- [L2384, next L2385  section]
/-
/-! ## HalitZiyaKARTALPolynomial71 -/
-/

-- [L2409, next L2411  structure Polynomial (mode : Bool) : Prop where]
/-
/-- Uniform polynomial lookups before the finite branch threshold is raised.
    Word and address bounds use N. Only time uses the smaller active span. -/
-/

-- [L2468, next L2469  section]
/-
/-! ## HalitZiyaKARTALScaled74 -/
-/

-- [L2481, next L2482  def Scaled (mode : Bool) (B U S : ι → Nat) (s t : Ty)]
/-
/-- B bounds words. Work is linear in S times a fixed polynomial in U. -/
-/

-- [L2543, next L2544  section]
/-
/-! ## HalitZiyaKARTALList74 -/
-/

-- [L2610, next L2611  section]
/-
/-! ## HalitZiyaKARTALLocal71 -/
-/

-- [L2628, next L2630  def NativeLarge (b : Global.Builder (Inv)) :=]
/-
/-- The only machine premise of this adapter is about the large branch.
    It must use the very same rows whose correctness was proved. -/
-/

-- [L2645, next L2647  theorem afterCutoff [Quarter] [PhaseLaw] [Dual] [Reflect]]
/-
/-- A measured polynomial may require a larger finite cutoff. The native
    fallback is enlarged together with it. -/
-/

-- [L2661, next L2662  section]
/-
/-! ## HalitZiyaKARTALTarget71 -/
-/

-- [L2673, next L2675  def localGeneration (G : Nat) : Prop :=]
/-
/-- The interpreter accepts the actual finite row table as its input.
    Generation is the remaining implementation premise. -/
-/

-- [L2699, next L2700  section]
/-
/-! ## HalitZiyaKARTALResult73 -/
-/

-- [L2712, next L2714  def localLookups (d : Nat) : Prop :=]
/-
/-- These are the four bounded lookups for the actual local builder.
    The coefficient-69 statement below still requires their proofs. -/
-/

-- [L2734, next L2735  section]
/-
/-! ## HalitZiyaKARTALFlat71 -/
-/

-- [L2809, next L2810  section]
/-
/-! ## HalitZiyaKARTALDomain74 -/
-/

-- [L2872, next L2873  section]
/-
/-! ## HalitZiyaKARTALEmit74 -/
-/

-- [L2967, next L2968  section]
/-
/-! ## HalitZiyaKARTALStep74 -/
-/

-- [L3011, next L3012  section]
/-
/-! ## HalitZiyaKARTALCases74 -/
-/

-- [L3068, next L3069  section]
/-
/-! ## HalitZiyaKARTALDispatch74 -/
-/

-- [L3132, next L3133  section]
/-
/-! ## HalitZiyaKARTALForest74 -/
-/

-- [L3213, next L3214  section]
/-
/-! ## HalitZiyaKARTALStream74 -/
-/

-- [L3229, next L3231  theorem stream {α : Type} (f : α → t.Cell)]
/-
/-- Append blocks to the emitted list. A block sees the current length and
its ordinal. The whole prefix stays on the tape so it need not be regenerated. -/
-/

-- [L3278, next L3279  section]
/-
/-! ## HalitZiyaKARTALPassage74 -/
-/

-- [L3349, next L3350  section]
/-
/-! ## HalitZiyaKARTALPassCode74 -/
-/

-- [L3383, next L3384  section]
/-
/-! ## HalitZiyaKARTALGather74 -/
-/

-- [L3451, next L3452  section]
/-
/-! ## HalitZiyaKARTALLiveMeta74 -/
-/

-- ===== Submission/HalitZiyaKARTAL_26_GeometryAndRankTransfers.lean (63 comments) =====

-- [L4, next L7  section]
/-
/-! # 26 · Geometry, scores and rank transfers -/
-/

-- [L6, next L7  section]
/-
/-! ## HalitZiyaKARTALLiveField74 -/
-/

-- [L82, next L83  section]
/-
/-! ## HalitZiyaKARTALLiveSize74 -/
-/

-- [L140, next L141  section]
/-
/-! ## HalitZiyaKARTALBits74 -/
-/

-- [L203, next L204  section]
/-
/-! ## HalitZiyaKARTALLanes74 -/
-/

-- [L287, next L288  section]
/-
/-! ## HalitZiyaKARTALBoxes74 -/
-/

-- [L355, next L356  section]
/-
/-! ## HalitZiyaKARTALWalsh74 -/
-/

-- [L421, next L422  section]
/-
/-! ## HalitZiyaKARTALDigits74 -/
-/

-- [L501, next L502  section]
/-
/-! ## HalitZiyaKARTALArray74 -/
-/

-- [L572, next L573  section]
/-
/-! ## HalitZiyaKARTALParity74 -/
-/

-- [L677, next L678  section]
/-
/-! ## HalitZiyaKARTALField74 -/
-/

-- [L747, next L748  section]
/-
/-! ## HalitZiyaKARTALStrip74 -/
-/

-- [L819, next L820  section]
/-
/-! ## HalitZiyaKARTALWalk74 -/
-/

-- [L911, next L912  section]
/-
/-! ## HalitZiyaKARTALPrivate74 -/
-/

-- [L962, next L963  section]
/-
/-! ## HalitZiyaKARTALPage74 -/
-/

-- [L1028, next L1029  section]
/-
/-! ## HalitZiyaKARTALShape74 -/
-/

-- [L1099, next L1100  section]
/-
/-! ## HalitZiyaKARTALGeometry74 -/
-/

-- [L1168, next L1169  section]
/-
/-! ## HalitZiyaKARTALScoreRead74 -/
-/

-- [L1240, next L1241  section]
/-
/-! ## HalitZiyaKARTALScoreFork74 -/
-/

-- [L1324, next L1325  section]
/-
/-! ## HalitZiyaKARTALScoreTable74 -/
-/

-- [L1392, next L1393  section]
/-
/-! ## HalitZiyaKARTALScoreSum74 -/
-/

-- [L1459, next L1460  section]
/-
/-! ## HalitZiyaKARTALScoreMass74 -/
-/

-- [L1518, next L1519  section]
/-
/-! ## HalitZiyaKARTALScorePosition74 -/
-/

-- [L1590, next L1591  section]
/-
/-! ## HalitZiyaKARTALScoreTest74 -/
-/

-- [L1682, next L1683  section]
/-
/-! ## HalitZiyaKARTALScoreGeometry74 -/
-/

-- [L1747, next L1748  section]
/-
/-! ## HalitZiyaKARTALScoreInputs74 -/
-/

-- [L1803, next L1804  section]
/-
/-! ## HalitZiyaKARTALScoreDecode74 -/
-/

-- [L1869, next L1870  section]
/-
/-! ## HalitZiyaKARTALActiveMove74 -/
-/

-- [L1969, next L1970  section]
/-
/-! ## HalitZiyaKARTALActiveStage74 -/
-/

-- [L2045, next L2046  section]
/-
/-! ## HalitZiyaKARTALActiveJoin74 -/
-/

-- [L2106, next L2107  section]
/-
/-! ## HalitZiyaKARTALActiveAssemble74 -/
-/

-- [L2177, next L2178  section]
/-
/-! ## HalitZiyaKARTALScoreFilter74 -/
-/

-- [L2225, next L2226  section]
/-
/-! ## HalitZiyaKARTALScoreSelect74 -/
-/

-- [L2298, next L2299  section]
/-
/-! ## HalitZiyaKARTALScoreIndex74 -/
-/

-- [L2383, next L2384  section]
/-
/-! ## HalitZiyaKARTALScoreRoute74 -/
-/

-- [L2470, next L2471  section]
/-
/-! ## HalitZiyaKARTALScoreAccess74 -/
-/

-- [L2522, next L2523  section]
/-
/-! ## HalitZiyaKARTALScoreFrame74 -/
-/

-- [L2590, next L2591  section]
/-
/-! ## HalitZiyaKARTALScoreBounds74 -/
-/

-- [L2670, next L2671  section]
/-
/-! ## HalitZiyaKARTALRelay74 -/
-/

-- [L2727, next L2728  section]
/-
/-! ## HalitZiyaKARTALGate74 -/
-/

-- [L2771, next L2772  section]
/-
/-! ## HalitZiyaKARTALSelect74 -/
-/

-- [L2818, next L2819  section]
/-
/-! ## HalitZiyaKARTALFlexPositive74 -/
-/

-- [L2883, next L2884  section]
/-
/-! ## HalitZiyaKARTALRelayPull74 -/
-/

-- [L2919, next L2920  section]
/-
/-! ## HalitZiyaKARTALFlexRow74 -/
-/

-- [L2993, next L2994  section]
/-
/-! ## HalitZiyaKARTALFlex74 -/
-/

-- [L3061, next L3062  section]
/-
/-! ## HalitZiyaKARTALSeedRow74 -/
-/

-- [L3125, next L3126  section]
/-
/-! ## HalitZiyaKARTALRestore74 -/
-/

-- [L3197, next L3198  section]
/-
/-! ## HalitZiyaKARTALRouter74 -/
-/

-- [L3278, next L3279  section]
/-
/-! ## HalitZiyaKARTALActiveShift74 -/
-/

-- [L3408, next L3409  section]
/-
/-! ## HalitZiyaKARTALActiveAugment74 -/
-/

-- [L3464, next L3465  section]
/-
/-! ## HalitZiyaKARTALActiveWeigh74 -/
-/

-- [L3525, next L3526  section]
/-
/-! ## HalitZiyaKARTALActiveAdvance74 -/
-/

-- [L3616, next L3617  section]
/-
/-! ## HalitZiyaKARTALOuterRoute74 -/
-/

-- [L3725, next L3726  section]
/-
/-! ## HalitZiyaKARTALRouterCode74 -/
-/

-- [L3786, next L3787  section]
/-
/-! ## HalitZiyaKARTALAscend74 -/
-/

-- [L3863, next L3864  section]
/-
/-! ## HalitZiyaKARTALDescend74 -/
-/

-- [L3945, next L3946  section]
/-
/-! ## HalitZiyaKARTALWindow74 -/
-/

-- [L4004, next L4005  section]
/-
/-! ## HalitZiyaKARTALScaleCopy74 -/
-/

-- [L4045, next L4046  section]
/-
/-! ## HalitZiyaKARTALJobRows74 -/
-/

-- [L4103, next L4104  section]
/-
/-! ## HalitZiyaKARTALLiveRows74 -/
-/

-- [L4146, next L4147  section]
/-
/-! ## HalitZiyaKARTALInner74 -/
-/

-- [L4178, next L4179  section]
/-
/-! ## HalitZiyaKARTALHome74 -/
-/

-- [L4209, next L4210  section]
/-
/-! ## HalitZiyaKARTALJoint74 -/
-/

-- ===== Submission/HalitZiyaKARTAL_27_PinnedRowsAndCorrectionLayers.lean (44 comments) =====

-- [L5, next L8  section]
/-
/-! # 27 · Shells, pinned rows and correction layers -/
-/

-- [L7, next L8  section]
/-
/-! ## HalitZiyaKARTALShellDeck74 -/
-/

-- [L106, next L107  section]
/-
/-! ## HalitZiyaKARTALShellPower74 -/
-/

-- [L159, next L160  section]
/-
/-! ## HalitZiyaKARTALShellDigits74 -/
-/

-- [L230, next L231  section]
/-
/-! ## HalitZiyaKARTALShellData74 -/
-/

-- [L309, next L310  section]
/-
/-! ## HalitZiyaKARTALShellEnter74 -/
-/

-- [L379, next L380  section]
/-
/-! ## HalitZiyaKARTALShellOut74 -/
-/

-- [L441, next L442  section]
/-
/-! ## HalitZiyaKARTALShellWrap74 -/
-/

-- [L495, next L496  section]
/-
/-! ## HalitZiyaKARTALShellBox74 -/
-/

-- [L553, next L554  section]
/-
/-! ## HalitZiyaKARTALShellEquation74 -/
-/

-- [L614, next L615  section]
/-
/-! ## HalitZiyaKARTALShellClock74 -/
-/

-- [L711, next L712  section]
/-
/-! ## HalitZiyaKARTALShellLoad74 -/
-/

-- [L779, next L780  section]
/-
/-! ## HalitZiyaKARTALActiveMotionFee74 -/
-/

-- [L810, next L811  section]
/-
/-! ## HalitZiyaKARTALShellCurrent74 -/
-/

-- [L881, next L882  section]
/-
/-! ## HalitZiyaKARTALLiveRouter74 -/
-/

-- [L929, next L930  section]
/-
/-! ## HalitZiyaKARTALActiveFinish74 -/
-/

-- [L989, next L990  section]
/-
/-! ## HalitZiyaKARTALActiveMarch74 -/
-/

-- [L1039, next L1040  section]
/-
/-! ## HalitZiyaKARTALActivePinLaw74 -/
-/

-- [L1118, next L1119  section]
/-
/-! ## HalitZiyaKARTALActivePinPart74 -/
-/

-- [L1182, next L1183  section]
/-
/-! ## HalitZiyaKARTALActivePinStage74 -/
-/

-- [L1250, next L1251  section]
/-
/-! ## HalitZiyaKARTALActivePinJoin74 -/
-/

-- [L1318, next L1319  section]
/-
/-! ## HalitZiyaKARTALActivePin74 -/
-/

-- [L1385, next L1386  section]
/-
/-! ## HalitZiyaKARTALActiveEmit74 -/
-/

-- [L1423, next L1424  section]
/-
/-! ## HalitZiyaKARTALActiveMotions74 -/
-/

-- [L1471, next L1472  section]
/-
/-! ## HalitZiyaKARTALColdBook74 -/
-/

-- [L1539, next L1540  section]
/-
/-! ## HalitZiyaKARTALColdFull74 -/
-/

-- [L1608, next L1609  section]
/-
/-! ## HalitZiyaKARTALColdNow74 -/
-/

-- [L1676, next L1677  section]
/-
/-! ## HalitZiyaKARTALColdShelf74 -/
-/

-- [L1744, next L1745  section]
/-
/-! ## HalitZiyaKARTALDuetBank74 -/
-/

-- [L1776, next L1777  section]
/-
/-! ## HalitZiyaKARTALDuetCharge74 -/
-/

-- [L1848, next L1849  section]
/-
/-! ## HalitZiyaKARTALDuetBound74 -/
-/

-- [L1896, next L1897  section]
/-
/-! ## HalitZiyaKARTALDuetActual74 -/
-/

-- [L1965, next L1966  section]
/-
/-! ## HalitZiyaKARTALDuetDeck74 -/
-/

-- [L2005, next L2006  section]
/-
/-! ## HalitZiyaKARTALMidPlain74 -/
-/

-- [L2058, next L2059  section]
/-
/-! ## HalitZiyaKARTALShelfDuet74 -/
-/

-- [L2151, next L2152  section]
/-
/-! ## HalitZiyaKARTALShelfVisible74 -/
-/

-- [L2215, next L2216  section]
/-
/-! ## HalitZiyaKARTALShelfLayer74 -/
-/

-- [L2276, next L2277  section]
/-
/-! ## HalitZiyaKARTALShelfShort74 -/
-/

-- [L2329, next L2330  section]
/-
/-! ## HalitZiyaKARTALShelfNormal74 -/
-/

-- [L2392, next L2393  section]
/-
/-! ## HalitZiyaKARTALShelfFees74 -/
-/

-- [L2450, next L2451  section]
/-
/-! ## HalitZiyaKARTALTickPack74 -/
-/

-- [L2519, next L2520  section]
/-
/-! ## HalitZiyaKARTALDuet74 -/
-/

-- [L2585, next L2586  section]
/-
/-! ## HalitZiyaKARTALDuetSeries74 -/
-/

-- [L2648, next L2649  section]
/-
/-! ## HalitZiyaKARTALDuetRollLaw74 -/
-/

-- ===== Submission/HalitZiyaKARTAL_28_SelectedStreamsAndWalkCosts.lean (14 comments) =====

-- [L4, next L7  section]
/-
/-! # 28 · Selected streams and walk costs -/
-/

-- [L6, next L7  section]
/-
/-! ## HalitZiyaKARTALHeightData74 -/
-/

-- [L89, next L90  section]
/-
/-! ## HalitZiyaKARTALGetStreams74 -/
-/

-- [L195, next L196  section]
/-
/-! ## HalitZiyaKARTALDispatchStreams74 -/
-/

-- [L304, next L305  section]
/-
/-! ## HalitZiyaKARTALSpan74 -/
-/

-- [L419, next L420  section]
/-
/-! ## HalitZiyaKARTALHeightStreams74 -/
-/

-- [L465, next L466  section]
/-
/-! ## HalitZiyaKARTALSelectedStreams74 -/
-/

-- [L512, next L513  section]
/-
/-! ## HalitZiyaKARTALRide74 -/
-/

-- [L550, next L551  section]
/-
/-! ## HalitZiyaKARTALRiseLayer74 -/
-/

-- [L594, next L595  section]
/-
/-! ## HalitZiyaKARTALWalkLayer74 -/
-/

-- [L649, next L650  section]
/-
/-! ## HalitZiyaKARTALStepAccess74 -/
-/

-- [L712, next L713  section]
/-
/-! ## HalitZiyaKARTALWalkCompile74 -/
-/

-- [L796, next L797  section]
/-
/-! ## HalitZiyaKARTALWalkFee74 -/
-/

-- [L846, next L847  section]
/-
/-! ## HalitZiyaKARTALBandBill74 -/
-/

-- ===== Submission/HalitZiyaKARTAL_29_WalshWrappersAndTiming.lean (39 comments) =====

-- [L4, next L7  section]
/-
/-! # 29 · Walsh wrappers and timed assemblies -/
-/

-- [L6, next L7  section]
/-
/-! ## HalitZiyaKARTALCollect74 -/
-/

-- [L49, next L50  section]
/-
/-! ## HalitZiyaKARTALUnit74 -/
-/

-- [L115, next L116  section]
/-
/-! ## HalitZiyaKARTALReal74 -/
-/

-- [L182, next L183  section]
/-
/-! ## HalitZiyaKARTALUpper74 -/
-/

-- [L251, next L252  section]
/-
/-! ## HalitZiyaKARTALOps74 -/
-/

-- [L290, next L291  section]
/-
/-! ## HalitZiyaKARTALPairing74 -/
-/

-- [L361, next L362  section]
/-
/-! ## HalitZiyaKARTALMask74 -/
-/

-- [L445, next L446  section]
/-
/-! ## HalitZiyaKARTALMaskCode74 -/
-/

-- [L533, next L534  section]
/-
/-! ## HalitZiyaKARTALTest74 -/
-/

-- [L596, next L597  section]
/-
/-! ## HalitZiyaKARTALGuardSign74 -/
-/

-- [L682, next L683  section]
/-
/-! ## HalitZiyaKARTALWeights74 -/
-/

-- [L765, next L766  section]
/-
/-! ## HalitZiyaKARTALScales74 -/
-/

-- [L855, next L856  section]
/-
/-! ## HalitZiyaKARTALParts74 -/
-/

-- [L930, next L931  section]
/-
/-! ## HalitZiyaKARTALCuts74 -/
-/

-- [L1015, next L1016  section]
/-
/-! ## HalitZiyaKARTALGuardOrder74 -/
-/

-- [L1115, next L1116  section]
/-
/-! ## HalitZiyaKARTALEdit74 -/
-/

-- [L1229, next L1230  section]
/-
/-! ## HalitZiyaKARTALTower74 -/
-/

-- [L1316, next L1317  section]
/-
/-! ## HalitZiyaKARTALLead74 -/
-/

-- [L1382, next L1383  section]
/-
/-! ## HalitZiyaKARTALPass74 -/
-/

-- [L1463, next L1464  section]
/-
/-! ## HalitZiyaKARTALAtomPay74 -/
-/

-- [L1539, next L1540  section]
/-
/-! ## HalitZiyaKARTALInitial74 -/
-/

-- [L1607, next L1608  section]
/-
/-! ## HalitZiyaKARTALJoinOps74 -/
-/

-- [L1637, next L1638  section]
/-
/-! ## HalitZiyaKARTALFold74 -/
-/

-- [L1676, next L1677  section]
/-
/-! ## HalitZiyaKARTALTrace74 -/
-/

-- [L1746, next L1747  section]
/-
/-! ## HalitZiyaKARTALTwin74 -/
-/

-- [L1828, next L1829  section]
/-
/-! ## HalitZiyaKARTALSlice74 -/
-/

-- [L1905, next L1906  section]
/-
/-! ## HalitZiyaKARTALInitialBand74 -/
-/

-- [L1999, next L2000  section]
/-
/-! ## HalitZiyaKARTALLift74 -/
-/

-- [L2098, next L2099  section]
/-
/-! ## HalitZiyaKARTALBranch74 -/
-/

-- [L2183, next L2184  section]
/-
/-! ## HalitZiyaKARTALWrappers74 -/
-/

-- [L2193, next L2196  theorem all (mode : Bool) : Emit.Wraps (F:=F) mode := by]
/-
/-- Native uniform generators for all ordinary stages in the traversal.
    Each case realizes the exact rows at the specified slot and selector.
    Live program generation is independent of these wrappers. -/
-/

-- [L2209, next L2210  section]
/-
/-! ## HalitZiyaKARTALWindows74 -/
-/

-- [L2239, next L2240  section]
/-
/-! ## HalitZiyaKARTALCurrentFilter74 -/
-/

-- [L2307, next L2308  section]
/-
/-! ## HalitZiyaKARTALCenterMove74 -/
-/

-- [L2366, next L2367  section]
/-
/-! ## HalitZiyaKARTALFive74 -/
-/

-- [L2409, next L2410  section]
/-
/-! ## HalitZiyaKARTALComplete74 -/
-/

-- [L2445, next L2446  section]
/-
/-! ## HalitZiyaKARTALFour74 -/
-/

-- [L2500, next L2501  section]
/-
/-! ## HalitZiyaKARTALAcrossTime74 -/
-/

-- ===== Submission/HalitZiyaKARTAL_30_ExteriorTablesAndDenseCharts.lean (49 comments) =====

-- [L5, next L8  section]
/-
/-! # 30 · Exterior tables and dense charts -/
-/

-- [L7, next L8  section]
/-
/-! ## HalitZiyaKARTALOuterLoad74 -/
-/

-- [L91, next L92  section]
/-
/-! ## HalitZiyaKARTALOuterGate74 -/
-/

-- [L167, next L168  section]
/-
/-! ## HalitZiyaKARTALOuterGather74 -/
-/

-- [L241, next L242  section]
/-
/-! ## HalitZiyaKARTALOuterMove74 -/
-/

-- [L348, next L349  section]
/-
/-! ## HalitZiyaKARTALOuterErase74 -/
-/

-- [L455, next L456  section]
/-
/-! ## HalitZiyaKARTALOuterGrid74 -/
-/

-- [L577, next L578  section]
/-
/-! ## HalitZiyaKARTALOuterLevel74 -/
-/

-- [L649, next L650  section]
/-
/-! ## HalitZiyaKARTALOuterFive74 -/
-/

-- [L722, next L723  section]
/-
/-! ## HalitZiyaKARTALOuterTree74 -/
-/

-- [L850, next L851  section]
/-
/-! ## HalitZiyaKARTALOuterNeed74 -/
-/

-- [L899, next L900  section]
/-
/-! ## HalitZiyaKARTALOuterTask74 -/
-/

-- [L943, next L944  section]
/-
/-! ## HalitZiyaKARTALOuterAccess74 -/
-/

-- [L1034, next L1035  section]
/-
/-! ## HalitZiyaKARTALOuterStep74 -/
-/

-- [L1106, next L1107  section]
/-
/-! ## HalitZiyaKARTALOuterLayer74 -/
-/

-- [L1206, next L1207  section]
/-
/-! ## HalitZiyaKARTALOuterTable74 -/
-/

-- [L1295, next L1296  section]
/-
/-! ## HalitZiyaKARTALOuterRoot74 -/
-/

-- [L1387, next L1388  section]
/-
/-! ## HalitZiyaKARTALOuterPhysical74 -/
-/

-- [L1465, next L1466  section]
/-
/-! ## HalitZiyaKARTALColdInterval74 -/
-/

-- [L1561, next L1562  section]
/-
/-! ## HalitZiyaKARTALColdFields74 -/
-/

-- [L1677, next L1678  section]
/-
/-! ## HalitZiyaKARTALColdSlice74 -/
-/

-- [L1757, next L1758  section]
/-
/-! ## HalitZiyaKARTALColdMasks74 -/
-/

-- [L1843, next L1844  section]
/-
/-! ## HalitZiyaKARTALColdRecode74 -/
-/

-- [L1913, next L1914  section]
/-
/-! ## HalitZiyaKARTALColdMove74 -/
-/

-- [L1978, next L1979  section]
/-
/-! ## HalitZiyaKARTALColdLift74 -/
-/

-- [L2045, next L2046  section]
/-
/-! ## HalitZiyaKARTALColdPerm74 -/
-/

-- [L2106, next L2107  section]
/-
/-! ## HalitZiyaKARTALColdMemo74 -/
-/

-- [L2176, next L2177  section]
/-
/-! ## HalitZiyaKARTALColdSand74 -/
-/

-- [L2230, next L2231  section]
/-
/-! ## HalitZiyaKARTALEdgeInterface74 -/
-/

-- [L2298, next L2299  section]
/-
/-! ## HalitZiyaKARTALEdgeLeg74 -/
-/

-- [L2379, next L2380  section]
/-
/-! ## HalitZiyaKARTALBitLaw74 -/
-/

-- [L2427, next L2428  section]
/-
/-! ## HalitZiyaKARTALDenseTarget74 -/
-/

-- [L2450, next L2451  section]
/-
/-! ## HalitZiyaKARTALDenseRank74 -/
-/

-- [L2480, next L2481  section]
/-
/-! ## HalitZiyaKARTALDenseDirect74 -/
-/

-- [L2522, next L2523  section]
/-
/-! ## HalitZiyaKARTALDenseTile74 -/
-/

-- [L2562, next L2563  section]
/-
/-! ## HalitZiyaKARTALDenseExpand74 -/
-/

-- [L2605, next L2606  section]
/-
/-! ## HalitZiyaKARTALDenseChart74 -/
-/

-- [L2671, next L2672  section]
/-
/-! ## HalitZiyaKARTALDenseOver74 -/
-/

-- [L2731, next L2732  section]
/-
/-! ## HalitZiyaKARTALDenseSibling74 -/
-/

-- [L2792, next L2793  section]
/-
/-! ## HalitZiyaKARTALColdHeight74 -/
-/

-- [L2861, next L2862  section]
/-
/-! ## HalitZiyaKARTALColdPrev74 -/
-/

-- [L2909, next L2910  section]
/-
/-! ## HalitZiyaKARTALColdCycle74 -/
-/

-- [L2951, next L2952  section]
/-
/-! ## HalitZiyaKARTALDenseMemo74 -/
-/

-- [L2999, next L3000  section]
/-
/-! ## HalitZiyaKARTALDenseAxis74 -/
-/

-- [L3034, next L3035  section]
/-
/-! ## HalitZiyaKARTALDenseFeed74 -/
-/

-- [L3097, next L3098  section]
/-
/-! ## HalitZiyaKARTALDenseProvide74 -/
-/

-- [L3142, next L3143  section]
/-
/-! ## HalitZiyaKARTALDenseStep74 -/
-/

-- [L3198, next L3199  section]
/-
/-! ## HalitZiyaKARTALDenseBuilder74 -/
-/

-- [L3256, next L3257  section]
/-
/-! ## HalitZiyaKARTALDenseFrom74 -/
-/

-- ===== Submission/HalitZiyaKARTAL_31_SignedSweepsAndFrozenLayouts.lean (57 comments) =====

-- [L5, next L8  section]
/-
/-! # 31 · Signed sweeps, frozen layouts and gates -/
-/

-- [L7, next L8  section]
/-
/-! ## HalitZiyaKARTALDuetPad74 -/
-/

-- [L67, next L68  section]
/-
/-! ## HalitZiyaKARTALDuetDiff74 -/
-/

-- [L126, next L127  section]
/-
/-! ## HalitZiyaKARTALDuetPack74 -/
-/

-- [L194, next L195  section]
/-
/-! ## HalitZiyaKARTALDuetAdd74 -/
-/

-- [L273, next L274  section]
/-
/-! ## HalitZiyaKARTALDuetMap74 -/
-/

-- [L345, next L346  section]
/-
/-! ## HalitZiyaKARTALShellLift74 -/
-/

-- [L376, next L377  section]
/-
/-! ## HalitZiyaKARTALShellReady74 -/
-/

-- [L434, next L435  section]
/-
/-! ## HalitZiyaKARTALShellAssemble74 -/
-/

-- [L504, next L505  section]
/-
/-! ## HalitZiyaKARTALDuetFlow74 -/
-/

-- [L554, next L555  section]
/-
/-! ## HalitZiyaKARTALDuetOccupy74 -/
-/

-- [L602, next L603  section]
/-
/-! ## HalitZiyaKARTALDuetBoost74 -/
-/

-- [L674, next L675  section]
/-
/-! ## HalitZiyaKARTALDuetRoll74 -/
-/

-- [L735, next L736  section]
/-
/-! ## HalitZiyaKARTALDuetChainLaw74 -/
-/

-- [L790, next L791  section]
/-
/-! ## HalitZiyaKARTALDuetChain74 -/
-/

-- [L868, next L869  section]
/-
/-! ## HalitZiyaKARTALDuetPass74 -/
-/

-- [L923, next L924  section]
/-
/-! ## HalitZiyaKARTALDuetEngine74 -/
-/

-- [L976, next L977  section]
/-
/-! ## HalitZiyaKARTALDuetIndex74 -/
-/

-- [L1031, next L1032  section]
/-
/-! ## HalitZiyaKARTALMidEmit74 -/
-/

-- [L1090, next L1091  section]
/-
/-! ## HalitZiyaKARTALDuetPrepare74 -/
-/

-- [L1139, next L1140  section]
/-
/-! ## HalitZiyaKARTALDuetCompile74 -/
-/

-- [L1195, next L1196  section]
/-
/-! ## HalitZiyaKARTALColdStep74 -/
-/

-- [L1248, next L1249  section]
/-
/-! ## HalitZiyaKARTALColdDown74 -/
-/

-- [L1300, next L1301  section]
/-
/-! ## HalitZiyaKARTALColdRouter74 -/
-/

-- [L1355, next L1356  section]
/-
/-! ## HalitZiyaKARTALColdCell74 -/
-/

-- [L1397, next L1398  section]
/-
/-! ## HalitZiyaKARTALColdParts74 -/
-/

-- [L1431, next L1432  section]
/-
/-! ## HalitZiyaKARTALColdLive74 -/
-/

-- [L1488, next L1489  section]
/-
/-! ## HalitZiyaKARTALShelfScale74 -/
-/

-- [L1538, next L1539  section]
/-
/-! ## HalitZiyaKARTALShelfGeometry74 -/
-/

-- [L1603, next L1604  section]
/-
/-! ## HalitZiyaKARTALGuardRank74 -/
-/

-- [L1660, next L1661  section]
/-
/-! ## HalitZiyaKARTALTurn74 -/
-/

-- [L1717, next L1718  section]
/-
/-! ## HalitZiyaKARTALTurnRead74 -/
-/

-- [L1774, next L1775  section]
/-
/-! ## HalitZiyaKARTALTurnFocus74 -/
-/

-- [L1815, next L1816  section]
/-
/-! ## HalitZiyaKARTALTurnCode74 -/
-/

-- [L1880, next L1881  section]
/-
/-! ## HalitZiyaKARTALTurnBox74 -/
-/

-- [L1931, next L1932  section]
/-
/-! ## HalitZiyaKARTALLayerDecode74 -/
-/

-- [L1972, next L1973  section]
/-
/-! ## HalitZiyaKARTALLayerData74 -/
-/

-- [L2033, next L2034  section]
/-
/-! ## HalitZiyaKARTALLayerBranches74 -/
-/

-- [L2099, next L2100  section]
/-
/-! ## HalitZiyaKARTALLayerSelect74 -/
-/

-- [L2182, next L2183  section]
/-
/-! ## HalitZiyaKARTALTickData74 -/
-/

-- [L2258, next L2259  section]
/-
/-! ## HalitZiyaKARTALTickPick74 -/
-/

-- [L2339, next L2340  section]
/-
/-! ## HalitZiyaKARTALTickCode74 -/
-/

-- [L2416, next L2417  section]
/-
/-! ## HalitZiyaKARTALTickFields74 -/
-/

-- [L2492, next L2493  section]
/-
/-! ## HalitZiyaKARTALTwoFeeds74 -/
-/

-- [L2570, next L2571  section]
/-
/-! ## HalitZiyaKARTALExchange74 -/
-/

-- [L2654, next L2655  section]
/-
/-! ## HalitZiyaKARTALTickMix74 -/
-/

-- [L2710, next L2711  section]
/-
/-! ## HalitZiyaKARTALDuetPlanner74 -/
-/

-- [L2768, next L2769  section]
/-
/-! ## HalitZiyaKARTALDuetTimeData74 -/
-/

-- [L2858, next L2859  section]
/-
/-! ## HalitZiyaKARTALDuetTimed74 -/
-/

-- [L2918, next L2919  section]
/-
/-! ## HalitZiyaKARTALMidTimed74 -/
-/

-- [L3002, next L3003  section]
/-
/-! ## HalitZiyaKARTALGateOwner74 -/
-/

-- [L3053, next L3054  section]
/-
/-! ## HalitZiyaKARTALGateFind74 -/
-/

-- [L3095, next L3096  section]
/-
/-! ## HalitZiyaKARTALGateStats74 -/
-/

-- [L3152, next L3153  section]
/-
/-! ## HalitZiyaKARTALGateBounds74 -/
-/

-- [L3188, next L3189  section]
/-
/-! ## HalitZiyaKARTALGateMeta74 -/
-/

-- [L3262, next L3263  section]
/-
/-! ## HalitZiyaKARTALGateDecode74 -/
-/

-- [L3329, next L3330  section]
/-
/-! ## HalitZiyaKARTALGateXor74 -/
-/

-- ===== Submission/HalitZiyaKARTAL_32_TickProgramsAndPivots.lean (69 comments) =====

-- [L4, next L7  section]
/-
/-! # 32 · Tick programs, chart changes and pivots -/
-/

-- [L6, next L7  section]
/-
/-! ## HalitZiyaKARTALEdgeBatch74 -/
-/

-- [L91, next L92  section]
/-
/-! ## HalitZiyaKARTALEdgeCombine74 -/
-/

-- [L165, next L166  section]
/-
/-! ## HalitZiyaKARTALEdgeStep74 -/
-/

-- [L234, next L235  section]
/-
/-! ## HalitZiyaKARTALEdgeTable74 -/
-/

-- [L345, next L346  section]
/-
/-! ## HalitZiyaKARTALEdgeData74 -/
-/

-- [L423, next L424  section]
/-
/-! ## HalitZiyaKARTALEdgeSource74 -/
-/

-- [L507, next L508  section]
/-
/-! ## HalitZiyaKARTALEdgeEnding74 -/
-/

-- [L568, next L569  section]
/-
/-! ## HalitZiyaKARTALEdgeFinish74 -/
-/

-- [L646, next L647  section]
/-
/-! ## HalitZiyaKARTALEdgeMoving74 -/
-/

-- [L716, next L717  section]
/-
/-! ## HalitZiyaKARTALEdgeMover74 -/
-/

-- [L772, next L773  section]
/-
/-! ## HalitZiyaKARTALTickStage74 -/
-/

-- [L857, next L858  section]
/-
/-! ## HalitZiyaKARTALTickCore74 -/
-/

-- [L944, next L945  section]
/-
/-! ## HalitZiyaKARTALMixRange74 -/
-/

-- [L1023, next L1024  section]
/-
/-! ## HalitZiyaKARTALMixFeed74 -/
-/

-- [L1090, next L1091  section]
/-
/-! ## HalitZiyaKARTALMixCode74 -/
-/

-- [L1158, next L1159  section]
/-
/-! ## HalitZiyaKARTALMixChoose74 -/
-/

-- [L1234, next L1235  section]
/-
/-! ## HalitZiyaKARTALMixFixed74 -/
-/

-- [L1311, next L1312  section]
/-
/-! ## HalitZiyaKARTALTwinCall74 -/
-/

-- [L1366, next L1367  section]
/-
/-! ## HalitZiyaKARTALTwinProgram74 -/
-/

-- [L1447, next L1448  section]
/-
/-! ## HalitZiyaKARTALTwinWords74 -/
-/

-- [L1522, next L1523  section]
/-
/-! ## HalitZiyaKARTALTwinInput74 -/
-/

-- [L1602, next L1603  section]
/-
/-! ## HalitZiyaKARTALTwinOutput74 -/
-/

-- [L1661, next L1662  section]
/-
/-! ## HalitZiyaKARTALEdgeScale74 -/
-/

-- [L1743, next L1744  section]
/-
/-! ## HalitZiyaKARTALEdgeScaled74 -/
-/

-- [L1805, next L1806  section]
/-
/-! ## HalitZiyaKARTALEdgeMix74 -/
-/

-- [L1898, next L1899  section]
/-
/-! ## HalitZiyaKARTALEdgeMixed74 -/
-/

-- [L1957, next L1958  section]
/-
/-! ## HalitZiyaKARTALRecodeTable74 -/
-/

-- [L1987, next L1988  section]
/-
/-! ## HalitZiyaKARTALRecodeXor74 -/
-/

-- [L2033, next L2034  section]
/-
/-! ## HalitZiyaKARTALRecodeEdge74 -/
-/

-- [L2076, next L2077  section]
/-
/-! ## HalitZiyaKARTALRecodeList74 -/
-/

-- [L2124, next L2125  section]
/-
/-! ## HalitZiyaKARTALRecodeOut74 -/
-/

-- [L2168, next L2169  section]
/-
/-! ## HalitZiyaKARTALRecodeInput74 -/
-/

-- [L2213, next L2214  section]
/-
/-! ## HalitZiyaKARTALRecodeOutput74 -/
-/

-- [L2268, next L2269  section]
/-
/-! ## HalitZiyaKARTALRecodeGood74 -/
-/

-- [L2313, next L2314  section]
/-
/-! ## HalitZiyaKARTALRecodeBody74 -/
-/

-- [L2363, next L2364  section]
/-
/-! ## HalitZiyaKARTALRechart74 -/
-/

-- [L2414, next L2415  section]
/-
/-! ## HalitZiyaKARTALEdgeLabels74 -/
-/

-- [L2490, next L2491  section]
/-
/-! ## HalitZiyaKARTALEdgePacket74 -/
-/

-- [L2578, next L2579  section]
/-
/-! ## HalitZiyaKARTALMixTable74 -/
-/

-- [L2690, next L2691  section]
/-
/-! ## HalitZiyaKARTALEdgeTile74 -/
-/

-- [L2756, next L2757  section]
/-
/-! ## HalitZiyaKARTALEdgeProgram74 -/
-/

-- [L2828, next L2829  section]
/-
/-! ## HalitZiyaKARTALVarPacket74 -/
-/

-- [L2895, next L2896  section]
/-
/-! ## HalitZiyaKARTALTwinProduce74 -/
-/

-- [L2954, next L2955  section]
/-
/-! ## HalitZiyaKARTALAxisBits74 -/
-/

-- [L2998, next L2999  section]
/-
/-! ## HalitZiyaKARTALAxisCells74 -/
-/

-- [L3065, next L3066  section]
/-
/-! ## HalitZiyaKARTALAxisSpace74 -/
-/

-- [L3120, next L3121  section]
/-
/-! ## HalitZiyaKARTALAxisIndex74 -/
-/

-- [L3160, next L3161  section]
/-
/-! ## HalitZiyaKARTALAxisRead74 -/
-/

-- [L3262, next L3263  section]
/-
/-! ## HalitZiyaKARTALAxisTag74 -/
-/

-- [L3311, next L3312  section]
/-
/-! ## HalitZiyaKARTALAxisRoll74 -/
-/

-- [L3357, next L3358  section]
/-
/-! ## HalitZiyaKARTALAxisInvert74 -/
-/

-- [L3412, next L3413  section]
/-
/-! ## HalitZiyaKARTALAxisFused74 -/
-/

-- [L3453, next L3454  section]
/-
/-! ## HalitZiyaKARTALEdgeLocal74 -/
-/

-- [L3516, next L3517  section]
/-
/-! ## HalitZiyaKARTALAxisShell74 -/
-/

-- [L3564, next L3565  section]
/-
/-! ## HalitZiyaKARTALLayerEnd74 -/
-/

-- [L3638, next L3639  section]
/-
/-! ## HalitZiyaKARTALPhaseBlock81 -/
-/

-- [L3712, next L3713  section]
/-
/-! ## HalitZiyaKARTALBlockRows81 -/
-/

-- [L3774, next L3775  section]
/-
/-! ## HalitZiyaKARTALPivot74 -/
-/

-- [L3846, next L3847  section]
/-
/-! ## HalitZiyaKARTALPivotWord74 -/
-/

-- [L3925, next L3926  section]
/-
/-! ## HalitZiyaKARTALPivotDest74 -/
-/

-- [L3989, next L3990  section]
/-
/-! ## HalitZiyaKARTALPivotInverse74 -/
-/

-- [L4046, next L4047  section]
/-
/-! ## HalitZiyaKARTALPivotTables74 -/
-/

-- [L4107, next L4108  section]
/-
/-! ## HalitZiyaKARTALPivotDisp74 -/
-/

-- [L4171, next L4172  section]
/-
/-! ## HalitZiyaKARTALPivotPair74 -/
-/

-- [L4226, next L4227  section]
/-
/-! ## HalitZiyaKARTALPivotPath74 -/
-/

-- [L4273, next L4274  section]
/-
/-! ## HalitZiyaKARTALPivotSteps81 -/
-/

-- [L4341, next L4342  section]
/-
/-! ## HalitZiyaKARTALPivotCoeffs81 -/
-/

-- [L4402, next L4403  section]
/-
/-! ## HalitZiyaKARTALPivotPacket81 -/
-/

-- ===== Submission/HalitZiyaKARTAL_33_GateEvaluationAndGuardChecks.lean (35 comments) =====

-- [L4, next L7  section]
/-
/-! # 33 · Gate evaluation and guard checks -/
-/

-- [L6, next L7  section]
/-
/-! ## HalitZiyaKARTALGateTariff74 -/
-/

-- [L64, next L65  section]
/-
/-! ## HalitZiyaKARTALGatePop74 -/
-/

-- [L148, next L149  section]
/-
/-! ## HalitZiyaKARTALGatePay74 -/
-/

-- [L229, next L230  section]
/-
/-! ## HalitZiyaKARTALGateRead74 -/
-/

-- [L297, next L298  section]
/-
/-! ## HalitZiyaKARTALGatePeek74 -/
-/

-- [L358, next L359  section]
/-
/-! ## HalitZiyaKARTALGateState74 -/
-/

-- [L423, next L424  section]
/-
/-! ## HalitZiyaKARTALGateMove74 -/
-/

-- [L503, next L504  section]
/-
/-! ## HalitZiyaKARTALGateProbe74 -/
-/

-- [L583, next L584  section]
/-
/-! ## HalitZiyaKARTALGateKeys74 -/
-/

-- [L647, next L648  section]
/-
/-! ## HalitZiyaKARTALGatePacket74 -/
-/

-- [L731, next L732  section]
/-
/-! ## HalitZiyaKARTALGateEntry74 -/
-/

-- [L802, next L803  section]
/-
/-! ## HalitZiyaKARTALGateFold74 -/
-/

-- [L881, next L882  section]
/-
/-! ## HalitZiyaKARTALGateParity74 -/
-/

-- [L951, next L952  section]
/-
/-! ## HalitZiyaKARTALGateGrid74 -/
-/

-- [L1035, next L1036  section]
/-
/-! ## HalitZiyaKARTALGateSignal74 -/
-/

-- [L1104, next L1105  section]
/-
/-! ## HalitZiyaKARTALGateRule74 -/
-/

-- [L1182, next L1183  section]
/-
/-! ## HalitZiyaKARTALGateValue74 -/
-/

-- [L1269, next L1270  section]
/-
/-! ## HalitZiyaKARTALGateLine74 -/
-/

-- [L1358, next L1359  section]
/-
/-! ## HalitZiyaKARTALGateEdge74 -/
-/

-- [L1440, next L1441  section]
/-
/-! ## HalitZiyaKARTALGateCompile74 -/
-/

-- [L1517, next L1518  section]
/-
/-! ## HalitZiyaKARTALGateNeed74 -/
-/

-- [L1587, next L1588  section]
/-
/-! ## HalitZiyaKARTALGuardPull74 -/
-/

-- [L1680, next L1681  section]
/-
/-! ## HalitZiyaKARTALGuardFields74 -/
-/

-- [L1735, next L1736  section]
/-
/-! ## HalitZiyaKARTALGuardShape74 -/
-/

-- [L1794, next L1795  section]
/-
/-! ## HalitZiyaKARTALGuardKeep74 -/
-/

-- [L1863, next L1864  section]
/-
/-! ## HalitZiyaKARTALGuardPack74 -/
-/

-- [L1909, next L1910  section]
/-
/-! ## HalitZiyaKARTALGuardMatches74 -/
-/

-- [L1959, next L1960  section]
/-
/-! ## HalitZiyaKARTALGuardSend74 -/
-/

-- [L2004, next L2005  section]
/-
/-! ## HalitZiyaKARTALGuardTape74 -/
-/

-- [L2063, next L2064  section]
/-
/-! ## HalitZiyaKARTALGuardWitness74 -/
-/

-- [L2091, next L2092  section]
/-
/-! ## HalitZiyaKARTALGuardCore74 -/
-/

-- [L2158, next L2159  section]
/-
/-! ## HalitZiyaKARTALGuardLedger74 -/
-/

-- [L2207, next L2208  section]
/-
/-! ## HalitZiyaKARTALGuardCheck74 -/
-/

-- [L2251, next L2252  section]
/-
/-! ## HalitZiyaKARTALGuardLegal74 -/
-/

-- ===== Submission/HalitZiyaKARTAL_34_FrozenChildrenAndExteriorCosts.lean (37 comments) =====

-- [L4, next L7  section]
/-
/-! # 34 · Frozen children and exterior costs -/
-/

-- [L6, next L7  section]
/-
/-! ## HalitZiyaKARTALOuterHorner74 -/
-/

-- [L76, next L77  section]
/-
/-! ## HalitZiyaKARTALOuterUncut74 -/
-/

-- [L113, next L114  section]
/-
/-! ## HalitZiyaKARTALOuterShort74 -/
-/

-- [L143, next L144  section]
/-
/-! ## HalitZiyaKARTALColdLaws74 -/
-/

-- [L184, next L185  section]
/-
/-! ## HalitZiyaKARTALColdRun74 -/
-/

-- [L226, next L227  section]
/-
/-! ## HalitZiyaKARTALColdDispatch74 -/
-/

-- [L300, next L301  section]
/-
/-! ## HalitZiyaKARTALOuterBranch74 -/
-/

-- [L375, next L376  section]
/-
/-! ## HalitZiyaKARTALShelfCompile74 -/
-/

-- [L445, next L446  section]
/-
/-! ## HalitZiyaKARTALShelfBand74 -/
-/

-- [L525, next L526  section]
/-
/-! ## HalitZiyaKARTALShelfAt74 -/
-/

-- [L589, next L590  section]
/-
/-! ## HalitZiyaKARTALColdLevels74 -/
-/

-- [L647, next L648  section]
/-
/-! ## HalitZiyaKARTALColdCenter74 -/
-/

-- [L680, next L681  section]
/-
/-! ## HalitZiyaKARTALColdRates74 -/
-/

-- [L747, next L748  section]
/-
/-! ## HalitZiyaKARTALOuterPaid74 -/
-/

-- [L823, next L824  section]
/-
/-! ## HalitZiyaKARTALOuterShape74 -/
-/

-- [L863, next L864  section]
/-
/-! ## HalitZiyaKARTALOuterChild74 -/
-/

-- [L937, next L938  section]
/-
/-! ## HalitZiyaKARTALColdFrozen74 -/
-/

-- [L978, next L979  section]
/-
/-! ## HalitZiyaKARTALColdDirect74 -/
-/

-- [L1036, next L1037  section]
/-
/-! ## HalitZiyaKARTALColdLink74 -/
-/

-- [L1078, next L1079  section]
/-
/-! ## HalitZiyaKARTALColdActual74 -/
-/

-- [L1140, next L1141  section]
/-
/-! ## HalitZiyaKARTALColdShift74 -/
-/

-- [L1233, next L1234  section]
/-
/-! ## HalitZiyaKARTALColdPlace74 -/
-/

-- [L1281, next L1282  section]
/-
/-! ## HalitZiyaKARTALColdBody74 -/
-/

-- [L1364, next L1365  section]
/-
/-! ## HalitZiyaKARTALColdPower74 -/
-/

-- [L1407, next L1408  section]
/-
/-! ## HalitZiyaKARTALColdSmall74 -/
-/

-- [L1487, next L1488  section]
/-
/-! ## HalitZiyaKARTALColdLower74 -/
-/

-- [L1566, next L1567  section]
/-
/-! ## HalitZiyaKARTALColdFee74 -/
-/

-- [L1642, next L1643  section]
/-
/-! ## HalitZiyaKARTALColdReady74 -/
-/

-- [L1751, next L1752  section]
/-
/-! ## HalitZiyaKARTALColdSupply74 -/
-/

-- [L1846, next L1847  section]
/-
/-! ## HalitZiyaKARTALOuterNative74 -/
-/

-- [L1934, next L1935  section]
/-
/-! ## HalitZiyaKARTALOuterShelf74 -/
-/

-- [L1984, next L1985  section]
/-
/-! ## HalitZiyaKARTALColdAtOuter74 -/
-/

-- [L2066, next L2067  section]
/-
/-! ## HalitZiyaKARTALShelfNeed74 -/
-/

-- [L2144, next L2145  section]
/-
/-! ## HalitZiyaKARTALColdLabel74 -/
-/

-- [L2202, next L2203  section]
/-
/-! ## HalitZiyaKARTALColdMasksAt74 -/
-/

-- [L2254, next L2255  section]
/-
/-! ## HalitZiyaKARTALColdFinish74 -/
-/

-- ===== Submission/HalitZiyaKARTAL_35_CorrectionStreams.lean (13 comments) =====

-- [L4, next L7  section]
/-
/-! # 35 · Gathering the two correction streams -/
-/

-- [L6, next L7  section]
/-
/-! ## HalitZiyaKARTALPrefix74 -/
-/

-- [L76, next L77  section]
/-
/-! ## HalitZiyaKARTALDepotRank74 -/
-/

-- [L149, next L150  section]
/-
/-! ## HalitZiyaKARTALDepotBasic74 -/
-/

-- [L213, next L214  section]
/-
/-! ## HalitZiyaKARTALDepotEdge74 -/
-/

-- [L274, next L275  section]
/-
/-! ## HalitZiyaKARTALGatherRecords74 -/
-/

-- [L348, next L349  section]
/-
/-! ## HalitZiyaKARTALUpFull74 -/
-/

-- [L428, next L429  section]
/-
/-! ## HalitZiyaKARTALShelfRows74 -/
-/

-- [L474, next L475  section]
/-
/-! ## HalitZiyaKARTALShelfStreams74 -/
-/

-- [L533, next L534  section]
/-
/-! ## HalitZiyaKARTALAllWalks74 -/
-/

-- [L597, next L598  section]
/-
/-! ## HalitZiyaKARTALShelfFix74 -/
-/

-- [L644, next L645  section]
/-
/-! ## HalitZiyaKARTALAllCorrections74 -/
-/

-- [L705, next L706  section]
/-
/-! ## HalitZiyaKARTALAllLaunches74 -/
-/

-- ===== Submission/HalitZiyaKARTAL_36_MarkerControlsAndEventEndpoints.lean (32 comments) =====

-- [L6, next L9  section]
/-
/-! # 36 · Marker controls and event endpoints -/
-/

-- [L8, next L9  section]
/-
/-! ## HalitZiyaKARTALMarkAccess81 -/
-/

-- [L138, next L139  section]
/-
/-! ## HalitZiyaKARTALMarkControl81 -/
-/

-- [L207, next L208  section]
/-
/-! ## HalitZiyaKARTALGammaStep81 -/
-/

-- [L290, next L291  section]
/-
/-! ## HalitZiyaKARTALGammaRows81 -/
-/

-- [L355, next L356  section]
/-
/-! ## HalitZiyaKARTALFocus81 -/
-/

-- [L452, next L453  section]
/-
/-! ## HalitZiyaKARTALGateAt74 -/
-/

-- [L529, next L530  section]
/-
/-! ## HalitZiyaKARTALGuardTruth81 -/
-/

-- [L620, next L621  section]
/-
/-! ## HalitZiyaKARTALGuardSlot81 -/
-/

-- [L694, next L695  section]
/-
/-! ## HalitZiyaKARTALGuardGaps81 -/
-/

-- [L789, next L790  section]
/-
/-! ## HalitZiyaKARTALGuardDigit81 -/
-/

-- [L864, next L865  section]
/-
/-! ## HalitZiyaKARTALNibble81 -/
-/

-- [L882, next L883  section]
/-
/-! ## HalitZiyaKARTALTrailerData81 -/
-/

-- [L971, next L972  section]
/-
/-! ## HalitZiyaKARTALTrailerTests81 -/
-/

-- [L1063, next L1064  section]
/-
/-! ## HalitZiyaKARTALReadTick81 -/
-/

-- [L1100, next L1101  section]
/-
/-! ## HalitZiyaKARTALWeaveFree81 -/
-/

-- [L1169, next L1170  section]
/-
/-! ## HalitZiyaKARTALWeaveSecond81 -/
-/

-- [L1218, next L1219  section]
/-
/-! ## HalitZiyaKARTALReadSecond81 -/
-/

-- [L1294, next L1295  section]
/-
/-! ## HalitZiyaKARTALTrailerCode81 -/
-/

-- [L1318, next L1319  section]
/-
/-! ## HalitZiyaKARTALTileSteps81 -/
-/

-- [L1401, next L1402  section]
/-
/-! ## HalitZiyaKARTALEdgeAuthorize81 -/
-/

-- [L1481, next L1482  section]
/-
/-! ## HalitZiyaKARTALTrailer81 -/
-/

-- [L1576, next L1577  section]
/-
/-! ## HalitZiyaKARTALTagIndex81 -/
-/

-- [L1616, next L1617  section]
/-
/-! ## HalitZiyaKARTALEdgeTags81 -/
-/

-- [L1716, next L1717  section]
/-
/-! ## HalitZiyaKARTALEdgeControl81 -/
-/

-- [L1804, next L1805  section]
/-
/-! ## HalitZiyaKARTALWireCode81 -/
-/

-- [L1876, next L1877  section]
/-
/-! ## HalitZiyaKARTALPin81 -/
-/

-- [L1958, next L1959  section]
/-
/-! ## HalitZiyaKARTALEndLocal81 -/
-/

-- [L2049, next L2050  section]
/-
/-! ## HalitZiyaKARTALAxisSource74 -/
-/

-- [L2085, next L2086  section]
/-
/-! ## HalitZiyaKARTALEndpoint81 -/
-/

-- [L2153, next L2154  section]
/-
/-! ## HalitZiyaKARTALLinks81 -/
-/

-- [L2222, next L2223  section]
/-
/-! ## HalitZiyaKARTALLinkSelect81 -/
-/

-- ===== Submission/HalitZiyaKARTAL_37_StationaryAndMovingTicks.lean (28 comments) =====

-- [L4, next L7  section]
/-
/-! # 37 · Stationary and moving tick programs -/
-/

-- [L6, next L7  section]
/-
/-! ## HalitZiyaKARTALJobCode81 -/
-/

-- [L96, next L97  section]
/-
/-! ## HalitZiyaKARTALTickJobs81 -/
-/

-- [L157, next L158  section]
/-
/-! ## HalitZiyaKARTALStillField81 -/
-/

-- [L261, next L262  section]
/-
/-! ## HalitZiyaKARTALStillEdges81 -/
-/

-- [L336, next L337  section]
/-
/-! ## HalitZiyaKARTALSplitSelect81 -/
-/

-- [L390, next L391  section]
/-
/-! ## HalitZiyaKARTALStillSelect81 -/
-/

-- [L479, next L480  section]
/-
/-! ## HalitZiyaKARTALBoard81 -/
-/

-- [L543, next L544  section]
/-
/-! ## HalitZiyaKARTALActualBoard81 -/
-/

-- [L628, next L629  section]
/-
/-! ## HalitZiyaKARTALBackBoard81 -/
-/

-- [L700, next L701  section]
/-
/-! ## HalitZiyaKARTALStillFocus81 -/
-/

-- [L761, next L762  section]
/-
/-! ## HalitZiyaKARTALStillStep81 -/
-/

-- [L846, next L847  section]
/-
/-! ## HalitZiyaKARTALStillReady81 -/
-/

-- [L899, next L900  section]
/-
/-! ## HalitZiyaKARTALStillSlice81 -/
-/

-- [L966, next L967  section]
/-
/-! ## HalitZiyaKARTALListedAppend81 -/
-/

-- [L1053, next L1054  section]
/-
/-! ## HalitZiyaKARTALPacketCode81 -/
-/

-- [L1101, next L1102  section]
/-
/-! ## HalitZiyaKARTALPacketFamily81 -/
-/

-- [L1146, next L1147  section]
/-
/-! ## HalitZiyaKARTALPacketRaw81 -/
-/

-- [L1205, next L1206  section]
/-
/-! ## HalitZiyaKARTALStillProduce81 -/
-/

-- [L1270, next L1271  section]
/-
/-! ## HalitZiyaKARTALStill81 -/
-/

-- [L1320, next L1321  section]
/-
/-! ## HalitZiyaKARTALRegister81 -/
-/

-- [L1408, next L1409  section]
/-
/-! ## HalitZiyaKARTALStepWire81 -/
-/

-- [L1479, next L1480  section]
/-
/-! ## HalitZiyaKARTALPositions81 -/
-/

-- [L1532, next L1533  section]
/-
/-! ## HalitZiyaKARTALMoveWeight81 -/
-/

-- [L1622, next L1623  section]
/-
/-! ## HalitZiyaKARTALTickWeight81 -/
-/

-- [L1688, next L1689  section]
/-
/-! ## HalitZiyaKARTALMovingFacts81 -/
-/

-- [L1760, next L1761  section]
/-
/-! ## HalitZiyaKARTALMoveLocal81 -/
-/

-- [L1839, next L1840  section]
/-
/-! ## HalitZiyaKARTALMotion81 -/
-/

-- ===== Submission/HalitZiyaKARTAL_38_ClockDispatchAndReachability.lean (44 comments) =====

-- [L4, next L7  section]
/-
/-! # 38 · Clock dispatch, reachability and traces -/
-/

-- [L6, next L7  section]
/-
/-! ## HalitZiyaKARTALReachBook81 -/
-/

-- [L84, next L85  section]
/-
/-! ## HalitZiyaKARTALTreeFields81 -/
-/

-- [L152, next L153  section]
/-
/-! ## HalitZiyaKARTALClockBounds81 -/
-/

-- [L259, next L260  section]
/-
/-! ## HalitZiyaKARTALClockRoom81 -/
-/

-- [L345, next L346  section]
/-
/-! ## HalitZiyaKARTALClockFormat81 -/
-/

-- [L436, next L437  section]
/-
/-! ## HalitZiyaKARTALClockCells81 -/
-/

-- [L527, next L528  section]
/-
/-! ## HalitZiyaKARTALClockEvents81 -/
-/

-- [L581, next L582  section]
/-
/-! ## HalitZiyaKARTALReachList81 -/
-/

-- [L671, next L672  section]
/-
/-! ## HalitZiyaKARTALReachLoop81 -/
-/

-- [L755, next L756  section]
/-
/-! ## HalitZiyaKARTALClockBatch81 -/
-/

-- [L861, next L862  section]
/-
/-! ## HalitZiyaKARTALClockContext81 -/
-/

-- [L969, next L970  section]
/-
/-! ## HalitZiyaKARTALClockMenu81 -/
-/

-- [L1050, next L1051  section]
/-
/-! ## HalitZiyaKARTALClockBuy81 -/
-/

-- [L1137, next L1138  section]
/-
/-! ## HalitZiyaKARTALClockTrace81 -/
-/

-- [L1235, next L1236  section]
/-
/-! ## HalitZiyaKARTALClockPeek81 -/
-/

-- [L1312, next L1313  section]
/-
/-! ## HalitZiyaKARTALClockGuard81 -/
-/

-- [L1408, next L1409  section]
/-
/-! ## HalitZiyaKARTALClockDecide81 -/
-/

-- [L1507, next L1508  section]
/-
/-! ## HalitZiyaKARTALClockRead81 -/
-/

-- [L1587, next L1588  section]
/-
/-! ## HalitZiyaKARTALClockResponse81 -/
-/

-- [L1651, next L1652  section]
/-
/-! ## HalitZiyaKARTALClockAccount81 -/
-/

-- [L1759, next L1760  section]
/-
/-! ## HalitZiyaKARTALClockVotes81 -/
-/

-- [L1850, next L1851  section]
/-
/-! ## HalitZiyaKARTALClockPlayback81 -/
-/

-- [L1950, next L1951  section]
/-
/-! ## HalitZiyaKARTALAnswer81 -/
-/

-- [L1985, next L1986  section]
/-
/-! ## HalitZiyaKARTALReachSearch81 -/
-/

-- [L2088, next L2089  section]
/-
/-! ## HalitZiyaKARTALFrontier81 -/
-/

-- [L2177, next L2178  section]
/-
/-! ## HalitZiyaKARTALFire81 -/
-/

-- [L2256, next L2257  section]
/-
/-! ## HalitZiyaKARTALGatherRaw81 -/
-/

-- [L2332, next L2333  section]
/-
/-! ## HalitZiyaKARTALReachLedger81 -/
-/

-- [L2395, next L2396  section]
/-
/-! ## HalitZiyaKARTALReachRegister81 -/
-/

-- [L2459, next L2460  section]
/-
/-! ## HalitZiyaKARTALReachFilter81 -/
-/

-- [L2526, next L2527  section]
/-
/-! ## HalitZiyaKARTALClockLinks81 -/
-/

-- [L2577, next L2578  section]
/-
/-! ## HalitZiyaKARTALEventAddress81 -/
-/

-- [L2653, next L2654  section]
/-
/-! ## HalitZiyaKARTALEventMask81 -/
-/

-- [L2733, next L2734  section]
/-
/-! ## HalitZiyaKARTALEventCode81 -/
-/

-- [L2822, next L2823  section]
/-
/-! ## HalitZiyaKARTALEventPrice81 -/
-/

-- [L2887, next L2888  section]
/-
/-! ## HalitZiyaKARTALEventLaw81 -/
-/

-- [L2962, next L2963  section]
/-
/-! ## HalitZiyaKARTALTraceLaw81 -/
-/

-- [L3058, next L3059  section]
/-
/-! ## HalitZiyaKARTALTraceStep81 -/
-/

-- [L3120, next L3121  section]
/-
/-! ## HalitZiyaKARTALTraceRows81 -/
-/

-- [L3187, next L3188  section]
/-
/-! ## HalitZiyaKARTALTraceReady81 -/
-/

-- [L3277, next L3278  section]
/-
/-! ## HalitZiyaKARTALTraceTable81 -/
-/

-- [L3344, next L3345  section]
/-
/-! ## HalitZiyaKARTALTraceBuild81 -/
-/

-- [L3417, next L3418  section]
/-
/-! ## HalitZiyaKARTALTreeTrace81 -/
-/

-- ===== Submission/HalitZiyaKARTAL_39_LongWindowsAndPacketGeneration.lean (12 comments) =====

-- [L6, next L9  section]
/-
/-! # 39 · Long windows and packet generation -/
-/

-- [L8, next L9  section]
/-
/-! ## HalitZiyaKARTALLongFromBands74 -/
-/

-- [L86, next L87  section]
/-
/-! ## HalitZiyaKARTALFromShelf74 -/
-/

-- [L152, next L153  section]
/-
/-! ## HalitZiyaKARTALReached74 -/
-/

-- [L242, next L243  section]
/-
/-! ## HalitZiyaKARTALSources74 -/
-/

-- [L314, next L315  section]
/-
/-! ## HalitZiyaKARTALPackets74 -/
-/

-- [L375, next L376  section]
/-
/-! ## HalitZiyaKARTALReachedPrograms74 -/
-/

-- [L414, next L415  section]
/-
/-! ## HalitZiyaKARTALSourcePrograms74 -/
-/

-- [L454, next L455  section]
/-
/-! ## HalitZiyaKARTALPacketPrograms74 -/
-/

-- [L494, next L495  section]
/-
/-! ## HalitZiyaKARTALFromBands74 -/
-/

-- [L576, next L577  section]
/-
/-! ## HalitZiyaKARTALBandPrograms74 -/
-/

-- [L615, next L616  section]
/-
/-! ## HalitZiyaKARTALShelfPrograms74 -/
-/

-- ===== Submission/HalitZiyaKARTAL_40_DenseShellAndCoefficientLookup.lean (27 comments) =====

-- [L4, next L7  section]
/-
/-! # 40 · Dense shell and coefficient lookup -/
-/

-- [L6, next L7  section]
/-
/-! ## HalitZiyaKARTALShellPaid81 -/
-/

-- [L109, next L110  section]
/-
/-! ## HalitZiyaKARTALShellTri81 -/
-/

-- [L207, next L208  section]
/-
/-! ## HalitZiyaKARTALShellFlank81 -/
-/

-- [L272, next L273  section]
/-
/-! ## HalitZiyaKARTALShellSlots81 -/
-/

-- [L370, next L371  section]
/-
/-! ## HalitZiyaKARTALShellTools81 -/
-/

-- [L443, next L444  section]
/-
/-! ## HalitZiyaKARTALShellDigits81 -/
-/

-- [L521, next L522  section]
/-
/-! ## HalitZiyaKARTALShellCtrl81 -/
-/

-- [L597, next L598  section]
/-
/-! ## HalitZiyaKARTALShellTwist81 -/
-/

-- [L677, next L678  section]
/-
/-! ## HalitZiyaKARTALShellNames81 -/
-/

-- [L732, next L733  section]
/-
/-! ## HalitZiyaKARTALShellRowBits81 -/
-/

-- [L803, next L804  section]
/-
/-! ## HalitZiyaKARTALShellSetting81 -/
-/

-- [L886, next L887  section]
/-
/-! ## HalitZiyaKARTALShellRow81 -/
-/

-- [L944, next L945  section]
/-
/-! ## HalitZiyaKARTALShellSwap81 -/
-/

-- [L1007, next L1008  section]
/-
/-! ## HalitZiyaKARTALShellCoeff81 -/
-/

-- [L1080, next L1081  section]
/-
/-! ## HalitZiyaKARTALShellSign81 -/
-/

-- [L1147, next L1148  section]
/-
/-! ## HalitZiyaKARTALShellTerm81 -/
-/

-- [L1219, next L1220  section]
/-
/-! ## HalitZiyaKARTALShellValue81 -/
-/

-- [L1260, next L1261  section]
/-
/-! ## HalitZiyaKARTALShellAction81 -/
-/

-- [L1318, next L1319  section]
/-
/-! ## HalitZiyaKARTALShellPulse81 -/
-/

-- [L1376, next L1377  section]
/-
/-! ## HalitZiyaKARTALShellJBits81 -/
-/

-- [L1444, next L1445  section]
/-
/-! ## HalitZiyaKARTALShellSpread81 -/
-/

-- [L1526, next L1527  section]
/-
/-! ## HalitZiyaKARTALShellInsert81 -/
-/

-- [L1604, next L1605  section]
/-
/-! ## HalitZiyaKARTALShellJRank81 -/
-/

-- [L1653, next L1654  section]
/-
/-! ## HalitZiyaKARTALShellInverse81 -/
-/

-- [L1735, next L1736  section]
/-
/-! ## HalitZiyaKARTALShellEnter81 -/
-/

-- [L1788, next L1789  section]
/-
/-! ## HalitZiyaKARTALShellClose81 -/
-/

-- ===== Submission/HalitZiyaKARTAL_41_ForestTablesAndSharedPatches.lean (20 comments) =====

-- [L5, next L8  section]
/-
/-! # 41 · Forest tables and shared patches -/
-/

-- [L7, next L8  section]
/-
/-! ## HalitZiyaKARTALForestOp81 -/
-/

-- [L84, next L85  section]
/-
/-! ## HalitZiyaKARTALForestProduct81 -/
-/

-- [L156, next L157  section]
/-
/-! ## HalitZiyaKARTALForestSuite81 -/
-/

-- [L242, next L243  section]
/-
/-! ## HalitZiyaKARTALForestBranch81 -/
-/

-- [L301, next L302  section]
/-
/-! ## HalitZiyaKARTALForestTable81 -/
-/

-- [L357, next L358  section]
/-
/-! ## HalitZiyaKARTALForestLoad81 -/
-/

-- [L417, next L418  section]
/-
/-! ## HalitZiyaKARTALForestTower81 -/
-/

-- [L490, next L491  section]
/-
/-! ## HalitZiyaKARTALGuardPrefix81 -/
-/

-- [L553, next L554  section]
/-
/-! ## HalitZiyaKARTALGuardAll81 -/
-/

-- [L627, next L628  section]
/-
/-! ## HalitZiyaKARTALGuardApply81 -/
-/

-- [L657, next L658  section]
/-
/-! ## HalitZiyaKARTALPixelOrder81 -/
-/

-- [L725, next L726  section]
/-
/-! ## HalitZiyaKARTALPatchPin81 -/
-/

-- [L804, next L805  section]
/-
/-! ## HalitZiyaKARTALPatchDigit81 -/
-/

-- [L872, next L873  section]
/-
/-! ## HalitZiyaKARTALPatchReads81 -/
-/

-- [L941, next L942  section]
/-
/-! ## HalitZiyaKARTALPatchMixed81 -/
-/

-- [L989, next L990  section]
/-
/-! ## HalitZiyaKARTALLanes81 -/
-/

-- [L1072, next L1073  section]
/-
/-! ## HalitZiyaKARTALPatchPaint81 -/
-/

-- [L1144, next L1145  section]
/-
/-! ## HalitZiyaKARTALPatchOrder81 -/
-/

-- [L1206, next L1207  section]
/-
/-! ## HalitZiyaKARTALPatchSwift81 -/
-/

-- ===== Submission/HalitZiyaKARTAL_42_ProgramAssemblyAndDFTBound.lean (24 comments) =====

-- [L5, next L8  section]
/-
/-! # 42 · Program assembly and the DFT bound -/
-/

-- [L7, next L8  section]
/-
/-! ## HalitZiyaKARTALCoeffAt81 -/
-/

-- [L73, next L74  section]
/-
/-! ## HalitZiyaKARTALEventAt81 -/
-/

-- [L126, next L127  section]
/-
/-! ## HalitZiyaKARTALBookVoid81 -/
-/

-- [L183, next L184  section]
/-
/-! ## HalitZiyaKARTALBookSplit81 -/
-/

-- [L251, next L252  section]
/-
/-! ## HalitZiyaKARTALBook81 -/
-/

-- [L317, next L318  section]
/-
/-! ## HalitZiyaKARTALAnswers81 -/
-/

-- [L356, next L357  section]
/-
/-! ## HalitZiyaKARTALSetupBound81 -/
-/

-- [L368, next L369  theorem scriptRowsOfAnswers (ans : Edge.AnswerLaw (F:=F) mode) :]
/-
/-- Fully expanded chronological row code using the selected packet family. -/
-/

-- [L377, next L379  theorem setupBoundOfAnswers (ans : ∀mode,Edge.AnswerLaw (F:=F) mode) :]
/-
/-- The finite cutoff can be chosen after fixing the programs in both modes.
    This step needs no roots or dual operation in the scalar field. -/
-/

-- [L395, next L396  section]
/-
/-! ## HalitZiyaKARTALNativePaired81 -/
-/

-- [L411, next L413  theorem explicitGeneration :]
/-
/-- A common degree for the actual family. Both native modes work for
    every later finite threshold, with exactly the specified preparation. -/
-/

-- [L427, next L429  theorem explicitPaired :]
/-
/-- The native unmarked paired transform accepts its header and occupied input tape.
    The price here uses the actual width-dependent level before the outer lift. -/
-/

-- [L455, next L456  section]
/-
/-! ## HalitZiyaKARTALDownward74 -/
-/

-- [L526, next L527  section]
/-
/-! ## HalitZiyaKARTALDuetCharged74 -/
-/

-- [L570, next L571  section]
/-
/-! ## HalitZiyaKARTALDuetLeaves74 -/
-/

-- [L651, next L652  section]
/-
/-! ## HalitZiyaKARTALSetupCost81 -/
-/

-- [L664, next L665  theorem setupDegree (mode : Bool) :]
/-
/-- A bound for building the full script alone, independent of its scan bill. -/
-/

-- [L684, next L685  theorem explicitScriptCost :]
/-
/-- One common threshold suffices for the two implementations. -/
-/

-- [L702, next L703  section]
/-
/-! ## HalitZiyaKARTALUpward74 -/
-/

-- [L775, next L776  section]
/-
/-! ## HalitZiyaKARTALDFT81 -/
-/

-- [L805, next L806  section]
/-
/-! ## HalitZiyaKARTALDFT69Clean -/
-/

-- [L812, next L815  def SqrtLog69 (W : Nat → Nat) : Prop :=]
/-
/-- Exact natural-number expression for W(n) = O(n √(log₂ n) 2^(69 log* n)).
    For n ≥ 2, take log₂ on both sides and then take the nonnegative square root.
    The powers compare bounds in the proof. Neither program evaluates them. -/
-/

-- [L821, next L823  theorem coherentDFT69Clean :]
/-
/-- The same closed programs are correct at every positive length.
    Only the asymptotic estimate starts at n = 2. -/
-/

-- ===== Submission.lean (13 comments) =====

-- [L1, next L7  import Submission.HalitZiyaKARTAL_42_ProgramAssemblyAndDFTBound]
/- Logception4 · Exact discrete Fourier transform
   The same root-selection program and transform work at every positive size.
   Both costs are included in the bound.

   Race.logception4 gives the work bound with coefficient 69.
   Race.bound is the verifier's loglogpow:0+ corollary. -/

-- [L10, next L11  namespace NativeTarget]
/- Fix the pair of programs before choosing any exponent. -/

-- [L15, next L17  theorem logception4 [F : Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect] :]
/-
/-- The work function selected by the machine bridge is bounded by the
    same cost before adding the polynomial cap. -/
-/

-- [L31, next L33  def ZeroPlus (W : Nat → Nat) : Prop :=]
/-
/-- The same work bound works for every positive real exponent in the
    log-log factor. The integer comparison fixes W before q. -/
-/

-- [L71, next L72  namespace OAI.PowerSaving.RAM]
/- The complex machine and its transfer proof come from Logception3 (#450). -/

-- [L316, next L318  theorem toBoard {W : ℕ → ℕ} (hW : ZeroPlus W) :]
/-
/-- Choose q after fixing the program and its work function. Raising the
    target to 2q absorbs the fixed exponent 2 whenever q ε ≥ 1. -/
-/

-- [L378, next L381  theorem Race.logception4 :]
/-
/-- The total work includes root selection, the connecting step and the transform.
    Taking log₂ and a square root gives W(n) ≤ C n √(log₂ n) 2^(69 log* n)
    for n ≥ 2. The iterated logarithm counts ceiling-log₂ steps down to 1. -/
-/

-- [L388, next L389  theorem Race.bound :]
/-
/-- One pair of programs and one work function suffice for every ε > 0. -/
-/

-- [L403, next L407  theorem Race.loglogpow :]
/- The other DFT rate formats follow from the same endpoint. In each
   statement the programs and their work function are chosen first. -/

-- [L406, next L407  theorem Race.loglogpow :]
/-
/-- Every fixed positive power of log log n. -/
-/

-- [L415, next L416  theorem Race.loglogpowPlus :]
/-
/-- Every endpoint K+ with K ≥ 0, including the previous 1/2+ target. -/
-/

-- [L425, next L426  theorem Race.sqrtloglog :]
/-
/-- Every positive constant in the exponential square-root format. -/
-/

-- [L442, next L443  theorem Race.powerSaving :]
/-
/-- Every power saving d strictly below 1/2. -/
-/
