"""Maintainer-dispatched, non-importable smokes: the fixed historical DFT proof, the pinned average-sensitivity
proof that had to pass before that problem opened (submissions.CLOSED), the Catalan split-build smoke and the Snaky
statement-mismatch runs. These silent smokes run only on a maintainer test issue (label
'test') whose form is their fixture, and they post nothing."""
from fractions import Fraction
import json
import os
from pathlib import Path
import re
import submissions as s

PIN = '837dc3130adc79f7b7ab4ddd56c15576bbd766b0'
# Our unmodified public mirror of the same commit (task ee96ac98, Lead 2026-12-21): chafreaky/wht-power-saving-lean is gone
# (404 since 2026-12-20). The commit came from jacobalansussman/wht-power-saving-lean (PR #2 head), Apache-2.0 with its
# LICENSE and NOTICE, and all 396 files match source-sha256.json of run 38050668997.
REPO = 'https://github.com/bigospeedrun/verifier-smoke-dft'
BOUND = '47171/62500000'
TAG = 'dft-837dc31-v1'
# Anchen0823's public proof of BigOSpeedrun.AverageSensitivity.Bound (1881/500) (verifier PR #15), issue route only.
AS_FIXTURE = ('average-sensitivity', '1881/500', 'https://github.com/Anchen-AI4Math/average-sensitivity-lean',
              'cb8c10538e613329be16f9a949d0d75a4c7c67f0')
AS_TAG = 'avgsens-cb8c105-v1'
# Split-build smoke (docs/execution.md): Sean Litsey's Catalan proof in the Submission layout, bound 1091, issue
# route only. A test_only artifact excludes the claim of its issue on the site, so only a maintainer test issue may carry it.
CATALAN_FIXTURE = ('catalan', '1091', 'https://github.com/bigospeedrun/verifier-smoke-catalan',
                   'a3d48494df743e8dbf2dd5acb70dbe27759069e0')
CATALAN_TAG = 'catalan-a3d4849-split-v1'
# Snaky runs that must FAIL before that problem opens (Lead, 2026-11-02, verifier #106): our own repository, proofs
# by sorry. Comparator compares the statement before it checks axioms, so the control (an exact statement copy) must
# fail on sorryAx, and each mutation of the copy, or the bound 19 for the theorem about 20, must fail as
# statement_mismatch.
SNAKY_REPO = 'https://github.com/bigospeedrun/verifier-smoke-snaky'
SNAKY_CONTROL = 'c89f80904e29433fa97449849e6df017b790a2fd'
SNAKY_MUTATIONS = {
    'snaky-control-c89f809-v1': ('snaky', '20', SNAKY_REPO, SNAKY_CONTROL),
    'snaky-m1-bound19-c89f809-v1': ('snaky', '19', SNAKY_REPO, SNAKY_CONTROL),
    'snaky-m2-cell-eca2430-v1': ('snaky', '20', SNAKY_REPO, 'eca2430c189ae50eb0eaf514d8cd43dee33fbd50'),
    'snaky-m3-symmetry-73041ba-v1': ('snaky', '20', SNAKY_REPO, '73041babbfd876eda749055ce15e31f75cb97dbe'),
    'snaky-m4-freshness-299e232-v1': ('snaky', '20', SNAKY_REPO, '299e232db1c9d5b5766df87b6d581003224540e9'),
    'snaky-m5-legality-9ddfaee-v1': ('snaky', '20', SNAKY_REPO, '9ddfaeef790579437b716529586eec3fcfdefaee'),
}
# The Snaky smoke that must PASS before that problem opens (Lead, 2026-11-02): darkhipo's public proof of the bound 20
# (verifier issue #106, posted 2026-11-02), cloned from its own repository (Apache-2.0) as the issue source. Issue route
# only. Its Submission/SnakyStatement.lean is a byte copy of the challenge (sha256 49e630b3).
SNAKY_FIXTURE = ('snaky', '20', 'https://github.com/darkhipo/snaky-twenty', 'f6248dc39a05a6c5665240d860d2dbb95db707d9')
SNAKY_TAG = 'snaky-f6248dc-v1'
# The Heilbronn runs before that problem opens (Lead, 2026-11-03, verifier #105), all on our own repository. The smoke
# must PASS: the classical saving 0 from bound_zero of challenges/heilbronn-triangle/Validation.lean. The public form
# refuses 0 (submissions.ZERO_REFUSED); only this pinned smoke reads it. The control (an exact statement copy, the
# saving 1/50893237 by sorry) must fail on sorryAx; each mutation must fail at Comparator's compare step
# (statement_mismatch): the bound 1/50893238 for the theorem about 1/50893237, the area divided by 3, the square
# [0,1] x [0,2], the condition 0 < c removed, the distinctness q != r removed.
HB_REPO = 'https://github.com/bigospeedrun/verifier-smoke-heilbronn'
HB_CONTROL = 'c471bc6115390c4513a6e8e74379d5aedc08bb88'
HB_FIXTURE = ('heilbronn-triangle', '0', HB_REPO, '42a4e7a05939129ed8802f1d2030ca110ca2ffb5')
HB_TAG = 'heilbronn-42a4e7a-v1'
HB_MUTATIONS = {
    'heilbronn-control-c471bc6-v1': ('heilbronn-triangle', '1/50893237', HB_REPO, HB_CONTROL),
    'heilbronn-m1-bound-c471bc6-v1': ('heilbronn-triangle', '1/50893238', HB_REPO, HB_CONTROL),
    'heilbronn-m2-area-c869f25-v1': ('heilbronn-triangle', '1/50893237', HB_REPO, 'c869f250b78b0460cee8e3744115ba053f052aac'),
    'heilbronn-m3-square-27734ae-v1': ('heilbronn-triangle', '1/50893237', HB_REPO, '27734ae9bad1351ca0acbfa81c2d0906815c94f0'),
    'heilbronn-m4-constant-6c77d88-v1': ('heilbronn-triangle', '1/50893237', HB_REPO, '6c77d88ec092c7e4d8e4e3d1c31ac67758da341f'),
    'heilbronn-m5-distinct-9a86923-v1': ('heilbronn-triangle', '1/50893237', HB_REPO, '9a8692368d3de6ec205c0eac37192a51b253a7d0'),
}
# The directed SSSP runs before that problem opens (Nil's GO, 2026-11-03), all on our own repository
# bigospeedrun/sssp-lean-scratch, one branch per case (Lead, 2026-11-03). The smoke must PASS: Race.bound for the C-HD
# row from the fork's chd_exact_within (staged as the pinned solution dependency) and our bridge. The control (an exact
# statement copy, Race.bound by sorry) must fail on sorryAx. Each mutation must fail at Comparator's compare step
# (statement_mismatch): the edge exponent b = 4/5 or the time exponent 5/6 for the theorem about 3/4 and 11/12, the cap
# without its outer floor, the fallback only above the cap, P.Exact removed.
SSSP_REPO = 'https://github.com/bigospeedrun/sssp-lean-scratch'
SSSP_BOUND = 'n log^3/4 ; n log^11/12'
SSSP_CONTROL = '5238e61d93dc750d8407a24264840fdad387f78c'
SSSP_FIXTURE = ('directed-sssp', SSSP_BOUND, SSSP_REPO, '98919233966fa6196cf67639c1eee2b2496d26b6')
SSSP_TAG = 'sssp-9891923-v1'
SSSP_MUTATIONS = {
    'sssp-control-5238e61-v1': ('directed-sssp', SSSP_BOUND, SSSP_REPO, SSSP_CONTROL),
    'sssp-m1-cap-floor-9be59eb-v1': ('directed-sssp', SSSP_BOUND, SSSP_REPO, '9be59eb30eb3751de724b85f9da985d4bcf841f2'),
    'sssp-m2-b-5238e61-v1': ('directed-sssp', 'n log^4/5 ; n log^11/12', SSSP_REPO, SSSP_CONTROL),
    'sssp-m3-time-5238e61-v1': ('directed-sssp', 'n log^3/4 ; n log^5/6', SSSP_REPO, SSSP_CONTROL),
    'sssp-m4-fallback-f06285b-v1': ('directed-sssp', SSSP_BOUND, SSSP_REPO, 'f06285b90fc64b33cf0cc9541cc7d066c9cf5e62'),
    'sssp-m5-exact-a922982-v1': ('directed-sssp', SSSP_BOUND, SSSP_REPO, 'a9229827f0a9327e8aec8bf61e3dc343481818e4'),
}
# The prime gaps runs before that problem opens (Lead GO 2026-11-06, task cbea6e9e, verifier #148), all on our own
# repository bigospeedrun/verifier-smoke-prime-gaps, one branch per case. The smoke must PASS: Race.bound for 246 from
# darkhipo's composition (darkhipo/prime-gaps-246-lean@ac0eb01b: Axiom Math's PrimeGapsLib and Jonas Whidden's
# bombieri-vinogradov) moved into the Submission layout (branch main), with the pinned PNT+ fork and LeanArchitect as
# solution dependencies. The control (an exact statement copy, Race.bound by sorry) must fail on sorryAx. Each
# mutation must fail at Comparator's compare step (statement_mismatch): the bound 245 for the theorem about 246, < for
# ≤, ∀ᶠ for ∃ᶠ, the gap over two steps (m + 2), the general Prime for Nat.Prime.
PG_REPO = 'https://github.com/bigospeedrun/verifier-smoke-prime-gaps'
PG_CONTROL = '1b31b82d168a32b9484ad947d2d2aa5eb52efce8'
PG_FIXTURE = ('prime-gaps', '246', PG_REPO, 'abc6a6eb2d4fa59a3e113631c0cad28ef4c5d9cd')
PG_TAG = 'prime-gaps-abc6a6e-v1'
PG_MUTATIONS = {
    'prime-gaps-control-1b31b82-v1': ('prime-gaps', '246', PG_REPO, PG_CONTROL),
    'prime-gaps-m1-bound245-1b31b82-v1': ('prime-gaps', '245', PG_REPO, PG_CONTROL),
    'prime-gaps-m2-strict-ff005c1-v1': ('prime-gaps', '246', PG_REPO, 'ff005c1eb5f6b88434e72a51941c61306415cb79'),
    'prime-gaps-m3-eventually-f707281-v1': ('prime-gaps', '246', PG_REPO, 'f70728128e83ad30ef0002ead8f51f3c511eb61c'),
    'prime-gaps-m4-two-steps-ce76e48-v1': ('prime-gaps', '246', PG_REPO, 'ce76e481a3b5aabea3773d93f4f62898bb44f835'),
    'prime-gaps-m5-prime-de38d4d-v1': ('prime-gaps', '246', PG_REPO, 'de38d4d0d862485d33fdb01f93cb8cef1639f45c'),
}
# The 3-SAT runs before that problem opens (Lead GO 2026-11-14, task 07840cc3, verifier #192), all on our own repository
# bigospeedrun/verifier-smoke-3sat, one branch per case. The smoke must PASS on the check chain, and its run is the
# memory measurement of the chain on free runners: Race.bound for 1/2 from OpenAI's exact_count_and_sat (openai/math
# 7ef5c0cc, the 3091 files of the import closure of OAI.Algorithms.SubexponentialSAT.Main, byte copies under OAI/) and
# our bridge under Submission/ (branch main). The control (the statement over a copy of OpenAI's definitions,
# Race.bound by sorry) must fail on sorryAx. Mutations m1-m5 (Race.bound by sorry) must be refused: the bound 3/5 for
# the theorem about 1/2, width 2 for 3, a one-sided verdict (→ for ↔), one machine per ε, and Clause.eval with ∀ for ∃
# (a changed OpenAI definition).
# On the chain the axiom audit runs before the compare (chain.export: no segment 0 without a passed audit), so m1-m5,
# which prove Race.bound by sorry, stop at the audit on sorryAx (runs 43648774339 and after, 2026-11-14). m6 and m7 have
# no sorry and must fail at the compare: m6 redefines SolvedInTime as True (Race.bound by trivial), m7 states
# Race.bound : True (by Classical.em, so that the audit reports the standard axioms).
SAT_REPO = 'https://github.com/bigospeedrun/verifier-smoke-3sat'
SAT_CONTROL = 'a11e20677fe5c49d4d41ff5498c813c45fd80b96'
SAT_FIXTURE = ('3sat', '1/2', SAT_REPO, 'f76c9973f68108afbd0a24e50512d0cb0370fe77')
SAT_TAG = '3sat-f76c997-v1'
SAT_MUTATIONS = {
    '3sat-control-a11e206-v1': ('3sat', '1/2', SAT_REPO, SAT_CONTROL),
    '3sat-m1-bound3-5-a11e206-v1': ('3sat', '3/5', SAT_REPO, SAT_CONTROL),
    '3sat-m2-width-e92f108-v1': ('3sat', '1/2', SAT_REPO, 'e92f108c4761355e401a4be4c9db8bb4244cdea9'),
    '3sat-m3-verdict-2639f4c-v1': ('3sat', '1/2', SAT_REPO, '2639f4c80640d30fd13510b46628fd6042230304'),
    '3sat-m4-uniform-1872c8e-v1': ('3sat', '1/2', SAT_REPO, '1872c8e1845e54d2f0c8f3a1a617b3bf7b7f26b3'),
    '3sat-m5-clause-667994f-v1': ('3sat', '1/2', SAT_REPO, '667994fa617c12dd3a1807d2b00b44cce3157c9d'),
    # Without sorry, so the axiom audit passes and the chain reaches the compare in segment 0 (see above).
    '3sat-m6-def-523fb6e-v1': ('3sat', '1/2', SAT_REPO, '523fb6e3883fa854567493046c86d64e8566780d'),
    '3sat-m7-type-22c4657-v1': ('3sat', '1/2', SAT_REPO, '22c4657978982c69cf13a39b14ee942e4a584065'),
}
# The unit-distance final grid run before that problem opens (Lead GO 2026-12-03, verifier #244), on our own repository
# bigospeedrun/verifier-smoke-unit-distance-grid (branch main). The smoke must PASS: Race.bound : GridRefinement.Bound.{0}
# 32, Max Petersen's package (mvp593/math@084b2f3d, Apache-2.0 since b5e7f576 with his copy permission in #244, 28 own modules and OpenAI's 39 byte-identical OAI modules) converted to
# the Submission layout by a script (NOTICE.md of the fixture lists every change: imports only, the universe-polymorphic
# Race.bound of GridObstruction.lean replaced by the bridge at universe 0 in Submission.lean, PartialAudit.lean
# imported, and `private` removed at line 28 of the statement copy, as in challenges/other-unit-distance-grid/Statement.lean:
# a private name carries its module name, so the first fixture 01f0b76 ended with a constructor mismatch, run 47434873112). The build log must show the PartialAudit type equation with OpenAI's no_rectangles elaborating, and only
# propext, Classical.choice and Quot.sound for Race.bound, the bridge and the controls. M1 (bound 31 against the proof of
# 32) must be refused at Comparator's compare step (statement_mismatch).
UDG_REPO = 'https://github.com/bigospeedrun/verifier-smoke-unit-distance-grid'
UDG_COMMIT = '1c08d4afbc699e8e3df048a511160d41f040748f'
UDG_FIXTURE = ('unit-distance-grid', '32', UDG_REPO, UDG_COMMIT)
UDG_TAG = 'unit-distance-grid-1c08d4a-v2'
UDG_MUTATIONS = {
    'unit-distance-grid-m1-bound31-1c08d4a-v2': ('unit-distance-grid', '31', UDG_REPO, UDG_COMMIT),
}
# The matroid prophet run before that problem opens (Lead, 2026-12-04, verifier #249), on our own repository
# bigospeedrun/verifier-smoke-matroid-prophet (branch main). The smoke must PASS: Race.bound : OAI.MatroidProphet.Bound
# (N / D) at the exact improved fraction of Max Petersen's package (mvp593/math@01e3b98c, Apache-2.0; 200 modules of the
# import closure of Submission.lean, converted to the Submission layout by a script: NOTICE.md of the fixture lists every
# change). The build log must show only propext, Classical.choice and Quot.sound for Race.bound (and for
# not_bound_of_one_lt of Controls.lean). M1 (N+1 over D, reduced) must be refused at Comparator's compare step
# (statement_mismatch on Race.bound).
MP_REPO = 'https://github.com/bigospeedrun/verifier-smoke-matroid-prophet'
MP_COMMIT = 'c1e3afa52808f85381d75b19d3ef57db5923ae2e'
MP_NUMERATOR = 5356212519872800779666478444503826681827475585366684179883603072222018147943200726017469537775368141095306546406736877581516800903278731323679922214446123243926107056374826119253672787126199349573403081432320083737621482932868526593050882105943588045821240229786825875501702849842945748403027217929518720770511140624653015698151250800058501885573089495011256658095493577540107959506660454681863537961738632566131015609907945525867245860455819590944945802330423307258736424238990574379357784109430464761277457812575949232927511852426040171346735017087291900177507238412601425983101708157275487194664458212005593172113676003392130528118799021883685525615968679179959550265866531725482497595396616750355448964549792731574383215114251932505503433076232856074705766127469802442301650145107716937846403499196072713187983764094856698452628343925505781638480083102799992340877999395867781992282415190441143220091173756275975744201499302267399158946122689049920000209279327449531525878828525314891546844062125183435509343900148909534817634234777891555202880072924032174117743729411942391846319133467010099738518621080900052597525420487696648298639027480548830657058445712475633324281103563374957829880265702196992406770090877467541475796594681800052371454815673158512491047
MP_DENOMINATOR = 10470871509523479669605017438748866736451385162007908958101266201366869661517637411332604093159280205245404355065378078901344412328831996995264180384754293068567152779858556052405461473853238602082604319386291475787006212076037618400174574450874022457904249090072665709385867258660321640482535061946547218348981910077489586538186569737305749373638845214220062460203212529186754682719711397404164412302466159496279957904230071811186989537778577672075597708850919707575890976090687523677921631685007158092005425860960628213225089045899182948591045337111987773781116623985481815044348102992698980424685053288227905168860671581408470126420177766905593796340776573224729654938384472555558667087075997641933600971686662085207958013760149787376866686107378369865903830699463233111685362936692933561209841206334242523770804429549871496372902132088876247077310198063815203042196411646158132485143145521914203513729451041200740428183717906526070081710186458935198889682795467221000287685192299196097114298565239715153090688569672664072903116355664625430192326448830947561638401670578319740826554940695557963388984662727685828908469112453463288384759281759797213656270381268280917111691214036506305069066970177812737639019331399620483250669915622349939488718145845478362545244948398080
MP_BOUND = f'{MP_NUMERATOR}/{MP_DENOMINATOR}'
_MP_PLUS = Fraction(MP_NUMERATOR + 1, MP_DENOMINATOR)
MP_BOUND_PLUS = f'{_MP_PLUS.numerator}/{_MP_PLUS.denominator}'
MP_FIXTURE = ('matroid-prophet', MP_BOUND, MP_REPO, MP_COMMIT)
MP_TAG = 'matroid-prophet-c1e3afa-v1'
MP_MUTATIONS = {
    'matroid-prophet-m1-plus-c1e3afa-v1': ('matroid-prophet', MP_BOUND_PLUS, MP_REPO, MP_COMMIT),
}
# The van der Waerden run before that problem opens (Lead, 2026-12-08, verifier #259), on our own repository
# bigospeedrun/verifier-smoke-van-der-waerden (branch main, e3ee6d1: Max Petersen's mvp593/math@3ae1e6e1 unchanged,
# Apache-2.0, plus FIXTURE.md). The smoke must PASS: Race.bound : BigOSpeedrun.VanDerWaerden.Bound (47 / 400), with
# only propext, Classical.choice and Quot.sound on Race.bound. M1 (3/25, the next coefficient up, against the proof of
# 47/400) and M2 (branch m2-statement, 27fec59: the Bound definition of the author's statement copy ends in `+ 0`, so
# the proof still builds on a changed statement) must be refused at Comparator's compare step (statement_mismatch on
# Race.bound). A coefficient of 0 is refused by the form before any run (submissions.ZERO_REFUSED).
VDW_REPO = 'https://github.com/bigospeedrun/verifier-smoke-van-der-waerden'
VDW_COMMIT = 'e3ee6d160b4bd5ba01799c38ba144aef123ce27d'
VDW_M2_COMMIT = '27fec591cacb717535b258e61c75d0243fc879d5'
VDW_BOUND = '47/400'
VDW_BOUND_UP = '3/25'
VDW_FIXTURE = ('van-der-waerden', VDW_BOUND, VDW_REPO, VDW_COMMIT)
VDW_TAG = 'van-der-waerden-e3ee6d1-v1'
VDW_MUTATIONS = {
    'van-der-waerden-m1-bound3-25-e3ee6d1-v1': ('van-der-waerden', VDW_BOUND_UP, VDW_REPO, VDW_COMMIT),
    'van-der-waerden-m2-statement-27fec59-v1': ('van-der-waerden', VDW_BOUND, VDW_REPO, VDW_M2_COMMIT),
}
# The critical-line zeros run before that problem opens (Lead, 2026-12-09, verifier #264), on our own repository
# bigospeedrun/verifier-smoke-critical-line-zeros (branch main, 99c7ec6: Max Petersen's mvp593/math@4983217 unchanged,
# Apache-2.0, plus FIXTURE.md). The smoke must PASS: Race.bound : BigOSpeedrun.CriticalLineZeros.Bound (19 / 27), with
# only propext, Classical.choice and Quot.sound on Race.bound. M1 (20/27, a larger coefficient, against the proof of
# 19/27) must be refused at Comparator's compare step with statement_mismatch on Race.bound. M2 (branch m2-statement,
# e7f6e80: the Bound definition of the author's statement copy ends in `+ 0`, so the proof still builds on a changed
# statement) must end with statement_mismatch on the changed constant BigOSpeedrun.CriticalLineZeros.Bound (Comparator
# compares the definitions the trusted statement depends on, as for the vdW M2, #268). The profile carries no --tstack (Lead, 2026-12-09): a stack overflow in the smoke is reported, not worked
# around.
CLZ_REPO = 'https://github.com/bigospeedrun/verifier-smoke-critical-line-zeros'
CLZ_COMMIT = '99c7ec695a2d1d86e931f8bba8a2b15b2a5c23a8'
CLZ_M2_COMMIT = 'e7f6e80edc2094f20c5ae44090c4ad0d9e1420cc'
CLZ_BOUND = '19/27'
CLZ_BOUND_UP = '20/27'
CLZ_FIXTURE = ('critical-line-zeros', CLZ_BOUND, CLZ_REPO, CLZ_COMMIT)
CLZ_TAG = 'critical-line-zeros-99c7ec6-v1'
CLZ_MUTATIONS = {
    'critical-line-zeros-m1-bound20-27-99c7ec6-v1': ('critical-line-zeros', CLZ_BOUND_UP, CLZ_REPO, CLZ_COMMIT),
    'critical-line-zeros-m2-statement-e7f6e80-v1': ('critical-line-zeros', CLZ_BOUND, CLZ_REPO, CLZ_M2_COMMIT),
}
# The contingency-tables run before that problem opens (Lead, 2026-12-13, verifier #321), on our own repository
# bigospeedrun/verifier-smoke-contingency-tables (branch main, 5aa1727: Max Petersen's mvp593/math@6f0043b6 repacked in
# the Submission layout, Apache-2.0, his LICENSE, NOTICE and README, plus FIXTURE.md; each changed Lean file says so in
# its first line; Submission/ContingencyTablesStatement.lean is our Statement.lean byte for byte). The smoke must PASS:
# Race.bound : BigOSpeedrun.ContingencyTables.Bound (20400 / 1), with only propext, Classical.choice and Quot.sound on
# Race.bound. The control (branch control-sorry, 44a0949: Race.bound by sorry on an exact statement copy) must fail on
# sorryAx. M1 (branch m1-bound18, 20629e6: Bound of the statement copy says d ^ 18, a weaker claim that the proof still
# builds) must end with statement_mismatch on BigOSpeedrun.ContingencyTables.Bound; M2 (branch m2-idealU, 86b014d: the
# copy says idealU d := 5 * d ^ 3 + 0, and the proof still builds) must end with statement_mismatch on
# Math115.IdealOracleScales.idealU. A constant of 0 is refused by the form before any run (submissions.ZERO_REFUSED).
# Since verifier #371 (2026-12-14) the statement is Bound p A, and the bare form bound 20400 means p = 17. Each branch has
# one more commit with the new statement copy and Race.bound : Bound 17 ((20400 : ℚ) / 1): main 068d620, control-sorry
# 5256dca, m2-idealU 5c204a7 (the copy's idealU ends in + 0). On m1-bound18 (f5b3c37) the copy's Bound says d ^ (p + 1),
# so Bound 17 means d ^ 18 there; it must still end with statement_mismatch on BigOSpeedrun.ContingencyTables.Bound.
CT_REPO = 'https://github.com/bigospeedrun/verifier-smoke-contingency-tables'
CT_COMMIT = '068d620209112f0e3410e185293aa2c25cc7267f'
CT_CONTROL = '5256dcaa327fb4ca56205868b971816a6499a258'
CT_M1_COMMIT = 'f5b3c3703cd99388ff4021afc5aeac73333206c4'
CT_M2_COMMIT = '5c204a7c6cd221044b7d847490410403bbe563e6'
CT_BOUND = '20400'
CT_FIXTURE = ('contingency-tables', CT_BOUND, CT_REPO, CT_COMMIT)
CT_TAG = 'contingency-tables-068d620-v1'
CT_MUTATIONS = {
    'contingency-tables-control-5256dca-v1': ('contingency-tables', CT_BOUND, CT_REPO, CT_CONTROL),
    'contingency-tables-m1-bound18-f5b3c37-v1': ('contingency-tables', CT_BOUND, CT_REPO, CT_M1_COMMIT),
    'contingency-tables-m2-idealu-5c204a7-v1': ('contingency-tables', CT_BOUND, CT_REPO, CT_M2_COMMIT),
}
# The union-closed runs before that problem opens (task 66e56b49, Lead GO 2026-12-19), on our own repository
# bigospeedrun/verifier-smoke-union-closed (branch main, 821cf05: hhmm-umr's union-closed-lean@14fbe629 proof files that
# BeyondLiu.lean needs, Apache-2.0, under Submission/UnionClosed/ with imports renamed and one comment line added; their
# LICENSE, and a README that credits hhmm-umr; Submission/UnionClosedStatement.lean is our Statement.lean byte for byte;
# Submission.lean bridges their union_closed_038272_formal to Race.bound at 1196/3125 = 38272/100000). Lean v4.36.0, the
# first run on tools-v4.36.0.json. The smoke must PASS with only propext, Classical.choice and Quot.sound on Race.bound.
# M1 (bound 1197/3125 on main, above the proof) must end with statement_mismatch on Race.bound. The control (branch
# control-sorry, 7287a5c: Race.bound by sorry on an exact statement copy) must fail on sorryAx. M2 (branch
# m2-isunionclosed, 5c02846: the copy's IsUnionClosed asks X ∪ Y ∈ A ∧ X ∪ Y ∈ A, and the bridge still builds) must end
# with statement_mismatch on BigOSpeedrun.UnionClosed.IsUnionClosed. M3 (branch m3-hypothesis, 00abe89: Race.bound has one
# more hypothesis, 2 ≤ #A) must end with statement_mismatch on Race.bound. A constant of 0 or above 1/2 is refused by the
# form before any run (submissions.ZERO_REFUSED and the profile maximum).
UC_REPO = 'https://github.com/bigospeedrun/verifier-smoke-union-closed'
UC_COMMIT = '821cf051f711674cdaeaf936c87ad03e4ceceeda'
UC_CONTROL = '7287a5c9fb4d8a56e06a3c5b23384218c3341ae5'
UC_M2_COMMIT = '5c0284680762825041ad8cef78702f3186dd465f'
UC_M3_COMMIT = '00abe893b836078dc68fa1e676e85957965661ed'
UC_BOUND = '1196/3125'
UC_FIXTURE = ('union-closed', UC_BOUND, UC_REPO, UC_COMMIT)
UC_TAG = 'union-closed-821cf05-v1'
UC_MUTATIONS = {
    'union-closed-m1-bound1197-821cf05-v1': ('union-closed', '1197/3125', UC_REPO, UC_COMMIT),
    'union-closed-control-7287a5c-v1': ('union-closed', UC_BOUND, UC_REPO, UC_CONTROL),
    'union-closed-m2-isunionclosed-5c02846-v1': ('union-closed', UC_BOUND, UC_REPO, UC_M2_COMMIT),
    'union-closed-m3-hypothesis-00abe89-v1': ('union-closed', UC_BOUND, UC_REPO, UC_M3_COMMIT),
}
# The GRH measuring run (Lead, 2026-12-14, verifier #327): leanprover-community/riemann-hypothesis at 2d39be8e
# (Apache-2.0, Lean v4.35.0, 803 files, about 477k lines; the proof is Levent Alpoge's, with Claude), checked as its own
# submission against challenges/grh-measure/Statement.lean. It opens no route and gives no row: the key
# 'grh-measure' is in submissions.CLOSED and the run is test_only. Its purpose is a cost measurement, because a
# deterministic-factoring submission (verifier #327) imports this proof: build time, export time, replay time, peak
# memory and swap decide whether that route can run at all. Its lake-manifest.json is equal, package for package, to
# profiles/factoring-lake-manifest.json (Mathlib 56a00585), so it needs no new pin and no patch. nanoda is off in the
# profile (Lead: Lean alone decides the question at this size), and our rules carry no --tstack, so a stack overflow is
# reported as "no measurement", not as "does not fit".
GRH_REPO = 'https://github.com/leanprover-community/riemann-hypothesis'
GRH_COMMIT = '2d39be8e0f21c2e58b067f6e70e6d21dc63a4c99'
GRH_FIXTURE = ('grh-measure', '1', GRH_REPO, GRH_COMMIT)
GRH_TAG = 'grh-measure-2d39be8-v1'
# The 3SUM nanoda smoke (task bf4c5245, Lead GO B+ 2026-12-20): LSpinoti's 3SUM proof of verifier #393 (run 50029619219:
# Lean 151 min, then nanoda cut at the deadline after 178 min), rerun test_only on the patched anthropic-tools Comparator
# (nanoda at 2 threads, no second Lean replay). It measures nanoda's time and peak; the row of #393 does not change.
TS_REPO = 'https://github.com/LSpinoti/3sum-bound'
TS_COMMIT = 'ed5aa45c3e3636a1e04d7ddba72863fae1351e86'
TS_BOUND = '986309958007636821540212360570578176215/542229570997246866534720640876570865493'
TS_FIXTURE = ('3sum', TS_BOUND, TS_REPO, TS_COMMIT)
TS_TAG = '3sum-393-ed5aa45-v1'
# The smokes of the check chain on Lean v4.33.1 (task 752c443d, Lead GO 2026-12-27, verifier #444): 3SUM and APSP share the
# statement file, the toolchain and the tools, so 3SUM sources test it. profiles/pinned.json puts these two sources on the
# chain. TS_FIXTURE must PASS, in at least two linked segments (segment_parts 3). M1 (the bound 9/5, below the proved
# 1.81899, against the same proof) must be refused at the compare in segment 0 with statement_mismatch on Race.bound. The
# control (our own repository, in a folder that its pin names: the generated challenge itself, Race.bound by sorry) must be
# refused at the axiom audit on sorryAx.
TS_CONTROL_REPO = 'https://github.com/bigospeedrun/verifier-smoke-3sum'
TS_CONTROL = 'd393aa77828dfebf459fd11d1f835cbf3fe71e10'
TS_MUTATIONS = {
    '3sum-chain-m1-bound9-5-ed5aa45-v1': ('3sum', '9/5', TS_REPO, TS_COMMIT),
    '3sum-chain-control-d393aa7-v1': ('3sum', TS_BOUND, TS_CONTROL_REPO, TS_CONTROL),
}
# Smokes that post nothing and run only on a maintainer test issue.
SILENT = {CATALAN_TAG: CATALAN_FIXTURE, SNAKY_TAG: SNAKY_FIXTURE, **SNAKY_MUTATIONS,
          HB_TAG: HB_FIXTURE, **HB_MUTATIONS, SSSP_TAG: SSSP_FIXTURE, **SSSP_MUTATIONS, PG_TAG: PG_FIXTURE, **PG_MUTATIONS,
          SAT_TAG: SAT_FIXTURE, **SAT_MUTATIONS, UDG_TAG: UDG_FIXTURE, **UDG_MUTATIONS,
          MP_TAG: MP_FIXTURE, **MP_MUTATIONS, VDW_TAG: VDW_FIXTURE, **VDW_MUTATIONS,
          CLZ_TAG: CLZ_FIXTURE, **CLZ_MUTATIONS, CT_TAG: CT_FIXTURE, **CT_MUTATIONS,
          GRH_TAG: GRH_FIXTURE, UC_TAG: UC_FIXTURE, **UC_MUTATIONS, TS_TAG: TS_FIXTURE, **TS_MUTATIONS}


def fixture(sub):
    return (sub.get('problem'), sub.get('bound'), sub.get('repo_url'), sub.get('commit'))


def active(selected):
    sub = selected.get('submission', {})
    for tag, pinned in [(AS_TAG, AS_FIXTURE), *SILENT.items()]:
        if selected.get('test_only') is True and selected.get('live_smoke') == tag:
            return (selected.get('route') != 'pull_request' and fixture(sub) == pinned
                    and 'entrypoint' not in sub and 'source_subdir' not in sub)
    if selected.get('test_only') is not True or selected.get('live_smoke') != TAG:
        return False
    if sub.get('problem') != 'dft' or sub.get('bound') != BOUND:
        return False
    if selected.get('route') == 'pull_request':
        return bool(re.fullmatch(r'submissions/dft/[a-z0-9-]+-smoke-dft-837dc31', selected.get('source_subdir', '')))
    return sub.get('repo_url') == REPO and sub.get('commit') == PIN and sub.get('entrypoint') == 'dft233'


def issue_submission(sub):
    if fixture(sub) in [AS_FIXTURE, *SILENT.values()]:
        return s.validate_submission(sub)
    if (sub['problem'], sub['bound'], sub['repo_url'], sub['commit']) != ('dft', BOUND, REPO, PIN):
        raise ValueError('Smoke issue must pin the fixed historical DFT fixture')
    return s.validate_submission(dict(sub, entrypoint='dft233'))


def silent(selected):
    """The silent smokes (SILENT): no result comment, no Lean checkpoint comment, no label."""
    return active(selected) and selected.get('live_smoke') in SILENT


def requested():
    if os.environ.get('BOS_SMOKE_DISPATCH') != '1' or os.environ.get('GITHUB_EVENT_NAME') != 'workflow_dispatch':
        return None
    event = json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_text())
    inputs = event.get('inputs', {})
    return inputs if inputs.get('smoke_route', 'none') != 'none' else None


def dispatch(lease):
    inputs = requested()
    if inputs is None:
        return False
    route = inputs['smoke_route']
    number = inputs.get('smoke_number', '')
    if route not in ['issue', 'pull_request'] or not re.fullmatch('[1-9][0-9]*', number):
        raise ValueError('Smoke requires a route and submission number')
    tag = TAG
    if route == 'issue':
        issue = s.api(f'issues/{number}')
        # smoke=True: only a pinned fixture passes issue_submission, so a bound of 0 elsewhere is still refused there.
        sub = issue_submission(s.issue_input(issue, smoke=True))
        selected = s.issue_request(issue, sub)
        login = selected['issue_submitter_login']
    else:
        import pr_submissions as p
        pr = p.api(f'pulls/{number}')
        selected = p.inspect_pr(pr)
        selected.update(verifier_commit=os.environ['GITHUB_SHA'], gate='ready')
        login = selected['pr_submitter_login']
    if route == 'issue' and fixture(selected['submission']) == AS_FIXTURE:
        tag = AS_TAG
    silent_tag = next((name for name, pinned in SILENT.items() if fixture(selected['submission']) == pinned), None)
    if route == 'issue' and silent_tag:
        tag = silent_tag
        # Only a maintainer test issue: the label needs triage rights, and the acknowledgement pass skips it.
        # Not author_association: the job token sees a private org member as CONTRIBUTOR (issue #68, 2026-10-27).
        # The dispatching maintainer must be the issue's author: never another person's issue.
        labels = [label.get('name') for label in issue.get('labels') or [] if isinstance(label, dict)]
        actor = os.environ.get('GITHUB_ACTOR', '').lower()
        if 'test' not in labels or not actor or (issue.get('user') or {}).get('login', '').lower() != actor:
            raise ValueError('This smoke requires a maintainer test issue (label test)')
    selected.update(test_only=True, live_smoke=tag, lease_kind="smoke",
                    record_gate={'test_only': True, 'reason': 'authorized fixed-pin smoke; record gate bypassed'})
    # A short build deadline (task 3a0d2fb4): a maintainer smoke of a split profile can make build2..build4 run on a
    # fixture that fits one build job. Only a silent issue smoke; verifier.prepare refuses it off a test_only run.
    minutes = inputs.get('smoke_build_minutes', '') or ''
    if minutes:
        if route != 'issue' or not silent_tag or not re.fullmatch('[1-9][0-9]{1,2}', minutes) or not 30 <= int(minutes) <= 300:
            raise ValueError('smoke_build_minutes must be 30 to 300, and only on a silent issue smoke')
        selected['smoke_build_seconds'] = int(minutes) * 60
    if not active(selected):
        raise ValueError('Smoke request is outside the fixed test scope')
    # Explicit maintainer dispatch may repeat the fixture; automated scans cannot.
    Path('requests').mkdir(exist_ok=True)
    Path(f'requests/{number}.json').write_text(s.canonical(selected)+'\n')
    s.selection_outputs([s.matrix_entry(int(number), login.lower(), route, selected['submission'])])
    return True
