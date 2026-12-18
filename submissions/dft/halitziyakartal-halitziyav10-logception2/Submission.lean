/- current version proves  O(n√logn·log∘²n·(log∘³n)^(d∑ₘ₌₄∞ log∘ᵐn))  thus another logception :)  -/
/-when mentioning me in papers etc use my full name "Halit Ziya KARTAL"   using just surname feels ambiguous and hard to see where i was mentioned since its a relatively common surname-/
/-
hello again i am around at  O(n√logn*loglogn*logloglogn^2loglogloglogn) but send weaker one since it was shorter and compiling better while current submission thing doesn't use over 0.0001 anyways,  i am sending it as this, probably nearly everything here and other comments are stale, i can update rest later i guess
-/
/-
sending this fast and can send credit fix later,  almost everything below might be stale since i kinda redid the tree it compiles some order of magnitude faster with near 1 order smaller code size too like even llm models can fit their full context window, so probably no one elses code left except some openai codes (some were unchangable status)( currently mathlib etc consume most time and ram by the way)(more info in text folder)
-/
/-
Big O Speedrun submission: exact DFT of every length, and convolution, with saving
389848144653/100000000000000 (= 0.00389848144653; the certificate holds at 194924072327/(5·10^13) = 0.00389848144654), in OpenAI's
exact computational model.
Entry point: Work/U7604/Chain/FourierTB/Main.lean.

What is new over my previous entry, submissions/dft/halitziyakartal-halitziyav6-pi
(bigospeedrun/verifier PR #156, saving π/1000), whose header follows below unchanged: a new
supplier word and a new controller, #7776's closed 48-call batch caller (Ali Romman, aliromman
4f7c67a, research/p104-dual-supplier-lift), in place of the owned772 word and Ali Romman's 19-leaf
binary query tree, on a rebuilt tree.
* the supplier: the complex native word of #8027 (Ali Romman, aliromman, with Codex; PR head fb9b6a7b,
  research/p104-live-relative-gain/, rebuilt by the PR's journals; word sha256 38d2b3a2...cbfb, layout
  0ce3f9e3...b8ee), after #7830's double paid-chain contraction (Chris R, Clear1nsight, with Codex;
  payload sha256 7660985e...9b48), which continues the #7786 "iterated returns" word at head 89a67c40
  (continuation/WORD.json.gz, payload sha256 c447b6d5...83cb), which extends
  the earlier #7786 word (e40b999d...cec3), which builds on #7781 (Clear1nsight, subdivided helper
  births), which builds on #7776's line (Ali Romman) with #7774's paid replacements and #7756's
  native graph. Lowered event by event and checked by the dense word replay (the path Work/U7604 is
  kept from my previous entry). Same 200 ports and per-port end contracts; now 891 helper
  slots and 733 owned fields. Per call it pays 1:3809 2:792 3:480 4:226 5:314 6:41 7:10 8:2, and its
  helpers end at ranks 1:21 2:9 3:10 4:241 5:33 6:1 7:14 8:33 9:529;
* the unit: the 48-call batch; per gauge copy it pays blocks of rank
  1:183312 2:38016 3:23040 4:10848 5:15072 6:1968 7:480 8:1344 16:1248 24:1248 32:1248 40:1248
  48:1248 56:1248
  and leaves jobs of
  1:1008 2:432 3:480 4:11568 5:1584 6:48 7:672 8:1584 9:25872 17:1248 25:1248 33:1248 41:1248 49:1248
  57:1248 65:1248 129:624
  axes (Data/BaseUnit/Rate.lean, `blockHist` and `targetHist`);
* the tensor power: as before (12^12800 / 11^12800); the rate certificate holds at
  1 - 194924072327/(5·10^13) (Data/BaseUnit/Rate.lean), the seam at 1 - 3898481446539/10^15, and the stated saving
  is the exponent constant of Race.bound (Submission.lean), proved directly from dft_program;
* the tree is rebuilt against my previous entry (38 Lean files): the word's data, packed and
  decoded inside Lean, and its checks (Data/StageRoute/, Cert/StageRoute.lean, Cert/Scalar/), the
  batch caller and the unit's native price (Data/Batch/, Cert/Batch/, Data/BaseUnit/Rate.lean), the
  checkers and the engine (Cert/, Engine/), and the chain (Work/U7604/Chain/FourierTB/Main.lean);
  OpenAI's files are kept unchanged except their import lines; ideas credited in central/Credits.lean.

Credits: the headers of my previous entries below credit the construction and everything it
builds on.
  Author and supervisor: Halit Ziya KARTAL (https://github.com/HalitZiyaKARTAL,
  https://halitziyakartal.github.io).
  credit:  organized whole thing while models like opus was making lots of retarded mistakes, or dumb limits at claude code, also including claude resetting the container that was just left for something like 15 mins  unused, which erased data like my record was ready so i made and used new tools that recover information with even automating mcp tools etc etc, well it add me experience at least,  i was also using opus deepseek hybrid since anthropic tokenizer and was too suboptimal like i had to use heater(my another tool to keep cache warm) etc,  anyway after meddling with claude code binary more i got more experience and sidestepped older limiters i got and used multiple containers to compile lean branches etc etc  which shown mathlib was very bad at lean and nanoda memory,
  when i removed it i was able to compile something like 4 at once per container ( i was under 10 min for lean but new words i used had problematic events that soak ram and cpu so i optimized some more) also after reaching 500 file and one version was being 100mb i optimized hard so made whole lean tree able to fit something like 500-600k tokens of deepseek, which made it simpler since it meant no read requirement from now on(i was using my other tools like building agents copying rewinding, sending agents between sessions etc etc to handle them,  also weirdly i got lots of classifier false positives during math work where deepseek helped more, also fable had less false positives, but didn't add much since it didn't add much more to opus,  anyways basically i coordinated whole thing and handled bottlenecks,  tried to close weak local minima issues of models etc etc thus resulted in improvements, i also have lean for integer side too but i also waited it for credits which costs time, probably a bit dumb desicion to wait for them,
  but math side have 6 open claims as axioms(i had proven it unconditional(3 classics) for 6e-5 and rest was upgrade package making something like 34/10000), i kinda half solved them too, soo if you have compute to share i can also list under compute sponsors if you want( tokens i meant, and not dumb ones like haiku considering even opus does random rm rf calls etc ) anyways trying to keep shorter now, i could send more to pr maybe but i have other projects to handle too so i am not sure, also i plan to redo whole tree a bit more since its still suboptimal for my taste, soo thats kinda it for now you and comment pr to reach, bye for now
  LLM credits↓
  primarily with heavily modified claude code and  opus 5.5 deepseek fable 5.2 hybrid and some other models-harnesses( if anyone wants to sponsor i can try to do some with their models or harness too, or if economic i can mention as sponsors in credits)

  note: i was planning to share at 33
  365 365.25 366.25 etc (double digit easter eggs i hide at pi, and year easter eggs including astronomical ones too) but i wasted time so i will probably share more regular one this time(but i still put a 42 as file number:)  )
-/

/-
Big O Speedrun submission: exact DFT of every length, and convolution, with saving exactly
π/1000 (Race.bound_pi: O(n (log n)^(1 - Real.pi / 1000))), in OpenAI's exact computational
model. Entry point: Work/BQT/FourierTB/Main.lean.
The board's bound field takes a reduced fraction only, so manifest.json and Race.bound carry
π/1000, cut right after π's first 33 (…26433): 31415926535897932384626433/10^28. Race.bound
follows from Race.bound_pi, since that fraction is below π/1000 (Work/BQT/PiCut.lean).

What is new over my previous entry, submissions/dft/halitziyakartal-halitziyav5-pre-pi
(bigospeedrun/verifier PR #91, saving 312780997/100000000000): a new controller on the same
supplier. The supplier (the owned772 P104 word, read forward only), the engine, the strict
tensor power and the Fourier chain are those of #91, whose header follows below unchanged
(with #41's and Jacob Sussman's headers under it). The controller is now a binary tree of
query suppliers instead of #41's 16-pair path:
* the caller: Ali Romman's binary query tree: a four-field query extension (two child query
  suppliers, one paid thin query and a paired whole idle give a new query supplier and two
  independent Gaussian outputs), a root of three suppliers with no idle, and the 19-leaf tree
  with root children of 4, 7 and 8 leaves; 19 full calls, 16 thin queries and 34 main fields
  per port, on a 19-stage geometry with 153 label coordinates (Work/BQT/G19);
* new Lean: the controller in #41's controller language (Work/BQT/Ctrl.lean, BQ19.ctrl_diag:
  385 events, every main role ends at one monomial of its own input); the tree's other thin
  query orientation Y += Q X, which is one rank-1 block like Y += Q^-1 X
  (Work/BQT/BQ19/Thin.lean, greach_frame_single); its exponent -1 leaves as #91's backward
  reading; the unit's roles, stages, windows, word and certificate (Work/BQT/BQ19); the raw
  certificate on #91's supplier (Work/BQT/RawBQT772.lean). Per gauge copy it pays blocks of rank
  1:43768 2:8683 3:9424 4:1900 5:3097 6:152 7:171 8:19 16:1872 24:208 32:832 56:208 64:208
  and leaves jobs of
  1:266 2:152 3:76 4:2033 5:266 6:38 7:171 8:361 9:7315 17:1872 25:208 33:832 57:208 65:208 153:208
  axes (raw root about 3.1484983e-3);
* the tensor power: the 12800-fold tensor product of the certified unit, completed to 13^12800
  and split at 12^12800 (the 16/17 pair of #41 and #91 does not fit this unit); the rate
  certificate holds at 1 - 67/21280 (67/21280 = 0.0031484962406, Work/BQT/RateBQT772.lean),
  the seam at 1 - 3148496240/10^12, and the stated saving is the one constant
  statedSavingTB19 = π/1000 (Work/BQT/FourierTB/Goal.lean), below the seam since π < 3.1416
  (Mathlib's Real.pi_lt_d4);
* the board's fraction: 3.1415926535897932384626433 < π (Work/BQT/PiCut.lean, by Mathlib's
  pi_lower_bound method, whose own bounds stop at 20 decimals);
* every new file of this entry is in Work/BQT/; every other file is from my previous entry,
  unchanged.
The private theorems marker_* at the end of 42 files of Work/FwdOnly and Work/BQT are the
author's markers, intentional; they do not affect the proof.

Credits: the header of my previous entry below credits the supplier, the construction and
everything they build on.
  adapted from Ali Romman's research/balanced-query-tree (CrocSwap/integer-mult-bounds
    PR #6348): the binary query tree caller (the four-field query extension with its paid idle,
    the three-supplier root, the 19-leaf tree 4, 7, 8), translated here into #41's controller
    language; the thin query and query-thinned path it extends are Cinna Davis' (PR4440,
    PR4470), credited in #41's header.
  Author and supervisor: Halit Ziya KARTAL (https://github.com/HalitZiyaKARTAL,
  https://halitziyakartal.github.io).
  LLM credits↓
  claude code continued working as usual

  note: huh i finally got to π/1000, took a bit longer,  i also planted few more easter eggs there :)   wondering if leaderboard is gonna use letter pi or fraction which also have few easter eggs and also a teaser,  also in #91 i forgot notes in files since i had low usage and send a bit hurried,  hoping this one is more polished,  if anyone wants to cooperate i am open too
-/

/-
Big O Speedrun submission: exact DFT of every length, and convolution, with saving
312780997/100000000000 (about 3.1278e-3), in OpenAI's exact computational model.
Entry point: Work/FwdOnly/FourierT104W/Main.lean.

What is new over my previous entry, submissions/dft/halitziyakartal-halitziyav4-logception
(bigospeedrun/verifier PR #41, saving 30103/10000000): a new supplier in the same construction. The
controller unit, its tensor power and the engine are those of #41, whose header follows below
unchanged (with Jacob Sussman's header under it). The supplier is now the community's P104 word,
read forward only:
* the supplier: the owned772 P104 word of research/p104-owned772-relay-descent (CrocSwap/
  integer-mult-bounds), taken as published (WORD.json.gz, payload sha256
  44e8ef6bfd6fd0aae5252861534b968f241f3f48b7f9266be2e981bf84a219a8) and lowered event by event to
  Sussman's warp certificate format (Work/FwdOnly/Gen/P104W*): 104 ports, 562 helper slots, 29
  owned fields, 1093 frames, 22834 events. Per call it pays 1:2216 2:457 3:496 4:100 5:163 6:8 7:9
  8:1, and its helpers end at ranks 1:14 2:8 3:4 4:107 5:14 6:2 7:9 8:19 9:385;
* forward only: the word clears its owned fields without uncomputing them, so it has no backward
  (dual) reading, which Sussman's certificate asks for. New Lean: the forward half of his warp
  certificate (Work/FwdOnly/KFwd.lean; a clear is his zeroing scale, sound for any content), and
  the backward route of every call obtained from its forward route by a free wrapper of signed
  exchanges and central-square translations, B = R^-1 F R (Work/FwdOnly/BwdWrap.lean, for every
  conjugation window of the unit). The scalar replay of the word is checked by the kernel in seven
  segments, composed in Lean, so that no module needs more than about 4 GB;
* the unit: #41's 16-pair query-thinned controller (PR4440, Cinna Davis), prefix a = 8, on the
  18-stage geometry with 145 label coordinates, now on this supplier. Per gauge copy it pays blocks
  of rank
  1:41448 2:8226 3:8928 4:1800 5:2934 6:144 7:162 8:18 16:416 24:416 32:416 40:416 48:416 56:416
  64:416 72:208
  and leaves jobs of
  1:252 2:144 3:72 4:1926 5:252 6:36 7:162 8:342 9:6930 17:416 25:416 33:416 41:416 49:416 57:416
  65:416 73:208 145:208
  axes (raw root about 3.1278114e-3);
* the tensor power: the 11340-fold tensor product of the certified unit, made strict as in #41
  (PR4412, PR4414, PR4416): every job is completed to 17^11340 axes and every paid block is split at
  16^11340; the rate certificate holds at 1 - 727/232431 (727/232431 = 0.0031278099737,
  Work/FwdOnly/P104WRate.lean), the seam at 1 - 3127809973/10^12, and the stated saving is the one
  constant statedSavingT104W (Work/FwdOnly/FourierT104W/Goal.lean);
* every new file of this entry is in Work/FwdOnly/; every other file is from my previous entry,
  unchanged.

Credits: the header of my previous entry below credits the construction and everything it builds on.
  adapted from research/p104-owned772-relay-descent (CubeJerry; prepared with OpenAI Codex, as its
    PROOF.md says; commit f714f27d6 on CrocSwap/integer-mult-bounds main): the owned772 word itself.
  adapted from DreamingOfClouds' PR6143 (research/p104-root-relay-descent), PR6030
    (research/p104-helper470-twin-rung-removal) and PR5907 (research/p104-helper468-rung-removal):
    the relay descents and rung removals that word is built on.
  adapted from Ali Romman's PR5827 (research/p104-unread-path-resynthesis): the word and checker
    chain of that line; inspired by his research/p104-productive-controller (PROOF.md section 3,
    the inverse of his direct wrapper of PR5398): a forward-only caller whose backward interfaces
    are signed exchanges and central-square translations, which Work/FwdOnly/BwdWrap.lean proves
    in Lean for this model.
  the P104 lineage before them (from PR2305, with PR2219 and PR2152) is credited in their NOTICE
    files.
  Author and supervisor: Halit Ziya KARTAL (https://github.com/HalitZiyaKARTAL,
  https://halitziyakartal.github.io).
  LLM credits↓
  claude code continued working as usual

  note:  umm i kept it as backup so it might not be polished enough, it was a draft i kept before targeting pi/1000 so if anything weird notify me ( at ai i kinda reached my usage limit so i kinda handled it manually some parts, which might be caused weak internal reviews( i usually let ai check deep before publish to be safe))  also if anyone wants to cooperate i am also open to it, since its a bit boring doing it myself solo,  especially at integer side which used lots of compute and budget
-/

/-
Big O Speedrun submission: exact DFT of every length, and convolution, with saving
30103/10000000 (about 3.0103e-3: log10(2)/100 rounded up in its fifth digit, on purpose; see
the note in the credits), in OpenAI's exact computational model.
Entry point: Work/FourierT16A8Z/Main.lean.

What is new over my previous entry, submissions/dft/halitziyakartal-halitziyav3-tensor
(bigospeedrun/verifier PR #40, saving 26159999/10000000000): about 15% more saving, from a larger
unit of the same controller family on a patched native supplier, in the same construction, a
tensor power of a productive-helper unit, run in the engine of Jacob Sussman's entry
submissions/dft/jacobalansussman-lever-2979-full-cut (saving 3577409/2000000000), whose header
follows below unchanged. The supplier, the unit and the tensor power are adapted from the
integer-multiplication line (CrocSwap/integer-mult-bounds):
* the supplier: the #2979 word as patched in PR4470 (Cinna Davis: a joint optimization of helper
  entrances, exits and scalar contact frames), on zxv's exact native supplier, with the retiming of
  PR4441 and the missing span of PR4447 (Cinna Davis). Its native data is generated here from
  PR4470's published files with Sussman's generators and certified in his format
  (Work/GCert/Data/Gen/S2979Z*, Work/PWGen, Work/P4L/LFBaseZ), with no zero buffers and 8 centre
  copies. Per call it pays 1:2237 2:388 3:494 4:147 5:36 8:8, and its helpers end at ranks
  4:28 7:7 8:47 9:326;
* the unit: the 16-pair query-thinned controller of PR4440 (Cinna Davis), prefix a = 8, on that
  supplier and an 18-stage geometry with 145 label coordinates: eighteen full native calls,
  fifteen windows, and fifteen thin queries per port (a copy into fresh scratch, one rank-1 step,
  an add back); every helper slot is a fresh productive helper job (PR4359, zxv) that ends on its
  residual rank. Per gauge copy it pays blocks of rank
  1:41946 2:6984 3:8892 4:2646 5:648 8:144 16:448 24:448 32:448 40:448 48:448 56:448 64:448 72:224
  and leaves jobs of
  4:504 7:126 8:846 9:5868 17:448 25:448 33:448 41:448 49:448 57:448 65:448 73:224 145:224
  axes (raw root about 3.0201660e-3);
* the tensor power: the 7760-fold tensor product of the certified unit, made strict as in the
  strict tensor powers of PR4412, PR4414 and PR4416 (Cinna Davis): every job is completed to
  21^7760 axes and every paid block is split at 20^7760, so every paid block is smaller than every
  job and Sussman's mixed-target recursion applies; the rate certificate holds at
  1 - 4719/1562500, and the stated saving is kept below it at 30103/10000000;
* new Lean: the certified supplier above, the 18-stage geometry (Work/G18), the controller, roles,
  stages, thin queries, windows, word and certificate of the unit (Work/P16A8) on the operator
  semantics, frames and segments of Work/P4L and Work/P3/Ctrl4, fresh productive helpers as live
  roles (Work/Fresh/Helpers), a rule for any list of job sizes (Work/Mixed/MultiTarget,
  Work/Mixed/Bridge/CoreK), the tensor product of certified words with its powers, strict form and
  engine (Work/TensorEng), the rate certificate (Work/TensorProto) and the chain Work/T16A8Z,
  Work/FourierT16A8Z, adapted from Sussman's chain. Every other file is his, unchanged; files of
  his that this proof does not import are left out.

Credits: Jacob Sussman's header below credits his construction and everything it builds on;
the credits of my earlier work are in the header of my previous entry (its Submission.lean).
  Author and supervisor: Halit Ziya KARTAL (https://github.com/HalitZiyaKARTAL,
  https://halitziyakartal.github.io).
  LLM credits↓
  claude code continued working as usual

  note: i intentionally made it O(n(logn)^(1-(log2)/100))  can be nice to keep it at least until someone gets to π(pi)/1000   it looks more funny this way :)
-/

/-
Big O Speedrun submission: exact DFT of every length, and convolution, with saving
3577409/2000000000 (= 17887045/10^10, about 1.7887e-3), in OpenAI's exact
computational model. Submitted by Jacob Sussman (GitHub: jacobalansussman).

What is new in this proof
Every entry on this board before my lever submissions gives each array of its circuit a job of
the same size. This proof uses a new recursion that feeds a circuit with jobs of two sizes in a
fixed ratio (the mixed-target recursion), and a step I call the lever. The circuit is the
community's circuit of CrocSwap/integer-mult-bounds pull request #2979, with one change: a new
table of where helper storage goes, which I solved for this proof with the allocation model and
the placement program of the community's #3815 (made tolerant: 9 roles with no planned slot
left went to free places that obey the same rules). The words, the order of the runs and the
dispatch stay #2979's; #2979's own owner engine accepts the new table, and so do the other
checks of #2979's line except those that ask for a higher figure without the lever. In it,
16,576 blocks of rank 48 in each round are the first operation on their own array, and no other
idle block has rank 48. This proof removes each of them entirely (the full cut), so that its
array takes a job of 25 axes instead of 73; nothing has to be split. The recursion stays
correct as long as every paid block is smaller than every job (23 < 25). Without the lever the
new table is worse than #2979's own; it pays off only with the full cut. The Lean proofs of the
recursion, of the head lemma behind the cut, and of the port of the #2979 circuit (74 copies,
666 runs, helper storage hosted across copies, borrowed helpers with free linear changes of
coordinates) are new. Underneath are my earlier extensions of the engine, first published in
the fifth revision of my repository: exit frames (under Submission/XExit/) and hosting of
helper storage (Submission/Work/XHost*/). The new files were written by the agents (Claude)
working with me. They are machine-checked; a line-by-line human review has not been done yet,
and I would welcome one.

Credits
- Marius-Paul Dumitrean (with Anthropic Claude): the #2979 circuit (joint rank-7 end frames),
  on his #2942 and #2930, Jeremy Kothe's rewrites (#2957, #2948, #2966) and his preload
  supplier and frame accounting (#2894, #2833), Mason Hale's paired extractions and T74
  chronology (#2917), Jeremy Diviney's paired extraction and certificate (#2908), Dugongue's
  composition and packing lineage (#2969, #2863, #2839: the owner engine that checks the new
  table), Yiyang Lu's flow model (#2857, #2848), Ross Richardson's rank-seven obstruction
  (#2918), Tekalign's owner checker, icekylinx's auditor, themilkman216's integrality
  observation and Gareth Davidson's terminal-subspace bounds (#1995, #2013).
- Erwan Secousses / ChaloupeMusic (#3815): the allocation model and the placement program
  with which the new table was made.
- Cinna Davis (1337isnot1337, #2226, with OpenAI Codex): the borrowed helpers and their warps,
  and the exact Clifford machinery that checks them; Jeremy Kothe (#2312): the width exchange;
  icekylinx, DreamingOfClouds and chafreaky: the native and wrapper lineage underneath.
- Rohan Arun, Marius-Paul Dumitrean, Jeremy Kothe, LeverRank, Thomas DiFiore, Jeremy Diviney,
  Chafik Boukhalfa (chafreaky) and Vlado Vojdanovski: the T74 layout the circuit grows from.
- Ryan Shea: the conversion pipeline, the generators and the Lean tree this proof is laid over.
- Nil Mamano: the gauged Lean extension, the Lean files of the nine-stage network and the
  Fourier chain templates of his record submission.
- Dugongue (#401), Zhihao Chen / jacklightChen (#377, #425), lydakis (#275) and DaysSky (#363):
  the entrance gauges and banks, the compressed layout and the argument for mutable sources, the
  bank patterns, the bridged layout and the idea of hosting helpers in idle arrays.
- The authors of CrocSwap/integer-mult-bounds, whose circuits and checks all of this builds on.
- OpenAI: the exact computational model, the statement and the all-length reduction
  (openai/math).
- Jacob Sussman (me): the Lean engine that the earlier entries run on, its extensions for exit
  frames, mutable sources and hosting, the mixed-target recursion, the lever with its full cut,
  the new table and the port.
The complete list, with every pull request, is in the NOTICE of the programs repository below.

Source and packaging
Base: https://github.com/shea256/fourier-transform-below-nlogn, commit
52394849c7ecf3412d39b925d75fc7fdb98994d8, directory lean/complex588. No file of the base
is modified. 286 of the 577 modules of the proof closure are new files.
Entry point: Work/FourierL2979Fc/Main.lean, transform_mainL2979Fc.
The 577-module proof closure is copied under Submission/, changing local import paths
only; this is the packaging of the earlier entry submissions/dft/nmamano-shea-c588, and the
same script reproduces that folder byte for byte. Then, for the verifier's limit of 500
files, 153 small modules (generated data, and chains of modules each importing the one before)
are merged into 23 modules, leaving 447. Each merged module starts with a comment that lists
its members with the sha256 of each original file, and copies each member verbatim after its
import lines, inside its own section; every other file changes only in its import lines.
This adapter selects the existing decimal time bound. The verifier supplies its own trusted
challenge; the source's challenge and wrappers are not used.
Programs, notes and checks: https://github.com/jacobalansussman/wht-power-saving-lean (package/leverAFc)

The upstream NOTICE.complex588 and LICENSE of the base follow, unchanged. The full NOTICE
of the base (lean/complex588/NOTICE) is at the base commit above.


Upstream NOTICE.complex588:
Exact DFT: complex588 instantiation, October 12, 2026

This package retains the Apache-2.0 LICENSE and Jacob Sussman's original NOTICE.
Additional upstream package notices are preserved in third-party/complex588/.
They retain their authors' AI disclosures, including disclosures for work
prepared with Claude. They are provenance notices, not coauthor trailers on
this project's commits.

The source circuit is the atm3 provider reconstructed from Jeremy Kothe's
CrocSwap/integer-mult-bounds PR588, commit
6d0e53b66c29abd17981881a09eaff41ac862d85. Its direct lineage includes
eumemic's complex witnesses; DominikScholz's entrance promotions and structural
gain; jeremykothe2's multi-cut kernels; jon314159's joint-prefix work; and
Chafik Boukhalfa/chafreaky's frame coalescences and portable identity checks.
The inherited notices also credit rohanarun, Dugongue, icekylinx,
DreamingOfClouds, higherbeing, lydakis, and the earlier community contributors.
Douglas Colkitt/CrocSwap maintains the community repository. OpenAI supplies
the original #109/#130 framework. The native conditional integer-multiplication
headline is not claimed as a Fourier theorem.

The general Lean program engine, frame/circuit checker, cost accounting and
Fourier formalization are Jacob Sussman's, with the community extensions
identified in the preserved source headers. The dedicated entrance-gauged
nine-stage layout is Dugongue's #401 on Zhihao Chen/jacklightChen's #377,
building on DaysSky's bridged layout and lydakis's bank patterns. The #401
Lean files name DFT Bridge3 and DFT New Sums; the record instance names DFT Lean.
These files are taken from Nil Mamano's published Big O Speedrun submission,
bigospeedrun/verifier commit 025396033eede56e3af6e02ed2679ba828381bd5.
Their mathematical definitions and proofs are unchanged; only the Submission.
import prefix is removed. OpenAI's exact model and all-length reduction remain
the source of the final Fourier theorem.

New integration in Ryan Shea's project, with OpenAI Codex assistance:
source-copy lowering of the mutable-source provider; rational handling of
target preconditioning and register scales; exact cyclic bank packing;
generated C588 local checks and the C588 Fourier instance; reproducibility,
negative controls, source audit, comparisons and reporting. No authorship of
the imported local circuit, geometry, checker soundness proofs or Fourier
reduction is claimed. This is a new checked instantiation, not verification
of the native idle-data hosting or hyperplane-ended #596 construction.

The general generator headers in generated files are retained as lineage
information. The current reproducible entry points are the scripts under
research/complex-transfer-588-596 and scripts/regenerate.py; SOURCE_MANIFEST.json
classifies all 63 new modules and the unchanged upstream dependency closure.

Same-agent second-pass checks are not independent human mathematical review.


Upstream LICENSE:
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
import Submission.FivePrograms
import Submission.Q64Install
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace OAI.PowerSaving.RAM
open Ty
@[reducible] def Ty.T : Ty → Type
  | w => ℕ
  | c _ => ℂ
  | p s b => s.T × b.T
  | a b => Tape b.T

noncomputable def Ty.blank : (t : Ty) → t.T
  | w => 0
  | c _ => 0
  | p s t => (s.blank, t.blank)
  | a b => Tape.empty b.T

noncomputable def Atom.run {allow a b} : Atom allow a b → a.T → Bill b.T
  | .lit n, _ => Bill.word n
  | .int f, x => f.run x
  | .cz _, _ => Bill.one 0
  | .cone, _ => Bill.one 1
  | .add _, (x,y) => Bill.one (x+y)
  | .sub _, (x,y) => Bill.one (x-y)
  | .scale _, (x,y) => Bill.one (x*y)
  | .inv, x => ⟨x⁻¹,1,0,x ≠ 0⟩
  | .cross _, (x,y) => Bill.one (x*y)
  | .id, x => Bill.one x
  | .fst, x => Bill.one x.1
  | .snd, x => Bill.one x.2
  | .len, x => Bill.word x.len
  | @Atom.look _ s, (x,i) => Bill.one (x.look i s.blank)

@[reducible] def Handler : Port → Type
  | none => Unit
  | some (s,t) => s.T → Bill t.T

noncomputable def Code.run {allow r s t} : Code allow r s t → Handler r → s.T → Bill t.T
  | .atom op, _, x => op.run x
  | .comp f g, h, x => ((f.run h x).pass (g.run h)).pay 1 0
  | .fork f g, h, x => (f.run h x).pass (fun y => (g.run h x).pass (fun z => Bill.one (y,z)))
  | .ifz q f g, h, x => ((q.run h x).pass (fun y =>
      if (y : ℕ) = 0 then f.run h x else g.run h x)).pay 1 0
  | .loop n init body, h, x =>
      ((n.run h x).pass (fun l => (init.run h x).pass (fun y =>
        Bill.steps y (fun i z => body.run h (x,(i,z))) l))).pay 1 0
  | @Code.tab _ _ _ t n body, h, x =>
      ((n.run h x).pass (fun l =>
        Bill.tab l t.blank (fun i => body.run h (x,i)))).pay 1 0
  | @Code.sow _ _ _ t n count body, h, x =>
      ((n.run h x).pass (fun l => (count.run h x).pass (fun k =>
        Bill.sow l k t.blank (fun i => body.run h (x,i))))).pay 1 0
  | .importClosed f, _, x => (f.run () x).pay 1 0
  | .call, h, x => (h x).pay 1 0
  | .descend base step, _, (k,x) =>
      (depthRun (base.run ()) (step.run) k x).pay 1 k

noncomputable abbrev run {allow s t} (f : Prog allow s t) (x : s.T) : Bill t.T :=
  f.run () x

end OAI.PowerSaving.RAM

namespace OAI

namespace ExactFourier
noncomputable def zeta (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
end ExactFourier

namespace PowerSaving
noncomputable section
open RAM RAM.Ty

abbrev root := ExactFourier.zeta

abbrev Vec (n : ℕ) := Fin n → ℂ

def conv (n : ℕ) (x y : Vec n) : Vec (2*n-1) :=
  fun k => ∑ r : Fin n, ∑ s : Fin n, if r.val+s.val=k.val then x r*y s else 0

end
end PowerSaving
end OAI

namespace OAI.PowerSaving
noncomputable section
open RAM RAM.Ty

def dft (n : ℕ) (x : Vec n) : Vec n :=
  fun j => ∑ k, (root n) ^ (j.val*k.val) * x k

abbrev dftInKind := p w (p sc (a (c Paint.left)))
abbrev dftOutKind := a (c Paint.left)

def DFTProgram (order : Prog false w w) (solve : Prog false dftInKind dftOutKind)
    (W : ℕ → ℕ) : Prop :=
  ∃ cBound : ℕ, ∀ n : ℕ, 0<n →
    let cap := (n+2)^cBound
    let d := run order n
    W n + 10*(n+2) ≤ cap ∧ d.peak ≤ cap ∧ d.valid ∧
    0 < d.val ∧ d.val < 1024*n^3 ∧ d.val ≤ cap ∧
    ∀ x : Vec n,
      let result := run solve (n, root d.val, (⟨n,x⟩ : Tape ℂ))
      result.valid ∧ result.peak ≤ cap ∧ d.work+1+result.work ≤ W n ∧
      result.val = (⟨n, dft n x⟩ : Tape ℂ)

abbrev convInKind := p w (p sc (p (a (c Paint.left)) (a (c Paint.right))))
abbrev convOutKind := a (c Paint.both)

def ConvProgram (order : Prog false w w) (solve : Prog true convInKind convOutKind)
    (W : ℕ → ℕ) : Prop :=
  ∃ cBound : ℕ, ∀ n : ℕ, 0<n →
    let cap := (n+2)^cBound
    let d := run order n
    W n + 10*(n+2) ≤ cap ∧ d.peak ≤ cap ∧ d.valid ∧
    0 < d.val ∧ d.val < 1024*(2*n-1)^3 ∧ d.val ≤ cap ∧
    ∀ x y : Vec n,
      let result := run solve (n, root d.val, (⟨n,x⟩ : Tape ℂ),(⟨n,y⟩ : Tape ℂ))
      result.valid ∧ result.peak ≤ cap ∧ d.work+1+result.work ≤ W n ∧
      result.val = (⟨2*n-1, conv n x y⟩ : Tape ℂ)

end
end OAI.PowerSaving

namespace OAI.PowerSaving.RAM
@[reducible] noncomputable instance complexVenue : Venue := ⟨ℂ,inferInstance⟩
@[reducible] noncomputable instance complexScalar : Scalar := ⟨ℂ,0,1,(·+·),(·-·),(·*·),Inv.inv⟩
instance : Venue.Char0 := ⟨fun {_ _} h=>Nat.cast_inj (R:=ℂ) |>.mp h⟩
end OAI.PowerSaving.RAM
namespace OAI.PowerSaving.RAM
theorem range_sum (f:ℕ→ℂ) (n:ℕ) : Venue.S f n=∑ j∈Finset.range n,f j := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Venue.next,ih,Finset.sum_range_succ]
end OAI.PowerSaving.RAM
namespace OAI.PowerSaving
@[reducible] noncomputable instance : Quarter := ⟨Complex.I,Complex.I_mul_I⟩
@[simp] theorem quarter_I : Quarter.I = Complex.I := rfl
namespace ShearWitness
open Complex
noncomputable section
def shearT (z : ℂ) := 1 + z * starRingEnd ℂ z
def shearB (z : ℂ) := I * shearT z + z
theorem shear_factors_ne (z:ℂ) :
    let b:=shearB z; let t:=shearT z; let x:=b*t
    x*(b+I*t)≠0 ∧ x*((b+t)*(b-t))≠0 := by
  have t : (shearT z).re=1+normSq z := by simp [shearT,mul_conj]
  have ti : (shearT z).im=0 := by simp [shearT,mul_conj]
  have u : 0<(shearT z).re := by rw [t]; linarith [normSq_nonneg z]
  have h : 0<(shearB z).im := by
    simp [shearB,t,normSq_apply]
    nlinarith [sq_nonneg z.re,sq_nonneg (z.im+1/2)]
  have nz : ∀ x:ℂ,0<x.im→x≠0:=fun x e p=>by simp [p] at e
  have a:=mul_ne_zero (nz _ h) (show shearT z≠0 from fun e=>by simp [e] at u)
  exact ⟨mul_ne_zero a (nz _ (by simp;linarith)),mul_ne_zero a
    (mul_ne_zero (nz _ (by simpa [ti] using h)) (nz _ (by simpa [ti] using h)))⟩

@[reducible] instance : ReelKit.Dual := ⟨starRingEnd ℂ,by
    intro n u hn hu
    refine eq_inv_of_mul_eq_one_right ?_
    have e : Complex.normSq u=1 := (pow_left_inj₀ (Complex.normSq_nonneg _) zero_le_one hn.ne').mp
      (by rw [←map_pow,hu,map_one,one_pow])
    rw [Complex.mul_conj,e,Complex.ofReal_one],shear_factors_ne⟩
end
end ShearWitness
end OAI.PowerSaving
namespace OAI.PowerSaving.ReelKit
instance : Reflect := ⟨map_add (starRingEnd ℂ),map_mul (starRingEnd ℂ)⟩
end OAI.PowerSaving.ReelKit
namespace OAI.PowerSaving.RAM
open Finset Ty
noncomputable section
set_option linter.auxLemma false in
theorem Code.eval_eq {m r s t} (f : Code m r s t) : HEq f.eval f.run := by
  delta Code.eval Code.run
  delta Code.eval._f Code.run._f
  delta Code.eval.match_1 Code.run.match_1
  delta Atom.eval Atom.run
  delta Atom.eval.match_1 Atom.run.match_1
  delta Ty.pad Ty.blank
  delta Ty.pad._f Ty.blank._f
  delta HandlerV Handler
  delta Ty.Cell Ty.T
  rfl
end
end OAI.PowerSaving.RAM
namespace OAI.PowerSaving
open RAM Bench Modulus ReelKit Filter Asymptotics Real
noncomputable section
namespace Timing
abbrev logN (n : ℕ) : ℝ := log (n:ℝ)
abbrev logLogN (n : ℕ) : ℝ := log (logN n)
lemma logN_tendsto : Tendsto logN atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
lemma logLogN_tendsto : Tendsto logLogN atTop atTop := Real.tendsto_log_atTop.comp logN_tendsto
lemma log2_min : 2/3 ≤ log (2:ℝ) := by
  have hh := le_log_one_add_of_nonneg (show (0:ℝ)≤1 by norm_num)
  norm_num at *
  exact hh

lemma log_pow_le_rpow {v : ℕ→ℝ} (h : Tendsto v atTop atTop) (d : ℕ) {p c : ℝ} (hp : 0<p) (hc : 0<c) :
    ∀ᶠ n in atTop, log (v n)^d ≤ c*v n^p := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop (d:ℝ) hp).comp_tendsto h).def hc,
    h.eventually_ge_atTop 1] with n hn he
  rwa [Function.comp_apply, Function.comp_apply, rpow_natCast, Real.norm_of_nonneg (pow_nonneg
    (Real.log_nonneg he) _), Real.norm_of_nonneg (rpow_nonneg (by linarith) _)] at hn
end Timing
end
end OAI.PowerSaving

section

namespace Pro9.Rate
open Filter Asymptotics OAI.PowerSaving OAI.PowerSaving.Timing
noncomputable section

def powerFive (n : ℕ) : ℝ :=
  (n : ℝ) * Real.sqrt (logN n) * (logLogN n)^5

def score (C : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * Real.sqrt (logN n) * Real.exp (C * Real.sqrt (logLogN n))

theorem powerFive_to_score {C : ℝ} (hC : 0 < C) :
    powerFive =O[atTop] score C := by
  have growth := log_pow_le_rpow logLogN_tendsto 1 (p := 1 / 2)
    (c := C / 5) (by norm_num) (by positivity)
  apply IsBigO.of_bound 1
  filter_upwards [growth, logLogN_tendsto.eventually_gt_atTop 0] with n h hy
  rw [pow_one, ← Real.sqrt_eq_rpow] at h
  unfold powerFive score
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.exp_log (show 0 < (logLogN n)^5 by positivity), Real.log_pow,
    Real.exp_le_exp]
  push_cast
  linarith

end
end Pro9.Rate

end

section

namespace Pro9.B10.LineWalsh
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench
open AxisTensor ReelKit Modulus Timing Filter Asymptotics Real Pro9.Rate
noncomputable section
set_option maxHeartbeats 160000

private theorem log2_cast {k:ℕ} {x:ℝ} (hx:0<x) (hy:3≤log x) (hk:(k:ℝ)≤2*x) :
    (k.log2:ℝ)≤2*log x := by
  by_cases e:k=0
  · simp [e]; linarith
  have z:(2:ℝ)^k.log2≤(k:ℝ):=by exact_mod_cast Nat.log2_self_le e
  have q:=log_le_log (by positivity) (z.trans hk)
  rw [log_pow,log_mul (by norm_num) hx.ne'] at q
  linarith [mul_le_mul_of_nonneg_left log2_min (Nat.cast_nonneg (α:=ℝ) k.log2),
    log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem total [PhaseLaw] {N : ℕ → ℕ} (h : ∀ n, n ≤ N n ∧ N n ≤ 2*n) (a b : CostWitness) :
    (fun n => ((method price).total a b N n:ℝ)) =O[atTop] powerFive := by
  obtain ⟨B,T,g⟩:=fifth positive increasing (fun k=>(Q64.wsize k).2) h a b
  refine IsBigO.of_bound (Real.sqrt ((B:ℝ)*2^11)) ?_
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (0:ℕ),
    logN_tendsto.eventually_ge_atTop 3,logLogN_tendsto.eventually_ge_atTop 3] with n hn hn0 hx hy
  have x:0<logN n:=by linarith
  have y:0<logLogN n:=by linarith
  have u:0<(n:ℝ):=by exact_mod_cast hn0
  have j:(n.log2:ℝ)≤2*logN n:=log2_cast u hx (by linarith)
  have k:(n.log2.log2:ℝ)≤2*logLogN n:=log2_cast x hy j
  have q:(((method price).total a b N n):ℝ)^2 ≤ B*(n:ℝ)^2*n.log2*(n.log2.log2:ℝ)^10:=
    by exact_mod_cast g n hn
  unfold powerFive
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt x.le]
  apply q.trans
  calc
    _ ≤ B*(n:ℝ)^2*(2*logN n)*(2*logLogN n)^10 := by gcongr
    _ = _ := by ring
end
end Pro9.B10.LineWalsh

end

section


namespace Pro9.B10.LineWalsh
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench
open Modulus Timing Filter Asymptotics Real Pro9.Rate Finset
noncomputable section
set_option maxHeartbeats 400000

theorem old_saving (s : ℝ) (hs : s < 1/2) :
    powerFive =O[atTop] (fun n : ℕ => (n:ℝ) * (logN n)^(1-s)) := by
  apply IsBigO.of_bound 1
  have h := log_pow_le_rpow logN_tendsto 5 (p:=1-s-1/2) (c:=1) (by linarith) one_pos
  filter_upwards [h,logN_tendsto.eventually_gt_atTop 0,
    logLogN_tendsto.eventually_gt_atTop 0] with n hb hx hy
  rw [one_mul] at hb
  unfold powerFive
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul,
    Real.sqrt_eq_rpow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx.le (1/2))).trans
  rw [← Real.rpow_add hx,add_sub_cancel]

def Bounds (W : ℕ → ℕ) : Prop :=
  ((fun n => (W n:ℝ)) =O[atTop] powerFive) ∧
  (∀ C : ℝ, 0<C → (fun n => (W n:ℝ)) =O[atTop] score C) ∧
  (∀ s : ℝ, s < 1/2 → (fun n => (W n:ℝ)) =O[atTop]
    (fun n : ℕ => (n:ℝ) * (logN n)^(1-s)))

theorem bounds [PhaseLaw] {N : ℕ → ℕ} (h : ∀ n, n ≤ N n ∧ N n ≤ 2*n) (a b : CostWitness) :
    Bounds ((method price).total a b N) :=
  let base := total h a b
  ⟨base,fun _ hc => base.trans (powerFive_to_score hc),
    fun s hs => base.trans (old_saving s hs)⟩

end
end Pro9.B10.LineWalsh

end

namespace OAI.PowerSaving.Spectral
noncomputable section
open Finset Complex
lemma root_eq (n : ℕ) : root n = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := rfl

lemma root_primitive (n : ℕ) (hn : 0<n) : PrimRoot (root n) n := by
  have nz : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  intro k
  change (root n)^k=1 ↔ n∣k
  refine ⟨fun h=>?_,fun ⟨q,h⟩=>by
    rw [h,_root_.pow_mul,root_eq,←exp_nat_mul,mul_div_cancel₀ _ nz,exp_two_pi_mul_I,one_pow]⟩
  rw [root_eq n,←exp_nat_mul,exp_eq_one_iff] at h
  obtain ⟨j,hj⟩:=h
  apply Int.natCast_dvd_natCast.mp
  refine ⟨j,Int.cast_injective (α:=ℂ) ?_⟩
  push_cast
  apply mul_right_cancel₀ (show (2:ℂ)*Real.pi*I≠0 from
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero)
  rw [←mul_div_assoc] at hj
  rw [(div_eq_iff nz).mp hj]
  ring

lemma root_four : root 4 = I := by
  have e : 2 * (Real.pi : ℂ) * I / ((4 : ℕ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * I := by push_cast; ring
  rw [root_eq, e, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

lemma root_factor {n m : ℕ} (hn : 0<n) (hm : m ∣ n) :
    (root n)^(n/m)=root m := by
  obtain ⟨q, rfl⟩ := hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at hn
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun e => by simp [e] at hn
  rw [Nat.mul_div_cancel_left _ hm0, root_eq, root_eq, ← Complex.exp_nat_mul, Nat.cast_mul,
    mul_div_assoc', mul_comm (q : ℂ), mul_div_mul_right _ _ hq0]

@[reducible] instance : PhaseLaw := ⟨root,root_primitive,root_four,@root_factor⟩
def extendLine {n : ℕ} (x : Vec n) : Line := fun i => if h : i<n then x ⟨i,h⟩ else 0

lemma front_exact {n : ℕ} (x : Vec n) : front n (extendLine x) = x :=
  funext fun i => dite_eq_left i.isLt

lemma dft_front (n : ℕ) (x : Line) :
    dft n (front n x) = front n (freq n (signedRoot false n) x) :=
  funext fun j => (Fin.sum_univ_eq_sum_range (fun k => root n ^ (j.val * k) * x k) n).trans (RAM.range_sum ..).symm


end
end OAI.PowerSaving.Spectral
namespace OAI.PowerSaving.RAM.Bench
noncomputable section
open RAM Ty ReelKit AxisTensor Spectral Modulus
variable {method : FourierMethod}
open Finset
lemma freq_pad_conv {n : ℕ} (x y : Line) :
    Tape.tab (2*n-1) (linearCoeff n x y) = ⟨2*n-1,conv n (front n x) (front n y)⟩ := by
  refine congrArg (Tape.mk _) (funext fun k => ?_)
  simp only [linearCoeff,range_sum,Finset.sum_range]
  rfl
theorem FourierKernel.dftProgram (kernel : FourierKernel.{0} method false)
    (prep : method.Preparation) : ∃ order solve a b,
    DFTProgram order solve (method.total a b id) ∧
    ∀ n, 0<n → (run order n).val = method.modulus n := by
  obtain ⟨o,s,a,b,c,hc⟩:=kernel.deliver prep
  simp only [exec,eq_of_heq o.eval_eq,eq_of_heq s.eval_eq] at hc
  refine ⟨o,s,a,b,⟨c,fun n hn => ?_⟩,fun n hn => (hc n hn).1⟩
  obtain ⟨he,h1,h2,h3,h4,h5,h6,h7⟩ := hc n hn
  dsimp only
  rw [he]
  refine ⟨h1,h2,h3,h4,h5.trans_le (Nat.mul_le_mul_right _ (by decide)),h6,fun x=>?_⟩
  rw [←front_exact x,dft_front]
  exact h7 (extendLine x)
theorem FourierKernel.convolutionProgram (kernel : FourierKernel.{0} method true)
    (prep : method.Preparation) : ∃ order solve a b,
    ConvProgram order solve (method.total a b convLen) ∧
    ∀ n, 0<n → (run order n).val = method.modulus (convLen n) := by
  obtain ⟨o,s,a,b,c,hc⟩:=kernel.paired prep
  simp only [exec,eq_of_heq o.eval_eq,eq_of_heq s.eval_eq] at hc
  refine ⟨o,s,a,b,⟨c,fun n hn => ?_⟩,fun n hn => (hc n hn).1⟩
  obtain ⟨he,h1,h2,h3,h4,h5,h6,h7⟩ := hc n hn
  dsimp only
  rw [he]
  refine ⟨h1,h2,h3,h4,h5.trans_le (Nat.mul_le_mul_right _ (by decide)),h6,fun x y=>?_⟩
  rw [←front_exact x,←front_exact y,←freq_pad_conv]
  exact h7 (extendLine x,extendLine y)

end
end OAI.PowerSaving.RAM.Bench
namespace Pro9.B10.LineWalsh
noncomputable section
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench
open Modulus Timing Filter Asymptotics Real Pro9.Rate Finset
set_option maxHeartbeats 400000
abbrev Pair : Prop :=
    (∃ order solver a b,
      DFTProgram order solver ((method price).total a b id) ∧
      Bounds ((method price).total a b id) ∧
      ∀ n, 0<n → (run order n).val = batchWorkModulus n) ∧
    (∃ order solver a b,
      ConvProgram order solver ((method price).total a b convLen) ∧
      Bounds ((method price).total a b convLen) ∧
      ∀ n, 0<n → (run order n).val = batchWorkModulus (convLen n))

theorem programs (engine : Runs Q64.walshBill) : Pair := by
  have prep := preparation increasing words
  constructor
  · obtain ⟨o,s,a,b,h,e⟩ := (kernel engine positive increasing).dftProgram prep
    exact ⟨o,s,a,b,h,bounds (N:=id) (fun n => ⟨le_rfl,by change n ≤ 2*n; omega⟩) a b,e⟩
  · obtain ⟨o,s,a,b,h,e⟩ := (kernel engine positive increasing).convolutionProgram prep
    exact ⟨o,s,a,b,h,bounds (N:=convLen) (fun n => by unfold convLen; omega) a b,e⟩

end
end Pro9.B10.LineWalsh


section
namespace Pro9.B10.Q64
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Modulus Timing Pro9.B10.LineWalsh Pro9.Rate
noncomputable section
set_option maxHeartbeats 900000

theorem runs : Runs walshBill := by
  intro cl mode
  exact solver mode cl false

theorem programs : Pair :=
  Pro9.B10.LineWalsh.programs runs

end
end Pro9.B10.Q64

end

open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Modulus
open Pro9.B10.LineWalsh Filter Asymptotics

/-- One fixed pair of programs for each task. The total bills include
order selection, the root and the solver at every positive length. -/
theorem Race.five_programs :
    (∃ order solve W, DFTProgram order solve W ∧ Bounds W ∧
      ∀ n : ℕ, 0<n → (run order n).val = batchWorkModulus n) ∧
    (∃ order solve W, ConvProgram order solve W ∧ Bounds W ∧
      ∀ n : ℕ, 0<n → (run order n).val = batchWorkModulus (2*n-1)) := by
  obtain ⟨⟨o,s,_,_,ok,b,r⟩,⟨u,v,_,_,ok',b',r'⟩⟩ := Pro9.B10.Q64.programs
  exact ⟨⟨o,s,_,ok,b,r⟩,⟨u,v,_,ok',b',r'⟩⟩

/-- The witnesses precede every saving and rate constant in Bounds. -/
theorem Race.five_uniform : ∃ order solve W, DFTProgram order solve W ∧ Bounds W ∧
    ∀ n : ℕ, 0<n → (run order n).val = batchWorkModulus n :=
  Race.five_programs.1

abbrev Race.Meets (r:ℕ→ℝ) := ∃ o s W, DFTProgram o s W ∧ (fun n=>(W n:ℝ)) =O[atTop] r
abbrev Race.Saving (s:ℝ) := Race.Meets (fun n:ℕ=>(n:ℝ)*Timing.logN n^(1-s))

theorem Race.five : Race.Meets Pro9.Rate.powerFive := by
  obtain ⟨o,f,W,p,b,_⟩ := Race.five_uniform
  exact ⟨o,f,W,p,b.1⟩

/-- All rates use exactly the witnesses chosen before the constants. -/
theorem Race.rate (C:ℝ) (hc:0<C) : Race.Meets (Pro9.Rate.score C) := by
  obtain ⟨o,f,W,p,b,_⟩ := Race.five_uniform
  exact ⟨o,f,W,p,b.2.1 C hc⟩

theorem OAI.PowerSaving.RouteB.routeB_all (s:ℝ) (hs:s<1/2) : Race.Saving s := by
  obtain ⟨o,f,W,p,b,_⟩ := Race.five_uniform
  exact ⟨o,f,W,p,b.2.2 s hs⟩

theorem Race.bound_base : Race.Saving (389848144653/100000000000000) :=
  OAI.PowerSaving.RouteB.routeB_all _ (by norm_num)

open OAI.PowerSaving.RAM.Bench

namespace Pro9.B10.LineWalsh
open Real
noncomputable section
set_option maxHeartbeats 850000
namespace Receipt
def logTwo (x:ℝ):=log x/log 2
def tower : ℕ→ℕ→ℝ
| 0,n=>n
| k+1,n=>logTwo (tower k n)
def Paid (W:ℕ→ℕ) (r:ℕ→ℝ) :=
 (fun n=>(W n:ℝ)) =O[atTop] (fun n:ℕ=>(n:ℝ)*√(tower 1 n)*tower 2 n*r n)
def stop (n:ℕ):=(tower 3 n)^(tower 4 n)
private structure Grid (n:ℕ) : Prop where
 j:(n.log2:ℝ)≤tower 1 n
 k:(n.log2.log2:ℝ)≤tower 2 n
 z:(n.log2.log2.log2:ℝ)≤tower 3 n
 v:(fourth n:ℝ)≤tower 4 n
 p:1≤tower 3 n
private theorem rise {k:ℕ} {x:ℝ} (p:0<k) (h:(k:ℝ)≤x) :
    (k.log2:ℝ)≤logTwo x:=by
 have z:(2:ℝ)^k.log2≤(k:ℝ):=by exact_mod_cast Nat.log2_self_le p.ne'
 have u:=Real.log_le_log (by positivity) (z.trans h)
 rw [Real.log_pow] at u
 exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr u
private theorem enough : ∀ᶠ n in atTop, Grid n:=by
 obtain ⟨B,h⟩:=ladder 1
 filter_upwards [eventually_ge_atTop B] with n hn
 have drop (k:ℕ) (h:0<k.log2):0<k:=Nat.pos_of_ne_zero (by rintro rfl; contradiction)
 have p:0<fourth n:=h hn
 have u:=drop _ p
 have v:=drop _ u
 have w:=drop _ v
 have j:(n.log2:ℝ)≤tower 1 n:=rise (drop _ w) le_rfl
 have k:(n.log2.log2:ℝ)≤tower 2 n:=rise w j
 have z:(n.log2.log2.log2:ℝ)≤tower 3 n:=rise v k
 have x:(fourth n:ℝ)≤tower 4 n:=rise u z
 exact ⟨j,k,z,x,le_trans (by exact_mod_cast u) z⟩
theorem ceiling {W:ℕ→ℕ} (f:Stop W) : Paid W stop:=by
 obtain ⟨B,T,h⟩:=f
 refine IsBigO.of_bound (Real.sqrt (B:ℝ)) ?_
 filter_upwards [eventually_ge_atTop T,enough] with n hn g
 have h1:=le_trans (Nat.cast_nonneg _) g.j
 have c:(W n:ℝ)^2≤(B:ℝ)*((n:ℝ)^2*n.log2*(n.log2.log2:ℝ)^2)*
     (n.log2.log2.log2:ℝ)^(2*fourth n):=by
   have d:=h n hn
   unfold weight at d
   exact_mod_cast d
 have b:(n.log2.log2.log2:ℝ)^(2*fourth n)≤(stop n)^2:=by
   unfold stop
   have p:0≤tower 3 n:=by linarith [g.p]
   apply le_trans (b:=(tower 3 n)^(2*fourth n))
   · exact pow_le_pow_left₀ (by positivity) g.z _
   rw [←Real.rpow_mul_natCast p,←Real.rpow_natCast]
   apply Real.rpow_le_rpow_of_exponent_le g.p
   push_cast
   linarith [g.v]
 have h2:0≤tower 2 n:=le_trans (Nat.cast_nonneg _) g.k
 have hs:0≤stop n:=Real.rpow_nonneg (le_trans zero_le_one g.p) _
 have ht:0≤(n:ℝ)*√(tower 1 n)*tower 2 n*stop n :=
   mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) h2) hs
 rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg ht]
 apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) ht)
 rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,mul_pow,mul_pow,Real.sq_sqrt h1]
 apply c.trans
 calc
   _ ≤ (B:ℝ)*((n:ℝ)^2*tower 1 n*(tower 2 n)^2)*(stop n)^2:=by
     have:=g.j
     have:=g.k
     gcongr
   _ = _:=by ring

end Receipt
open Receipt
def RealSeven (W:ℕ→ℕ):Prop:=Paid W stop
theorem realSeven {W:ℕ→ℕ} (h:Stop W) : RealSeven W:=ceiling h
end
end Pro9.B10.LineWalsh


set_option maxHeartbeats 900000 in
theorem Race.seven_pair :
    (∃ order solve W, DFTProgram order solve W ∧ Bounds W ∧ Sharp W ∧ Stop W ∧ RealSeven W ∧
      ∀ n : ℕ, 0<n → (run order n).val = batchWorkModulus n) ∧
    (∃ order solve W, ConvProgram order solve W ∧ Bounds W ∧ Sharp W ∧ Stop W ∧ RealSeven W ∧
      ∀ n : ℕ, 0<n → (run order n).val = batchWorkModulus (2*n-1)) := by
  obtain ⟨⟨o,s,a,b,h,e,r⟩,⟨p,t,c,d,g,i,l⟩⟩ := Pro9.B10.Q64.programs
  have x:∀n:ℕ,n ≤ id n ∧ id n≤2*n:=fun n=>⟨le_rfl,by change n≤2*n;omega⟩
  have y:∀n:ℕ,n≤convLen n ∧ convLen n≤2*n:=fun n=>by unfold convLen;omega
  have u:=sharp x a b
  have v:=sharp y c d
  have q:=stops x a b
  have w:=stops y c d
  exact ⟨⟨o,s,(method price).total a b id,h,e,u,q,realSeven q,r⟩,
    ⟨p,t,(method price).total c d convLen,g,i,v,w,realSeven w,l⟩⟩

namespace Pro9.B10.LineWalsh
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Timing Filter Asymptotics Real
noncomputable section
set_option maxHeartbeats 800000

private theorem subPower {W:ℕ→ℕ} (f:Stop W) (q:ℕ):
    ∃ B T:ℕ, ∀ n:ℕ, T≤n → W n^(2*q)≤B*(n^2*n.log2)^q*n.log2.log2^(2*q+1):=by
  obtain ⟨B,T,h⟩:=f
  obtain ⟨N,w⟩:=(ladder 1).and (ladder.lift (Q64.exponential (2*q) 2))
  refine ⟨B^q,N+T,?_⟩
  intro n hn
  obtain ⟨a,b⟩:=w (k:=n) (by omega)
  have z:n.log2.log2.log2≠0:=by
    intro e
    unfold fourth at a
    rw [e] at a
    contradiction
  have t:n.log2.log2≠0:=by intro e; apply z; rw [e];rfl
  let v:=fourth n
  have e:(v+1)*(2*v*q)≤n.log2.log2.log2:=by
    calc
      _ = 2*q*((v+1)*v):=by ring
      _ ≤ 2*q*(v+1)^2:=by rw [sq];gcongr;omega
      _ ≤ _:=b.trans (Nat.log2_self_le z)
  have y:n.log2.log2.log2^(2*v*q)≤n.log2.log2:=by
    apply le_trans (Nat.pow_le_pow_left (OAI.PowerSaving.Modulus.logAbove n.log2.log2.log2).le (2*v*q))
    rw [←Nat.pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by decide:0<2) e) (Nat.log2_self_le t)
  rw [Nat.pow_mul]
  apply le_trans (Nat.pow_le_pow_left (h n (by omega)) q)
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul]
  apply (Nat.mul_le_mul_left _ y).trans
  rw [weight,Nat.mul_pow,←Nat.pow_mul,Nat.pow_succ n.log2.log2 (2*q)]
  apply le_of_eq
  ring

def OnePlus (W:ℕ→ℕ) : Prop :=
  ∀ ε:ℝ, 0<ε → (fun n => (W n:ℝ)) =O[atTop]
    (fun n:ℕ => (n:ℝ)*√(logN n)*(logLogN n)^((1:ℝ)/1+ε))

theorem toOnePlus {W:ℕ→ℕ} (H:Stop W) : OnePlus W := by
  intro ε p
  obtain ⟨q,hq⟩:=exists_nat_gt ((1:ℝ)/(2*ε))
  have u:= (div_lt_iff₀ (show 0<2*ε by positivity)).mp hq
  have g:0<q:=by exact_mod_cast (lt_trans (show (0:ℝ)<1/(2*ε) by positivity) hq)
  have z:2*q≠0:=by omega
  obtain ⟨B,T,h⟩:=subPower H q
  let C:ℝ:=(B:ℝ)*2^q*2^(2*q+1)
  have cp:0≤C:=by unfold C;positivity
  refine IsBigO.of_bound (C+1) ?_
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (0:ℕ),
    logN_tendsto.eventually_ge_atTop 3,logLogN_tendsto.eventually_ge_atTop 3] with n hn hn0 hx hy
  have x:0<logN n:=by linarith
  have y:1≤logLogN n:=by linarith
  have ny:0<logLogN n:=by linarith
  have v:0<(n:ℝ):=by exact_mod_cast hn0
  have j:(n.log2:ℝ)≤2*logN n:=log2_cast v hx (by linarith)
  have k:(n.log2.log2:ℝ)≤2*logLogN n:=log2_cast x hy j
  have t:(W n:ℝ)^(2*q)≤B*((n:ℝ)^2*n.log2)^q*(n.log2.log2:ℝ)^(2*q+1):=by exact_mod_cast h n hn
  have A:C≤(C+1)^(2*q):=le_trans (by linarith) (le_self_pow₀ (by linarith) z)
  have Y:(logLogN n)^(2*q+1)≤((logLogN n)^((1:ℝ)/1+ε))^(2*q):=by
    rw [←Real.rpow_mul_natCast ny.le,←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le y
    push_cast
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by positivity)]
  apply le_of_pow_le_pow_left₀ z (by positivity)
  calc
    _ ≤ _ := t
    _ ≤ B*((n:ℝ)^2*(2*logN n))^q*(2*logLogN n)^(2*q+1):=by gcongr
    _ = C*((n:ℝ)*√(logN n))^(2*q)*(logLogN n)^(2*q+1):=by
      unfold C
      rw [pow_mul, mul_pow (n:ℝ), Real.sq_sqrt x.le, mul_pow 2, show (n:ℝ)^2*(2*logN n)=2*((n:ℝ)^2*logN n) by ring, mul_pow 2]
      ring
    _ ≤ _ := by rw [mul_pow (C+1),mul_pow (_*_) _ (2*q),←mul_assoc];gcongr
end
end Pro9.B10.LineWalsh

set_option maxHeartbeats 900000 in
theorem Race.one_pair :
    (∃ order solve W, DFTProgram order solve W ∧ Bounds W ∧ Sharp W ∧ Stop W ∧ RealSeven W ∧ OnePlus W ∧
      ∀ n : ℕ, 0<n → (run order n).val = batchWorkModulus n) ∧
    (∃ order solve W, ConvProgram order solve W ∧ Bounds W ∧ Sharp W ∧ Stop W ∧ RealSeven W ∧ OnePlus W ∧
      ∀ n : ℕ, 0<n → (run order n).val = batchWorkModulus (2*n-1)) := by
  obtain ⟨⟨o,s,a,h,e,u,q,z,r⟩,⟨p,t,c,g,i,v,l,m,d⟩⟩:=Race.seven_pair
  exact ⟨⟨o,s,a,h,e,u,q,z,toOnePlus q,r⟩,⟨p,t,c,g,i,v,l,m,toOnePlus l,d⟩⟩

open OAI.PowerSaving Filter Asymptotics

theorem Race.bound :
    ∃ order solve W, DFTProgram order solve W ∧
      ∀ e : ℝ, 0 < e →
        (fun n : ℕ => (W n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
            Real.log (Real.log (n : ℝ)) ^ ((1 : ℝ) / 1 + e)) := by
  obtain ⟨o,s,W,h,_,_,_,_,u,_⟩ := Race.one_pair.1
  exact ⟨o,s,W,h,u⟩
