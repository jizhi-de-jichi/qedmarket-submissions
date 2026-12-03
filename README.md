# Qedmarket proof ports

This index tracks Lean proof ports and individually reviewed leads. Problem numbers link to the public Qedmarket statements. The status describes the mathematical proof and its Lean port. Last updated 2026-12-03.

## Proofs in this repository

Each proof project lives in its own folder under `proofs/`. The [build index](proofs/README.md) lists the entry modules, pinned Lake environments, and upstream credits. The repository root still supports the original Lake build commands for Jörgens, Kakeya, Rupert superballs, the tetrahedral exponent, and WindFire.

| Problem | Proof project | Upstream source |
|---|---|---|
| [#128](https://qedmarket.com/problems/128) Erdős 727, variant k₂ | [Standalone port](proofs/128-Erdos727/) | [Left to Solve reduction](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7051) |
| [#255](https://qedmarket.com/problems/255) OEIS A079727, conjecture 1 | [Standalone port](proofs/255-Oeis79727/) | [Left to Solve proof](https://github.com/lefttosolve2/open-math-agents/pull/7091) |
| [#529](https://qedmarket.com/problems/529) OEIS A079727, conjecture 4 | [Standalone port](proofs/529-Oeis79727C4/) | [Left to Solve proof](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6929) |
| [#663](https://qedmarket.com/problems/663) Erdős 536 | [Standalone port](proofs/663-Erdos536/) | [Shouqiao Wang](https://github.com/ShouqiaoW/erdos/tree/b43def81f902a087cc0f27cd8a270986a84aa0f5/536/lean) |
| [#900](https://qedmarket.com/problems/900) Erdős 1221(i) | [Standalone port](proofs/900-Erdos1221/) | [Left to Solve proof](https://github.com/lefttosolve2/open-math-agents/pull/39166) |
| [#958](https://qedmarket.com/problems/958) Cookson Hills series | [Standalone port](proofs/958-CooksonHills/) | [OpenAI math](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent) |
| [#1338](https://qedmarket.com/problems/1338) Jörgens theorem for the Hessian permanent | [Standalone port](proofs/1338-JorgensPermanent/) | [Prove2Me proof](https://prove2.me/submissions/7a616ccc-be55-459b-ab3b-33cd373dcf0b) |
| [#1361](https://qedmarket.com/problems/1361) Erdős 18(a) | [Standalone port](proofs/1361-Erdos18a/) | [Left to Solve proof](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1135) |
| [#1363](https://qedmarket.com/problems/1363) Erdős 18(c) | [Standalone port](proofs/1363-Erdos18c/) | [Left to Solve proof](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1331) |
| [#1541](https://qedmarket.com/problems/1541) Sudoku resolution bounds | [Standalone port](proofs/1541-SudokuResolution/) | [Prove2Me proof](https://prove2.me/submissions/13f86e33-e6a0-41ba-9548-cdd16ce5d33b) |
| [#1545](https://qedmarket.com/problems/1545) Tetrahedral exponent | [Standalone port](proofs/1545-TetrahedraExponent/) | [Prove2Me proof](https://prove2.me/submissions/48c09e17-b4e8-4b56-90b6-6f9393815089) |
| [#1729](https://qedmarket.com/problems/1729) Rupert superballs | [Standalone port](proofs/1729-RupertSuperballs/) | [Prove2Me proof](https://prove2.me/submissions/ed6fbc9e-e43a-4dde-affa-cd9dc784a828) |
| [#1857](https://qedmarket.com/problems/1857) Erdős 1002 | [Standalone port](proofs/1857-Erdos1002/) | [Shouqiao Wang](https://github.com/ShouqiaoW/erdos/tree/b43def81f902a087cc0f27cd8a270986a84aa0f5/1002/lean) |
| [#1904](https://qedmarket.com/problems/1904) Kakeya | [Standalone port](proofs/1904-Kakeya/) | [OpenAI math](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MeasureTheory/Kakeya) |
| [#1924](https://qedmarket.com/problems/1924) Wind-driven fire confinement | [Standalone port](proofs/1924-WindFireConfinement/) | [Prove2Me proof](https://prove2.me/submissions/4c9217a5-a781-444a-98be-edcd050236a0) |
| [#1989](https://qedmarket.com/problems/1989) Catalytic reaction–diffusion | [Standalone port](proofs/1989-CatalyticReactionDiffusion/) | [Prove2Me proof](https://prove2.me/submissions/c17de694-89d8-438c-9e64-b93445c1aede) |
| [#2013](https://qedmarket.com/problems/2013) Heat equation with a cosine reaction | [Standalone port](proofs/2013-HeatCosine/) | [Prove2Me proof](https://prove2.me/submissions/3dd368be-9ac5-4896-b009-e127d5a8cec1) |
| [#2061](https://qedmarket.com/problems/2061) Brennan spectrum bound | [Standalone port](proofs/2061-Brennan/) | [OpenAI math](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/IntegralMeans) |

## Locally verified ports awaiting reuse clearance

These ports matched the exact statement or its negation and passed the kernel checks. Publication of the proof code depends on a redistribution grant covering the original proof and its dependencies.

| Problem | Local result | Upstream source |
|---|---|---|
| [#229](https://qedmarket.com/problems/229), [#588](https://qedmarket.com/problems/588) OEIS A190969, conjectures 1 and 2 | Proofs | [Epoch AI proof artifact reused in the Left to Solve ports](https://github.com/epoch-research/LeanOpenProblems-results/blob/cbb7cb657f24157d9ebb7640ec50bd35bad78ad8/runs/oeis-open-lite-gpt6astra-37ly1phzfwj2ech4/oeis_a190969_conjecture_0/Submission/Spec.lean) |
| [#813](https://qedmarket.com/problems/813) Erdős 12(iii) | Proof | [Authors’ repository and notice](https://github.com/JENW1N/erdos12-proof/blob/f959d3865c3a604cfdc2a925a29a1b66f2ad6477/NOTICE.md) |
| [#830](https://qedmarket.com/problems/830) Erdős 944, [#986](https://qedmarket.com/problems/986) Erdős 272 | Proofs | [Kohlmeyer and Kruer formalizations](https://github.com/JENW1N/complete-math-solutions/blob/caa0b07847cc94a071215de82036be4b5805ee0c/accepted/PROVENANCE.json) |
| [#896](https://qedmarket.com/problems/896) Erdős 1068 | Refutation | [Authors’ repository and notice](https://github.com/Ghuffy1/erdos1068-jsp-submission/blob/77b2ad088652305b96ae794a0fa29dbecad05fdf/THIRD_PARTY_NOTICES.md) |
| [#1362](https://qedmarket.com/problems/1362) Erdős 18(b), [#1490](https://qedmarket.com/problems/1490) Green 15 | Proofs | [Kohlmeyer and Kruer formalizations](https://github.com/JENW1N/complete-math-solutions/tree/caa0b07847cc94a071215de82036be4b5805ee0c/proofs) |
| [#1386](https://qedmarket.com/problems/1386) Erdős 790 | Proof | [Korsky’s result, formalized by Kohlmeyer and Kruer](https://github.com/JENW1N/erdos790-lean/tree/ca7ef62267bb255b709fb4b67caa7d8db4d9f248) |
| [#1562](https://qedmarket.com/problems/1562) Erdős 156 | Proof | [Authors’ repository and notice](https://github.com/JENW1N/erdos-156-proof/blob/6fb06cf00cc128ec2336d135eba3cf5a883765bf/lean/NOTICE) |
| [#1786](https://qedmarket.com/problems/1786) Erdős 653 | Proof | [gus, Conjectures.io](https://conjectures.io/results/257ce6dd-e3e5-4169-9d7e-2811092977ca/solution) |

## Other locally verified ports

| Problem | Status |
|---|---|
| [#814](https://qedmarket.com/problems/814), [#901](https://qedmarket.com/problems/901) Erdős 1221(ii) and (iii) | Both exact statements matched and all three kernel checks passed. The proofs build on the Apache-2.0 [part (i) port](proofs/900-Erdos1221/). |
| [#1261](https://qedmarket.com/problems/1261), [#1858](https://qedmarket.com/problems/1858) Erdős 1132(i) and (ii) | Both exact statements matched and all three kernel checks passed. [CC BY 4.0 proof archive](https://zenodo.org/records/22646508) |

## Ports and proof checks in progress

| Problem | Status |
|---|---|
| [#749](https://qedmarket.com/problems/749) Erdős 81 | Exact match, Lean and Nanoda passed. Eink0rn replay in progress. [Left to Solve PR](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6654) |
| [#938](https://qedmarket.com/problems/938) Green 24 | Source port and Lean build in progress. |
| [#1160](https://qedmarket.com/problems/1160) Erdős 1062(ii) | Exact match, Lean and Nanoda passed. Eink0rn replay and source reuse audit are open. |
| [#1255](https://qedmarket.com/problems/1255) Erdős 1057 | Port segmented into build checkpoints. Final theorem replay remains pending. |
| [#1727](https://qedmarket.com/problems/1727) Hodge certificate, four plus two | Exact match, Lean and Nanoda passed. Eink0rn replay awaits a lower-memory run. [Sextics source](https://github.com/hodge-computer/sextics) |

## Scouted leads

| Problem | Current assessment |
|---|---|
| [#344](https://qedmarket.com/problems/344) OEIS A248123, [#1118](https://qedmarket.com/problems/1118) OEIS A179537 conjecture 2 | Left to Solve reports matching identifiers. Statement, dependency, and license reviews are pending. [A248123 PR](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/3530) · [A179537 PR](https://github.com/lefttosolve2/open-math-agents/pull/9208) |
| [#1164](https://qedmarket.com/problems/1164) Erdős 143(ii) | Left to Solve reports a refutation. Check the witness against the exact summability statement. [Reported proof](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/4915) |
| [#1996](https://qedmarket.com/problems/1996) Burgers with degenerate critical dissipation | Prove2Me reports a disproof. Exact negative port pending. |
| [#402](https://qedmarket.com/problems/402) Ryser’s conjecture, [#1676](https://qedmarket.com/problems/1676) Erdős 859 | Leads awaiting exact statement and source comparison. |
| [#1768](https://qedmarket.com/problems/1768) Erdős 114 | Large upstream Lean project on a newer toolchain. Port deferred pending scope and reuse review. |
| [#1717](https://qedmarket.com/problems/1717), [#1718](https://qedmarket.com/problems/1718) Serre multiplicity | Relevant paper. Exact matching Lean proof unconfirmed. The prime-quotient variant also needs a specialization. [OpenAI paper](https://github.com/openai/math/blob/main/preprints/Positivity-of-Serres-Intersection-Multiplicity-September-23-2026/paper.pdf) |
| [#1877](https://qedmarket.com/problems/1877), [#1882](https://qedmarket.com/problems/1882) De Giorgi | Relevant dimension-eight result. A matching complete Lean proof is unconfirmed, and the all-dimensions-up-to-eight formulation needs a separate bridge. [OpenAI paper](https://github.com/openai/math/blob/main/preprints/De-Giorgis-conjecture-in-dimension-eight-September-26-2026/article.pdf) |
| [#1207](https://qedmarket.com/problems/1207), [#1870](https://qedmarket.com/problems/1870) Hilbert–Smith | Relevant paper. The group-action hypotheses and the p-adic reduction need exact comparison. [OpenAI paper](https://github.com/openai/math/blob/main/preprints/The-Hilbert-Smith-conjecture-in-every-finite-dimension-September-23-2026/paper.pdf) |
| [#1625](https://qedmarket.com/problems/1625) Small Cohen–Macaulay modules | The existing Lean artifact constructs the candidate ring. The theorem excluding small modules still needs formalization. [Lean scope](https://github.com/openai/math/blob/main/lean/docs/195.md) |
| [#725](https://qedmarket.com/problems/725) Smale’s ninth problem | The available Lean development uses rational RAM. The target needs a real BSS program. [Lean scope](https://github.com/openai/math/blob/main/lean/docs/380.md) |

### Related results with a statement mismatch

- [#127](https://qedmarket.com/problems/127) Erdős 727 asks for every `k ≥ 2`. The verified #128 port covers `k = 2`.
- [#1199](https://qedmarket.com/problems/1199) Erdős 939 requires positive summands. The reviewed witness uses zero.
- [#744](https://qedmarket.com/problems/744) Erdős 567 asks for an off-diagonal Ramsey bound. The scouted hypercube result is diagonal.
- [#1313](https://qedmarket.com/problems/1313) Eisenbud–Green–Harris ranges over arbitrary fields. The scouted result is in characteristic zero.
- [#647](https://qedmarket.com/problems/647) asks for a language of star height at least two. The scouted uniform upper bound is three.
- [#1618](https://qedmarket.com/problems/1618) Artin asks for positive relative density among primes. The scouted lower bound has smaller order.
- [#1760](https://qedmarket.com/problems/1760) Erdős 1042 quantifies universally. The related result is existential.
- [#1941](https://qedmarket.com/problems/1941) fixes an explicit parameter. The scouted entropy result applies to sufficiently large parameters.
- [#2075](https://qedmarket.com/problems/2075) asks for a sharp limit-cycle formula. The scouted result supplies a finite upper bound.
- [#1891](https://qedmarket.com/problems/1891), [#1892](https://qedmarket.com/problems/1892), [#1893](https://qedmarket.com/problems/1893) rank distribution targets use families or rank notions that require further bridges from the scouted analytic-rank result.

A broader comparison against the [Left to Solve listing](https://lefttosolve.com/solved/known) yielded 130 identifier overlaps on 2026-12-03. The tables above track individually examined problems. An exact Lean statement comparison, closure of the proof dependencies, kernel replays, and a reuse audit are recorded separately.
