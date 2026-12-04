# Qedmarket proof ports

This index tracks Lean proof ports and individually reviewed leads. Problem numbers link to the public Qedmarket statements. The status describes the mathematical proof and its Lean port. Last updated 2026-12-03.

The [market review](market-review/README.md) lists the evidence by deadline and links to the verified and candidate CSVs.

## Proofs in this repository

Each proof project lives in its own folder under `proofs/`. The [build index](proofs/README.md) lists the entry modules, pinned Lake environments, and upstream credits. The repository root still supports the original Lake build commands for Jörgens, Kakeya, Rupert superballs, the tetrahedral exponent, and WindFire.

Accepted means Qedmarket resolved a deadline YES with a proof. Submitted means a proof is currently queued.

| Problem | Proof project | Upstream source | Qedmarket |
|---|---|---|---|
| [#128](https://qedmarket.com/problems/128) Erdős 727, variant k₂ | [Standalone port](proofs/128-Erdos727/) | [Left to Solve reduction](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7051) | — |
| [#255](https://qedmarket.com/problems/255) OEIS A079727, conjecture 1 | [Standalone port](proofs/255-Oeis79727/) | [Left to Solve proof](https://github.com/lefttosolve2/open-math-agents/pull/7091) | — |
| [#529](https://qedmarket.com/problems/529) OEIS A079727, conjecture 4 | [Standalone port](proofs/529-Oeis79727C4/) | [Left to Solve proof](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6929) | Accepted |
| [#663](https://qedmarket.com/problems/663) Erdős 536 | [Standalone port](proofs/663-Erdos536/) | [Shouqiao Wang](https://github.com/ShouqiaoW/erdos/tree/b43def81f902a087cc0f27cd8a270986a84aa0f5/536/lean) | — |
| [#900](https://qedmarket.com/problems/900) Erdős 1221(i) | [Standalone port](proofs/900-Erdos1221/) | [Left to Solve proof](https://github.com/lefttosolve2/open-math-agents/pull/39166) | — |
| [#958](https://qedmarket.com/problems/958) Cookson Hills series | [Standalone port](proofs/958-CooksonHills/) | [OpenAI math](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent) | — |
| [#1338](https://qedmarket.com/problems/1338) Jörgens theorem for the Hessian permanent | [Standalone port](proofs/1338-JorgensPermanent/) | [Prove2Me proof](https://prove2.me/submissions/7a616ccc-be55-459b-ab3b-33cd373dcf0b) | Accepted |
| [#1361](https://qedmarket.com/problems/1361) Erdős 18(a) | [Standalone port](proofs/1361-Erdos18a/) | [Left to Solve proof](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1135) | — |
| [#1363](https://qedmarket.com/problems/1363) Erdős 18(c) | [Standalone port](proofs/1363-Erdos18c/) | [Left to Solve proof](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1331) | — |
| [#1541](https://qedmarket.com/problems/1541) Sudoku resolution bounds | [Standalone port](proofs/1541-SudokuResolution/) | [Prove2Me proof](https://prove2.me/submissions/13f86e33-e6a0-41ba-9548-cdd16ce5d33b) | Accepted |
| [#1545](https://qedmarket.com/problems/1545) Tetrahedral exponent | [Standalone port](proofs/1545-TetrahedraExponent/) | [Prove2Me proof](https://prove2.me/submissions/48c09e17-b4e8-4b56-90b6-6f9393815089) | Accepted |
| [#1729](https://qedmarket.com/problems/1729) Rupert superballs | [Standalone port](proofs/1729-RupertSuperballs/) | [Prove2Me proof](https://prove2.me/submissions/ed6fbc9e-e43a-4dde-affa-cd9dc784a828) | Accepted |
| [#1857](https://qedmarket.com/problems/1857) Erdős 1002 | [Standalone port](proofs/1857-Erdos1002/) | [Shouqiao Wang](https://github.com/ShouqiaoW/erdos/tree/b43def81f902a087cc0f27cd8a270986a84aa0f5/1002/lean) | Accepted |
| [#1904](https://qedmarket.com/problems/1904) Kakeya | [Standalone port](proofs/1904-Kakeya/) | [OpenAI math](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MeasureTheory/Kakeya) | Submitted · queued |
| [#1924](https://qedmarket.com/problems/1924) Wind-driven fire confinement | [Standalone port](proofs/1924-WindFireConfinement/) | [Prove2Me proof](https://prove2.me/submissions/4c9217a5-a781-444a-98be-edcd050236a0) | Accepted |
| [#1989](https://qedmarket.com/problems/1989) Catalytic reaction–diffusion | [Standalone port](proofs/1989-CatalyticReactionDiffusion/) | [Prove2Me proof](https://prove2.me/submissions/c17de694-89d8-438c-9e64-b93445c1aede) | Accepted |
| [#2013](https://qedmarket.com/problems/2013) Heat equation with a cosine reaction | [Standalone port](proofs/2013-HeatCosine/) | [Prove2Me proof](https://prove2.me/submissions/3dd368be-9ac5-4896-b009-e127d5a8cec1) | Accepted |
| [#2061](https://qedmarket.com/problems/2061) Brennan spectrum bound | [Standalone port](proofs/2061-Brennan/) | [OpenAI math](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/IntegralMeans) | Accepted |
| [#126](https://qedmarket.com/problems/126) Erdős Problem 700 (ii) | [Standalone port](proofs/126-Erdos700ii/) | [Left to Solve; Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos700.erdos_700.parts.ii.lean) | — |
| [#132](https://qedmarket.com/problems/132) Conjecture 1.35(c) | [Standalone port](proofs/132-Kourovka135c/) | [Yohann Bearzi · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-29-000108-v1.json) | — |
| [#229](https://qedmarket.com/problems/229) Linear recurrence $a(n) = 5a(n-1) - 8a(n-2)$ with $a(0)=0, a(1)=1$ (conjecture_1) | [Standalone port](proofs/229-Oeis190969Apache/) | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/oeis-190969-conjecture-1) | — |
| [#250](https://qedmarket.com/problems/250) Tripling until the seed's digits reappear | [Standalone port](proofs/250-Oeis331631/) | [Left to Solve; Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA331631.conjecture.lean) | — |
| [#344](https://qedmarket.com/problems/344) Least $m > 0$ coprime to $n$ such that $mn \mid C(m+n)$ | [Standalone port](proofs/344-Oeis248123/) | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/oeis-248123) | — |
| [#516](https://qedmarket.com/problems/516) Central binomial sum $a(n) = \sum_{k=0}^n (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$ (conjecture3) | [Standalone port](proofs/516-Oeis179524/) | [Mira Leung · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-12-03-000040-v1.json) | — |
| [#619](https://qedmarket.com/problems/619) Denominators of coefficients in Stirling's expansion for $\log(\Gamma(z))$ | [Standalone port](proofs/619-Oeis46969/) | [Left to Solve; Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA46969.conjecture1.lean) | — |
| [#708](https://qedmarket.com/problems/708) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem12_no_solution_d3) | [Standalone port](proofs/1315-KrennGu/) | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) | — |
| [#709](https://qedmarket.com/problems/709) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem16_no_solution_d3) | [Standalone port](proofs/1315-KrennGu/) | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) | — |
| [#734](https://qedmarket.com/problems/734) Erdős Problem 252 (variant k_ge_five) | [Standalone port](proofs/1568-734-Erdos252/) | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/erdos-252) | — |
| [#781](https://qedmarket.com/problems/781) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d6) | [Standalone port](proofs/1315-KrennGu/) | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) | — |
| [#860](https://qedmarket.com/problems/860) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d7) | [Standalone port](proofs/1315-KrennGu/) | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) | — |
| [#953](https://qedmarket.com/problems/953) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d3) | [Standalone port](proofs/1315-KrennGu/) | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) | — |
| [#1025](https://qedmarket.com/problems/1025) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d3_real) | [Standalone port](proofs/1315-KrennGu/) | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) | — |
| [#1026](https://qedmarket.com/problems/1026) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem_no_solution_ge6_ge3_real) | [Standalone port](proofs/1315-KrennGu/) | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) | — |
| [#1136](https://qedmarket.com/problems/1136) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem14_no_solution_d3) | [Standalone port](proofs/1315-KrennGu/) | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) | — |
| [#1163](https://qedmarket.com/problems/1163) Erdős Problem 1101 (ii) | [Standalone port](proofs/1163-Erdos1101ii/) | [Left to Solve; Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1101.erdos_1101.parts.ii.lean) | — |
| [#1281](https://qedmarket.com/problems/1281) Erdős Problem 675 (ii) | [Standalone port](proofs/1281-Erdos675ii/) | [Left to Solve; Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos675.erdos_675.parts.ii.lean) | — |
| [#1285](https://qedmarket.com/problems/1285) Erdős Problem 820 (variant two_pow_upper) | [Standalone port](proofs/1285-Erdos820TwoPowUpper/) | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/erdos-820-two-pow-upper) | — |
| [#1294](https://qedmarket.com/problems/1294) Ben Green's Open Problem 88 | [Standalone port](proofs/1294-Green88/) | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/green-88) | — |
| [#1314](https://qedmarket.com/problems/1314) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d5) | [Standalone port](proofs/1315-KrennGu/) | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) | — |
| [#1315](https://qedmarket.com/problems/1315) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem_no_solution_ge6_ge3) | [Standalone port](proofs/1315-KrennGu/) | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) | — |
| [#1386](https://qedmarket.com/problems/1386) Erdős Problem 790 (variant near_linear) | [Standalone port](proofs/1386-Erdos790Apache/) | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/erdos-790) | — |
| [#1419](https://qedmarket.com/problems/1419) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem8_no_solution_d3_real) | [Standalone port](proofs/1315-KrennGu/) | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) | — |
| [#1490](https://qedmarket.com/problems/1490) Green's Open Problem 15 | [Standalone port](proofs/1490-Green15Apache/) | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/green-15) | — |
| [#1520](https://qedmarket.com/problems/1520) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d4) | [Standalone port](proofs/1315-KrennGu/) | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) | — |
| [#1568](https://qedmarket.com/problems/1568) Erdős Problem 252 | [Standalone port](proofs/1568-734-Erdos252/) | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/erdos-252) | — |
| [#1589](https://qedmarket.com/problems/1589) Erdős Problem 852 (i) | [Standalone port](proofs/1589-Erdos852i/) | [Left to Solve; Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos852.erdos_852.parts.i.lean) | — |
| [#1601](https://qedmarket.com/problems/1601) Ben Green's Open Problem 84 (variant ultraflat_mod) | [Standalone port](proofs/1601-Green84Ultraflat/) | [Mira Leung · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-12-03-000058-v1.json) | — |
| [#1624](https://qedmarket.com/problems/1624) Refactorable Numbers (zelinsky_refactorable_progression_conjecture) | [Standalone port](proofs/1624-ZelinskyRefactorable/) | [Chris Wiseman · Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/a4dee2ef3bf6174966e2042b3b2ad94c50b073c9/FormalConjectures/Wikipedia/RefactorableNumber.lean) | — |
| [#1703](https://qedmarket.com/problems/1703) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem8_no_solution_d3) | [Standalone port](proofs/1315-KrennGu/) | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) | — |
| [#1787](https://qedmarket.com/problems/1787) Erdős Problem 654 | [Standalone port](proofs/1787-1788-Erdos654/) | [Cinna Davis team · MIT](https://github.com/1337isnot1337/solved-conjectures/blob/6c60e9c24f24989d73080a6a7ca15f3d82edcd9a/lean/Conjectures/ErdosPinnedDistanceTheorem.lean) | — |
| [#1788](https://qedmarket.com/problems/1788) Erdős Problem 654 (variant general_position) | [Standalone port](proofs/1787-1788-Erdos654/) | [Cinna Davis team · MIT](https://github.com/1337isnot1337/solved-conjectures/blob/6c60e9c24f24989d73080a6a7ca15f3d82edcd9a/lean/Conjectures/ErdosPinnedDistanceTheorem.lean) | — |
| [#1812](https://qedmarket.com/problems/1812) Ben Green's Open Problem 55 | [Standalone port](proofs/1812-Green55/) | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/green-55) | — |
| [#1883](https://qedmarket.com/problems/1883) Lennon–Pittel conjecture on random stable matchings | [Standalone port](proofs/1883-LennonPittel/) | [Bo Cowgill · Palomar v3](https://data.palomar-registry.org/entries/PALOMAR-2026-11-07-000001-v3.json) | — |
| [#2085](https://qedmarket.com/problems/2085) Hadwiger–Nelson: the plane needs at least 4 colours | [Standalone port](proofs/2085-PlaneNotThreeColorable/) | [Independent Moser-spindle formalization](https://doi.org/10.1017/S0008439500025753) | — |
| [#2089](https://qedmarket.com/problems/2089) 2^n is not an irrationality sequence (Kovač–Tao 2024), formalized | [Standalone port](proofs/2089-Erdos264i/) | [Left to Solve; Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos264.erdos_264.parts.i.lean) | — |
| [#839](https://qedmarket.com/problems/839) Ben Green's Open Problem 93 | [Standalone port](proofs/839-Green93/) | [Constantin Kogler 0BSD; Left to Solve Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green93.green_93.lean) | — |
| [#912](https://qedmarket.com/problems/912) Erdős Problem 354 | [Standalone port](proofs/912-Erdos354PartII/) | [Kenta Kitamura · Apache-2.0](https://github.com/KitaKen1/erdos-354-part-ii/tree/5536b1874d734cfaac522a379722b8cd828dd343) | — |
| [#1098](https://qedmarket.com/problems/1098) Erdős Problem 802 | [Standalone port](proofs/1098-Erdos802/) | [OpenAI and AItoBit; Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos802.erdos_802.lean) | — |
| [#2027](https://qedmarket.com/problems/2027) The Balister–Győri–Schelp conjecture | [Standalone port](proofs/2027-BalisterGyoriSchelpApache/) | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/balister-gyori-schelp) | — |
| [#790](https://qedmarket.com/problems/790) Written on the Wall II - Conjecture 84 | [Standalone port](proofs/790-Wowii84Palomar/) | [Yixing Zhang · Palomar](https://github.com/ProblemHunter/wowii84-lean/tree/722b098bafb5371c1e7c7f23b3f7f9d8a7fb22aa) | — |
| [#830](https://qedmarket.com/problems/830) Erdős Problem 944 | [Standalone port](proofs/830-Erdos944MiraApache/) | [Mira Leung · Apache-2.0 affirmative proof](https://github.com/miraleung/formal-conjectures-proofs/tree/8408bf583121c0af9081233c56d573ab5d8e6ca0/erdos-944) | — |
| [#1562](https://qedmarket.com/problems/1562) Erdős Problem 156 | [Standalone port](proofs/1562-Erdos156MiraApache/) | [Mira Leung · Apache-2.0 affirmative proof](https://github.com/miraleung/formal-conjectures-proofs/tree/8408bf583121c0af9081233c56d573ab5d8e6ca0/erdos-156) | — |
| [#1774](https://qedmarket.com/problems/1774) Erdős Problem 173 | [Standalone port](proofs/1774-Erdos173Plasma/) | [Plasma AI (Jacob Parish) · Apache-2.0 Palomar proof](https://data.palomar-registry.org/entries/PALOMAR-2026-10-19-000008-v1.json) | — |
| [#810](https://qedmarket.com/problems/810) Erdős Problem 111 | [Standalone port](proofs/810-Erdos111Plasma/) | [Plasma AI (Jacob Parish) · Apache-2.0 Palomar proof](https://github.com/plasma-ai/erdos-111/tree/de72caf0e388c729697b6813f4ea90bfe1617c7b) | — |
| [#1312](https://qedmarket.com/problems/1312) Open Quantum Problem 23: SIC-POVMs (sicPOVMs) | [Standalone port](proofs/1312-SICOzolsRankOne/) | [Māris Ozols · Apache-2.0 SIC proof and twelve pinned targets](https://github.com/marozols/SIC-existence/tree/91e3a438beb8dd4f580fd56195479981f0db49bd) | — |
| [#1410](https://qedmarket.com/problems/1410) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_56) | [Standalone port](proofs/1312-SICOzolsRankOne/) | [Māris Ozols · Apache-2.0 SIC proof and twelve pinned targets](https://github.com/marozols/SIC-existence/tree/91e3a438beb8dd4f580fd56195479981f0db49bd) | — |
| [#1411](https://qedmarket.com/problems/1411) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_58) | [Standalone port](proofs/1312-SICOzolsRankOne/) | [Māris Ozols · Apache-2.0 SIC proof and twelve pinned targets](https://github.com/marozols/SIC-existence/tree/91e3a438beb8dd4f580fd56195479981f0db49bd) | — |
| [#1412](https://qedmarket.com/problems/1412) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_64) | [Standalone port](proofs/1312-SICOzolsRankOne/) | [Māris Ozols · Apache-2.0 SIC proof and twelve pinned targets](https://github.com/marozols/SIC-existence/tree/91e3a438beb8dd4f580fd56195479981f0db49bd) | — |
| [#1413](https://qedmarket.com/problems/1413) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_69) | [Standalone port](proofs/1312-SICOzolsRankOne/) | [Māris Ozols · Apache-2.0 SIC proof and twelve pinned targets](https://github.com/marozols/SIC-existence/tree/91e3a438beb8dd4f580fd56195479981f0db49bd) | — |
| [#1414](https://qedmarket.com/problems/1414) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_70) | [Standalone port](proofs/1312-SICOzolsRankOne/) | [Māris Ozols · Apache-2.0 SIC proof and twelve pinned targets](https://github.com/marozols/SIC-existence/tree/91e3a438beb8dd4f580fd56195479981f0db49bd) | — |
| [#1415](https://qedmarket.com/problems/1415) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_72) | [Standalone port](proofs/1312-SICOzolsRankOne/) | [Māris Ozols · Apache-2.0 SIC proof and twelve pinned targets](https://github.com/marozols/SIC-existence/tree/91e3a438beb8dd4f580fd56195479981f0db49bd) | — |
| [#1416](https://qedmarket.com/problems/1416) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_75) | [Standalone port](proofs/1312-SICOzolsRankOne/) | [Māris Ozols · Apache-2.0 SIC proof and twelve pinned targets](https://github.com/marozols/SIC-existence/tree/91e3a438beb8dd4f580fd56195479981f0db49bd) | — |
| [#1611](https://qedmarket.com/problems/1611) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_59) | [Standalone port](proofs/1312-SICOzolsRankOne/) | [Māris Ozols · Apache-2.0 SIC proof and twelve pinned targets](https://github.com/marozols/SIC-existence/tree/91e3a438beb8dd4f580fd56195479981f0db49bd) | — |
| [#1612](https://qedmarket.com/problems/1612) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_60) | [Standalone port](proofs/1312-SICOzolsRankOne/) | [Māris Ozols · Apache-2.0 SIC proof and twelve pinned targets](https://github.com/marozols/SIC-existence/tree/91e3a438beb8dd4f580fd56195479981f0db49bd) | — |
| [#1613](https://qedmarket.com/problems/1613) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_68) | [Standalone port](proofs/1312-SICOzolsRankOne/) | [Māris Ozols · Apache-2.0 SIC proof and twelve pinned targets](https://github.com/marozols/SIC-existence/tree/91e3a438beb8dd4f580fd56195479981f0db49bd) | — |
| [#1701](https://qedmarket.com/problems/1701) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_71) | [Standalone port](proofs/1312-SICOzolsRankOne/) | [Māris Ozols · Apache-2.0 SIC proof and twelve pinned targets](https://github.com/marozols/SIC-existence/tree/91e3a438beb8dd4f580fd56195479981f0db49bd) | — |
| [#1898](https://qedmarket.com/problems/1898) Some conjectures about ranks of elliptic curves over ℚ (exists_rank_ge_thirtytwo) | [Standalone port](proofs/1898-EllipticRank32/) | [Elkies, Klagsbrun and Li · standalone GPL-3.0-only package](https://elliptic-rank.icarm.cloud/curve/6782) | — |
| [#1862](https://qedmarket.com/problems/1862) Erdős Problem 352 | [Standalone port](proofs/1862-Erdos352Qin/) | [Ziyang Qin · Apache-2.0 signed-area proof](https://github.com/humanfia/math/tree/439eca295b9a8da3349bdc804287835b93d629f2/erdos/erdos_352) | — |
| [#227](https://qedmarket.com/problems/227) Central binomial sum $a(n) = \sum_{k=0}^n \binom{n}{k}^2 \binom{n-k}{k}^2 (-16)^k$ (conjecture3) | [Standalone port](proofs/227-Oeis179537DivisibilityWiseman/) | [Chris Wiseman · Apache-2.0 A179537 divisibility proof](https://data.palomar-registry.org/entries/PALOMAR-2026-12-04-000039-v1.json) | — |
| [#517](https://qedmarket.com/problems/517) Central binomial sum $a(n) = \sum_{k=0}^n (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$ (conjecture4) | [Standalone port](proofs/517-Oeis179524WeightedDivisibilityWiseman/) | [Chris Wiseman · Apache-2.0 A179524 divisibility proof](https://data.palomar-registry.org/entries/PALOMAR-2026-12-04-000037-v1.json) | — |
| [#1116](https://qedmarket.com/problems/1116) Central binomial sum $a(n) = \sum_{k=0}^n (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$ (conjecture5) | [Standalone port](proofs/1116-Oeis179524PrimeCongruenceWiseman/) | [Chris Wiseman · Apache-2.0 A179524 prime congruence](https://github.com/wiseguy325/formal-conjectures/tree/4fa9b7b0003fb1b59ed5737f2bb9f8d4d94cb572/oeis_179524_conj5) | — |
| [#857](https://qedmarket.com/problems/857) VCₙ dimension of convex sets in ℝⁿ, ℝⁿ⁺¹, ℝⁿ⁺² (exists_exponential_bound_hasAddVCNDimAtMost_n_of_convex_rn_add_one) | [Standalone port](proofs/857-1132-VCDimConvexWiseman/) | [Chris Wiseman · Apache-2.0 convex additive VC dimension](https://github.com/wiseguy325/formal-conjectures/blob/728dbc95d968365071ff97746781e02d4e5a5537/FormalConjecturesForMathlib/Combinatorics/Additive/VCDimConvex.lean) | — |
| [#1132](https://qedmarket.com/problems/1132) VCₙ dimension of convex sets in ℝⁿ, ℝⁿ⁺¹, ℝⁿ⁺² (hasAddVCNDimAtMost_n_two_of_convex_rn_add_one) | [Standalone port](proofs/857-1132-VCDimConvexWiseman/) | [Chris Wiseman · Apache-2.0 convex additive VC dimension](https://github.com/wiseguy325/formal-conjectures/blob/728dbc95d968365071ff97746781e02d4e5a5537/FormalConjecturesForMathlib/Combinatorics/Additive/VCDimConvex.lean) | — |

## Locally verified ports awaiting reuse clearance

These ports matched the exact statement or its negation and passed the kernel checks. Publication of the proof code depends on a redistribution grant covering the original proof and its dependencies.

| Problem | Local result | Upstream source |
|---|---|---|
| [#229](https://qedmarket.com/problems/229), [#588](https://qedmarket.com/problems/588) OEIS A190969, conjectures 1 and 2 | Proofs | [Epoch AI proof artifact reused in the Left to Solve ports](https://github.com/epoch-research/LeanOpenProblems-results/blob/cbb7cb657f24157d9ebb7640ec50bd35bad78ad8/runs/oeis-open-lite-gpt6astra-37ly1phzfwj2ech4/oeis_a190969_conjecture_0/Submission/Spec.lean) |
| [#813](https://qedmarket.com/problems/813) Erdős 12(iii) | Proof | [Authors’ repository and notice](https://github.com/JENW1N/erdos12-proof/blob/f959d3865c3a604cfdc2a925a29a1b66f2ad6477/NOTICE.md) |
| [#830](https://qedmarket.com/problems/830) Erdős 944, [#986](https://qedmarket.com/problems/986) Erdős 272 | Proofs | [Kohlmeyer and Kruer formalizations](https://github.com/JENW1N/complete-math-solutions/blob/caa0b07847cc94a071215de82036be4b5805ee0c/accepted/PROVENANCE.json) |
| [#1362](https://qedmarket.com/problems/1362) Erdős 18(b) | Proof | [Kohlmeyer and Kruer formalizations](https://github.com/JENW1N/complete-math-solutions/tree/caa0b07847cc94a071215de82036be4b5805ee0c/proofs) |
| [#1562](https://qedmarket.com/problems/1562) Erdős 156 | Proof | [Authors’ repository and notice](https://github.com/JENW1N/erdos-156-proof/blob/6fb06cf00cc128ec2336d135eba3cf5a883765bf/lean/NOTICE) |
| [#1786](https://qedmarket.com/problems/1786) Erdős 653 | Proof | [gus, Conjectures.io](https://conjectures.io/results/257ce6dd-e3e5-4169-9d7e-2811092977ca/solution) |
| [#1255](https://qedmarket.com/problems/1255) Erdős 1057 | Proof | Conjectures.io source. The upstream notice preserves third-party terms and leaves reuse rights for the original proof unconfirmed. |

## Other locally verified ports

| Problem | Status |
|---|---|
| [#749](https://qedmarket.com/problems/749) Erdős 81 | The exact statement matched and all three kernel checks passed. [Left to Solve PR](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6654) |
| [#814](https://qedmarket.com/problems/814), [#901](https://qedmarket.com/problems/901) Erdős 1221(ii) and (iii) | Both exact statements matched and all three kernel checks passed. The proofs build on the Apache-2.0 [part (i) port](proofs/900-Erdos1221/). |
| [#1261](https://qedmarket.com/problems/1261), [#1858](https://qedmarket.com/problems/1858) Erdős 1132(i) and (ii) | Both exact statements matched and all three kernel checks passed. [CC BY 4.0 proof archive](https://zenodo.org/records/22646508) |

## Ports and proof checks in progress

| Problem | Status |
|---|---|
| [#938](https://qedmarket.com/problems/938) Green 24 | Source port and Lean build in progress. |
| [#1160](https://qedmarket.com/problems/1160) Erdős 1062(ii) | Exact match, Lean and Nanoda passed. Eink0rn replay and source reuse audit are open. |
| [#1727](https://qedmarket.com/problems/1727) Hodge certificate, four plus two | Exact match, Lean and Nanoda passed. Eink0rn replay awaits a lower-memory run. [Sextics source](https://github.com/hodge-computer/sextics) |

## Refutations

A refutation establishes that a statement is false, for example by finding a counterexample. Here it applies to the specific Lean statement for each problem number.

### Verified locally

| Problem | Formal target | Status |
|---|---|---|
| [#896](https://qedmarket.com/problems/896) Erdős 1068 | `Erdos1068.erdos_1068` | The negation matched the exact target and passed the Lean, Nanoda, and Eink0rn checks. Reuse rights are unconfirmed. |

### Reported by Left to Solve

These reports still need independent comparison and verification against the Qedmarket targets. The 2026-12-03 listing supplied 46 entries. A later source check adds #1719, whose current Lean file declares a refutation.

<details>
<summary>Show reported refutations</summary>

| Problem | Formal target |
|---|---|
| [#123](https://qedmarket.com/problems/123) Erdős Problem 676 | `Erdos676.erdos_676` |
| [#139](https://qedmarket.com/problems/139) Number of ways to express $n$ as sum of square, pentagonal, and hexagonal numbers (conjecture5) | `OeisA160324.conjecture5` |
| [#261](https://qedmarket.com/problems/261) Conjectures around homogeneous topological spaces (monolithicSpace_exists_nhds_generated_countable) | `Homogeneous.monolithicSpace_exists_nhds_generated_countable` |
| [#443](https://qedmarket.com/problems/443) Number of integers $0 < k < n$ such that $(k + 1)^{\phi(n - k)} + k$ is prime (conjecture_4) | `OeisA234360.conjecture_4` |
| [#471](https://qedmarket.com/problems/471) Köthe conjecture | `Koethe.KotheConjecture` |
| [#472](https://qedmarket.com/problems/472) Köthe conjecture (variant le_KotherRadical) | `Koethe.KotherConjecture.variants.le_KotherRadical` |
| [#524](https://qedmarket.com/problems/524) Refining Lagrange's four-square theorem with $(5x^2 + 7y^2 + 9z^2)yz$ a square (conjecture_3) | `OeisA261876.conjecture_3` |
| [#556](https://qedmarket.com/problems/556) Erdős Problem 1111 | `Erdos1111.erdos_1111` |
| [#564](https://qedmarket.com/problems/564) Erdős Problem 282 (variant graham) | `Erdos282.erdos_282.variants.graham` |
| [#652](https://qedmarket.com/problems/652) Erdős Problem 1075 | `Erdos1075.erdos_1075` |
| [#719](https://qedmarket.com/problems/719) The Petersen colouring conjecture (Jaeger 1988) | `PetersenColoringConjecture.petersen_coloring_conjecture` |
| [#741](https://qedmarket.com/problems/741) Erdős Problem 488 | `Erdos488.erdos_488` |
| [#789](https://qedmarket.com/problems/789) Written on the Wall II - Conjecture 72 | `WrittenOnTheWallII.GraphConjecture72.conjecture72` |
| [#826](https://qedmarket.com/problems/826) Erdős Problem 786 (i) | `Erdos786.erdos_786.parts.i` |
| [#834](https://qedmarket.com/problems/834) Green's Open Problem 39 (variant_101) | `Green39.green_39.variant_101` |
| [#895](https://qedmarket.com/problems/895) Erdős Problem 1032 | `Erdos1032.erdos_1032` |
| [#897](https://qedmarket.com/problems/897) Erdős Problem 1145 | `Erdos1145.erdos_1145` |
| [#930](https://qedmarket.com/problems/930) Erdős Problem 70 (variant omega_one) | `Erdos70.erdos_70.variants.omega_one` |
| [#931](https://qedmarket.com/problems/931) Erdős Problem 786 (ii) | `Erdos786.erdos_786.parts.ii` |
| [#1000](https://qedmarket.com/problems/1000) Erdős Problem 917 (variant three_dvd) | `Erdos917.erdos_917.variants.three_dvd` |
| [#1012](https://qedmarket.com/problems/1012) Numbers $n$ such that the perfect deficiency of $n$ is $\le 10$. | `OeisA108864.conjecture` |
| [#1081](https://qedmarket.com/problems/1081) Erdős Problem 32 (variant log_bound) | `Erdos32.erdos_32.variants.log_bound` |
| [#1164](https://qedmarket.com/problems/1164) Erdős Problem 143 (ii) | `Erdos143.erdos_143.parts.ii` |
| [#1182](https://qedmarket.com/problems/1182) Erdős Problem 624 | `Erdos624.erdos_624` |
| [#1277](https://qedmarket.com/problems/1277) Erdős Problem 597 | `Erdos597.erdos_597` |
| [#1296](https://qedmarket.com/problems/1296) Numbers $n$ such that $\phi(n) = \phi(n + \phi(n))$ | `OeisA108569.conjecture` |
| [#1322](https://qedmarket.com/problems/1322) Köthe conjecture (variant two_by_two_matrix) | `Koethe.KotherConjecture.variants.two_by_two_matrix` |
| [#1323](https://qedmarket.com/problems/1323) Köthe conjecture (variant matrixOver_KotherRadical) | `Koethe.KotherConjecture.variants.matrixOver_KotherRadical` |
| [#1373](https://qedmarket.com/problems/1373) Erdős Problem 510 | `Erdos510.erdos_510` |
| [#1375](https://qedmarket.com/problems/1375) Erdős Problem 566 | `Erdos566.erdos_566` |
| [#1428](https://qedmarket.com/problems/1428) Mean value problem | `MeanValueProblem.mean_value_problem` |
| [#1461](https://qedmarket.com/problems/1461) Erdős Problem 269 (variant rational) | `Erdos269.erdos_269.variants.rational` |
| [#1505](https://qedmarket.com/problems/1505) Triangular matchstick numbers in the class of prime numbers | `OeisA105720.conjecture` |
| [#1507](https://qedmarket.com/problems/1507) Difference between first odd semiprime $> 2^n$ and $2^n$ (conjecture2) | `OeisA114137.conjecture2` |
| [#1529](https://qedmarket.com/problems/1529) Köthe conjecture (variant general_matrix) | `Koethe.KotherConjecture.variants.general_matrix` |
| [#1579](https://qedmarket.com/problems/1579) Erdős Problem 573 | `Erdos573.erdos_573` |
| [#1653](https://qedmarket.com/problems/1653) The first Atiyah--Sutcliffe conjecture | `AtiyahSutcliffe.conjecture_one` |
| [#1662](https://qedmarket.com/problems/1662) Erdős Problem 174 (variant leader_russell_walters) | `Erdos174.erdos_174.variants.leader_russell_walters` |
| [#1699](https://qedmarket.com/problems/1699) Number of integers $0 < k < n$ such that $(k + 1)^{\phi(n - k)} + k$ is prime (conjecture_1) | `OeisA234360.conjecture_1` |
| [#1719](https://qedmarket.com/problems/1719) Wichmann’s sparse ruler conjecture | `SparseRuler.wichmann_conjecture` |
| [#1775](https://qedmarket.com/problems/1775) Erdős Problem 174 (variant graham) | `Erdos174.erdos_174.variants.graham` |
| [#1801](https://qedmarket.com/problems/1801) Erdős Problem 790 (iii) | `Erdos790.erdos_790.parts.iii` |
| [#1816](https://qedmarket.com/problems/1816) Mathoverflow 235893 | `Mathoverflow235893.mathoverflow_235893` |
| [#1866](https://qedmarket.com/problems/1866) Erdős Problem 995 | `Erdos995.erdos_995` |
| [#1867](https://qedmarket.com/problems/1867) Erdős Problem 996 | `Erdos996.erdos_996` |
| [#1868](https://qedmarket.com/problems/1868) Ben Green's Open Problem 77 | `Green77.green_77` |
| [#1975](https://qedmarket.com/problems/1975) Fuglede's conjecture in dimensions 1 and 2 (variant dim_2) | `Fuglede.FugledeConjecture.variants.dim_2` |

</details>

### Reported by Prove2Me

These three reports still need exact Lean porting and verification.

| Problem | Formal target |
|---|---|
| [#1838](https://qedmarket.com/problems/1838) KdV with a cosine coefficient | `OpenProblems.QEDE108.claim` |
| [#1839](https://qedmarket.com/problems/1839) Liouville theorem for Lane–Emden with a shifted nonlinearity | `OpenProblems.QEDE109.claim` |
| [#1996](https://qedmarket.com/problems/1996) Burgers with degenerate critical dissipation | `OpenProblems.QEDE013.claim` |

## Scouted leads

| Problem | Current assessment |
|---|---|
| [#344](https://qedmarket.com/problems/344) OEIS A248123, [#1118](https://qedmarket.com/problems/1118) OEIS A179537 conjecture 2 | Left to Solve reports matching identifiers. Statement, dependency, and license reviews are pending. [A248123 PR](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/3530) · [A179537 PR](https://github.com/lefttosolve2/open-math-agents/pull/9208) |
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
