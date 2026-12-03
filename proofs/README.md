# Lean proof ports

Each directory is a separate project with its own pinned Lean and Mathlib versions. From the project directory, run `lake build +MODULE:olean`, replacing `MODULE` with the entry module in the table.

| Qedmarket problem | Project | Lean entry module | Upstream proof |
|---|---|---|---|
| #128 | [Erdős 727, variant k₂](128-Erdos727/) | `Erdos727.Proof` | [Left to Solve PRs](128-Erdos727/README.md) |
| #255 | [OEIS A079727, conjecture 1](255-Oeis79727/) | `Oeis79727.Proof` | [@draonbioetl, PR #7091](https://github.com/lefttosolve2/open-math-agents/pull/7091) |
| #529 | [OEIS A079727, conjecture 4](529-Oeis79727C4/) | `Oeis79727.Proof` | [@eliayousf, PR #6929](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6929) |
| #663 | [Erdős 536](663-Erdos536/) | `Erdos536.QedmarketProof` | [Shouqiao Wang and dependencies](663-Erdos536/README.md) |
| #900 | [Erdős 1221(i)](900-Erdos1221/) | `ErdosProblems.Erdos1221.QedmarketProof` | [@ptc-prover-bot, PR #39166](https://github.com/lefttosolve2/open-math-agents/pull/39166) |
| #958 | [Cookson Hills series](958-CooksonHills/) | `CooksonHills.Proof` | [OpenAI](958-CooksonHills/CooksonHills/README.md) |
| #1338 | [Jörgens theorem for the Hessian permanent](1338-JorgensPermanent/) | `JorgensPermanent.Proof` | Prove2Me |
| #1361 | [Erdős 18(a)](1361-Erdos18a/) | `Erdos18b.Proof` | [Left to Solve and van Doorn/Price](1361-Erdos18a/README.md) |
| #1363 | [Erdős 18(c)](1363-Erdos18c/) | `Erdos18b.Proof` | [@DarkWingMcQuack and earlier work](1363-Erdos18c/README.md) |
| #1541 | [Sudoku resolution bounds](1541-SudokuResolution/) | `SudokuResolutionProof` | [Gonçalo Perdigão](1541-SudokuResolution/provenance.json) |
| #1545 | [Tetrahedral exponent](1545-TetrahedraExponent/) | `TetrahedraExponent.Proof` | Prove2Me |
| #1729 | [Rupert superballs](1729-RupertSuperballs/) | `RupertSuperballs.Proof` | Prove2Me |
| #1857 | [Erdős 1002](1857-Erdos1002/) | `ErdosProblems.Erdos1002.QedmarketProof` | [Shouqiao Wang](1857-Erdos1002/PORT-NOTES.md) |
| #1904 | [Kakeya](1904-Kakeya/) | `Kakeya.Proof` | [OpenAI](1904-Kakeya/README.md) |
| #1924 | [Wind-driven fire confinement](1924-WindFireConfinement/) | `WindFireConfinement.Proof` | [Gonçalo Perdigão](https://prove2.me/submissions/4c9217a5-a781-444a-98be-edcd050236a0) |
| #1989 | [Catalytic reaction–diffusion](1989-CatalyticReactionDiffusion/) | `CatalyticReactionDiffusionProof` | [shivm and FormallyCorrect](1989-CatalyticReactionDiffusion/provenance.json) |
| #2013 | [Heat equation with a cosine reaction](2013-HeatCosine/) | `HeatCosineProof` | [FormallyCorrect](2013-HeatCosine/provenance.json) |
| #2061 | [Brennan spectrum bound](2061-Brennan/) | `Brennan.Proof` | [OpenAI](2061-Brennan/Brennan/README.md) |
| #126 | [Erdős Problem 700 (ii)](126-Erdos700ii/) | `Erdos700.Proof` | [Left to Solve; Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos700.erdos_700.parts.ii.lean) |
| #132 | [Conjecture 1.35(c)](132-Kourovka135c/) | `Kourovka135cProof` | [Yohann Bearzi · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-29-000108-v1.json) |
| #229 | [Linear recurrence $a(n) = 5a(n-1) - 8a(n-2)$ with $a(0)=0, a(1)=1$ (conjecture_1)](229-Oeis190969Apache/) | `Solution` | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/oeis-190969-conjecture-1) |
| #250 | [Tripling until the seed's digits reappear](250-Oeis331631/) | `Oeis331631.Proof` | [Left to Solve; Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA331631.conjecture.lean) |
| #344 | [Least $m > 0$ coprime to $n$ such that $mn \mid C(m+n)$](344-Oeis248123/) | `Oeis248123Proof` | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/oeis-248123) |
| #516 | [Central binomial sum $a(n) = \sum_{k=0}^n (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$ (conjecture3)](516-Oeis179524/) | `Oeis179524Conjecture3Proof` | [Mira Leung · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-12-03-000040-v1.json) |
| #619 | [Denominators of coefficients in Stirling's expansion for $\log(\Gamma(z))$](619-Oeis46969/) | `Oeis46969.Proof` | [Left to Solve; Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA46969.conjecture1.lean) |
| #708 | [Monochromatic quantum graphs (inherited vertex colorings) (eqSystem12_no_solution_d3)](1315-KrennGu/) | `KrennGuCorollaries` | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) |
| #709 | [Monochromatic quantum graphs (inherited vertex colorings) (eqSystem16_no_solution_d3)](1315-KrennGu/) | `KrennGuCorollaries` | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) |
| #734 | [Erdős Problem 252 (variant k_ge_five)](1568-734-Erdos252/) | `Erdos252Proof` | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/erdos-252) |
| #781 | [Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d6)](1315-KrennGu/) | `KrennGuCorollaries` | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) |
| #860 | [Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d7)](1315-KrennGu/) | `KrennGuCorollaries` | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) |
| #953 | [Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d3)](1315-KrennGu/) | `KrennGuCorollaries` | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) |
| #1025 | [Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d3_real)](1315-KrennGu/) | `KrennGuCorollaries` | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) |
| #1026 | [Monochromatic quantum graphs (inherited vertex colorings) (eqSystem_no_solution_ge6_ge3_real)](1315-KrennGu/) | `KrennGuCorollaries` | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) |
| #1136 | [Monochromatic quantum graphs (inherited vertex colorings) (eqSystem14_no_solution_d3)](1315-KrennGu/) | `KrennGuCorollaries` | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) |
| #1163 | [Erdős Problem 1101 (ii)](1163-Erdos1101ii/) | `Erdos1101.Proof` | [Left to Solve; Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1101.erdos_1101.parts.ii.lean) |
| #1281 | [Erdős Problem 675 (ii)](1281-Erdos675ii/) | `Erdos675.Proof` | [Left to Solve; Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos675.erdos_675.parts.ii.lean) |
| #1285 | [Erdős Problem 820 (variant two_pow_upper)](1285-Erdos820TwoPowUpper/) | `Erdos820TwoPowUpperProof` | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/erdos-820-two-pow-upper) |
| #1294 | [Ben Green's Open Problem 88](1294-Green88/) | `Green88Proof` | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/green-88) |
| #1314 | [Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d5)](1315-KrennGu/) | `KrennGuCorollaries` | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) |
| #1315 | [Monochromatic quantum graphs (inherited vertex colorings) (eqSystem_no_solution_ge6_ge3)](1315-KrennGu/) | `KrennGuCorollaries` | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) |
| #1386 | [Erdős Problem 790 (variant near_linear)](1386-Erdos790Apache/) | `Erdos790ApacheProof` | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/erdos-790) |
| #1419 | [Monochromatic quantum graphs (inherited vertex colorings) (eqSystem8_no_solution_d3_real)](1315-KrennGu/) | `KrennGuCorollaries` | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) |
| #1490 | [Green's Open Problem 15](1490-Green15Apache/) | `Green15ApacheProof` | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/green-15) |
| #1520 | [Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d4)](1315-KrennGu/) | `KrennGuCorollaries` | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) |
| #1568 | [Erdős Problem 252](1568-734-Erdos252/) | `Erdos252Proof` | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/erdos-252) |
| #1589 | [Erdős Problem 852 (i)](1589-Erdos852i/) | `Erdos852.Proof` | [Left to Solve; Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos852.erdos_852.parts.i.lean) |
| #1601 | [Ben Green's Open Problem 84 (variant ultraflat_mod)](1601-Green84Ultraflat/) | `Green84Proof` | [Mira Leung · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-12-03-000058-v1.json) |
| #1624 | [Refactorable Numbers (zelinsky_refactorable_progression_conjecture)](1624-ZelinskyRefactorable/) | `ZelinskyRefactorableProof` | [Chris Wiseman · Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/a4dee2ef3bf6174966e2042b3b2ad94c50b073c9/FormalConjectures/Wikipedia/RefactorableNumber.lean) |
| #1703 | [Monochromatic quantum graphs (inherited vertex colorings) (eqSystem8_no_solution_d3)](1315-KrennGu/) | `KrennGuCorollaries` | [Rishi Rajasekaran · Palomar](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000065-v1.json) |
| #1787 | [Erdős Problem 654](1787-1788-Erdos654/) | `Erdos654Proof` | [Cinna Davis team · MIT](https://github.com/1337isnot1337/solved-conjectures/blob/6c60e9c24f24989d73080a6a7ca15f3d82edcd9a/lean/Conjectures/ErdosPinnedDistanceTheorem.lean) |
| #1788 | [Erdős Problem 654 (variant general_position)](1787-1788-Erdos654/) | `Erdos654Proof` | [Cinna Davis team · MIT](https://github.com/1337isnot1337/solved-conjectures/blob/6c60e9c24f24989d73080a6a7ca15f3d82edcd9a/lean/Conjectures/ErdosPinnedDistanceTheorem.lean) |
| #1812 | [Ben Green's Open Problem 55](1812-Green55/) | `Green55Proof` | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/green-55) |
| #1883 | [Lennon–Pittel conjecture on random stable matchings](1883-LennonPittel/) | `LennonPittelProof` | [Bo Cowgill · Palomar v3](https://data.palomar-registry.org/entries/PALOMAR-2026-11-07-000001-v3.json) |
| #2085 | [Hadwiger–Nelson: the plane needs at least 4 colours](2085-PlaneNotThreeColorable/) | `Plane2085.Proof` | [Independent Moser-spindle formalization](https://doi.org/10.1017/S0008439500025753) |
| #2089 | [2^n is not an irrationality sequence (Kovač–Tao 2024), formalized](2089-Erdos264i/) | `Erdos264.Proof` | [Left to Solve; Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos264.erdos_264.parts.i.lean) |
| #839 | [Ben Green's Open Problem 93](839-Green93/) | `Green93.Proof` | [Constantin Kogler 0BSD; Left to Solve Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green93.green_93.lean) |
| #912 | [Erdős Problem 354](912-Erdos354PartII/) | `ExactSolution` | [Kenta Kitamura · Apache-2.0](https://github.com/KitaKen1/erdos-354-part-ii/tree/5536b1874d734cfaac522a379722b8cd828dd343) |
| #1098 | [Erdős Problem 802](1098-Erdos802/) | `Erdos802.Proof` | [OpenAI and AItoBit; Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos802.erdos_802.lean) |
| #2027 | [The Balister–Győri–Schelp conjecture](2027-BalisterGyoriSchelpApache/) | `BalisterGyoriSchelpProof` | [Mira Leung · Apache-2.0](https://github.com/miraleung/formal-conjectures-proofs/tree/ca03d51ec0af68b8ceda4194cdbc1da38684d73a/balister-gyori-schelp) |
| #790 | [Written on the Wall II - Conjecture 84](790-Wowii84Palomar/) | `Solution` | [Yixing Zhang · Palomar](https://github.com/ProblemHunter/wowii84-lean/tree/722b098bafb5371c1e7c7f23b3f7f9d8a7fb22aa) |
| #830 | [Erdős Problem 944](830-Erdos944MiraApache/) | `Solution` | [Mira Leung · Apache-2.0 affirmative proof](https://github.com/miraleung/formal-conjectures-proofs/tree/8408bf583121c0af9081233c56d573ab5d8e6ca0/erdos-944) |
| #1562 | [Erdős Problem 156](1562-Erdos156MiraApache/) | `Solution` | [Mira Leung · Apache-2.0 affirmative proof](https://github.com/miraleung/formal-conjectures-proofs/tree/8408bf583121c0af9081233c56d573ab5d8e6ca0/erdos-156) |
| #1774 | [Erdős Problem 173](1774-Erdos173Plasma/) | `Solution` | [Plasma AI (Jacob Parish) · Apache-2.0 Palomar proof](https://data.palomar-registry.org/entries/PALOMAR-2026-10-19-000008-v1.json) |
