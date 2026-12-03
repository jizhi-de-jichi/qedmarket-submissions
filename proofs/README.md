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
