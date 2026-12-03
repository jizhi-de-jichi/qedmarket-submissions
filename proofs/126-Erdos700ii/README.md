# Erdős 700(ii), Qedmarket #126

This port proves that infinitely many composite `n` satisfy `n < f n ^ 2`, for the market definition of `f`.

The proof formalizes Adam Tresmontant’s elementary prime-triple argument. It is adapted from [Left to Solve’s proof file](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos700.erdos_700.parts.ii.lean), whose Git blob SHA-1 is `bf0983608b3680b0ce5cdcd6fb38b31503c4e9bb` (retrieved 2026-12-03). The upstream file credits implicitall’s PRs 1393 and 1422, following the reduction in PR 1069, and Marcus Buffett’s PRs 1285 and 1261. Left to Solve credits implicitall and ivillar for the reduction. [Problem and original argument](https://www.erdosproblemaday.com/day/700-tresmontant-elementary-proof-of-b-checked). The Left to Solve repository licenses Lean files under Apache-2.0; its license is included here. The market definitions are adapted from the Formal Conjectures Authors’ Apache-2.0 source.

The proof was built with Lean 4.34.0-rc2 and Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0`. The exact market statement comparison and independent Lean, Nanoda, and Eink0rn replays all passed. The theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.
