# OEIS A046969, Qedmarket #619

The proof shows that for prime `p > 3` with `2p - 1` also prime, the denominator of the relevant Stirling-series coefficient divided by 12 is prime. It is adapted from [Left to Solve’s proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA46969.conjecture1.lean), credited to JamesSlash, [PR 553](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/553). The source is Git blob `d28c144ed266b815a0bd2c53815e788c8447bba6`, retrieved 2026-12-03. Left to Solve licenses Lean files under Apache-2.0; the license is included. Market definitions are adapted from the Formal Conjectures Authors’ Apache-2.0 source.

Lean 4.34.0-rc2 and Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0` passed exact statement comparison and independent Lean, Nanoda, and Eink0rn replays. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`.
