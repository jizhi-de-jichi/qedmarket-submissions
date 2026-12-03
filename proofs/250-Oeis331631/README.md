# OEIS A331631, Qedmarket #250

The proof constructs the tripling sequence and shows it enumerates every positive integer exactly once. It is adapted from [Left to Solve’s proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA331631.conjecture.lean), credited to rleshner, [PR 851](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/851). The source is Git blob `3dc3fd3e3a1d5c26cb2b82f362a73db5936ee71a`, retrieved 2026-12-03. Left to Solve licenses Lean files under Apache-2.0; the license is included. Market definitions are adapted from the Formal Conjectures Authors’ Apache-2.0 source.

Lean 4.34.0-rc2 and Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0` passed exact statement comparison and independent Lean, Nanoda, and Eink0rn replays. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`.
