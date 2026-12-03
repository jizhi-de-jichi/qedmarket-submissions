# Erdős Problem 1221(i) local proof port

This port targets Qedmarket problem #900 and theorem `Erdos1221.erdos_1221.parts.i`. The theorem says that for each real `K`, eventually `r + K < Λᵣ`, with the bound embedded into the extended nonnegative reals. The source and challenge use the same increasing-order circular spans and fractional-part injectivity assumption.

The proof is the 3,468-line proof attributed to `@ptc-prover-bot` in Open Math Agents PR #39166, at head commit `35b61cabf629049544d415d950829eec9afaf2e7` and Git blob `8af2346be5d93ef1a2c1f4bcf412d31c7c42a673`. The proof’s credit and its attribution to Korsky, *A Resolution of the de Bruijn–Erdős Consecutive-Gap Problem* (CC BY 4.0), are retained in the source. The upstream project and PR fork identify the Apache 2.0 license, included with the solution. The pinned challenge statement and its copyright notice are preserved.

The solution includes the challenge definitions required by the target and spells out the target proposition at the intermediate theorem and final wrapper. The pinned local toolchain is Lean 4.34.0-rc2 with matching Mathlib and Open Problems support from the manifest.

- [Upstream proof PR](https://github.com/lefttosolve2/open-math-agents/pull/39166)
- [Pinned proof Git blob](https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/8af2346be5d93ef1a2c1f4bcf412d31c7c42a673)
- [Korsky’s paper](https://arxiv.org/abs/2609.07196)
- [Pinned challenge](https://github.com/theproofnetwork/open-problems/blob/860a535dad62fcdaca841e3b8f33547f078b70ea/FormalConjectures/ErdosProblems/Erdos1221.lean)

## Verification

The exact statement comparator accepted the proof. Lean’s axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The standalone Lean kernel, Nanoda, and Eink0rn accepted the same `271,818,879`-byte proof export.
