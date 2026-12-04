# Erdős problem 352

Ziyang Qin’s proof shows that every measurable planar set of sufficiently large measure contains a triangle of signed area one. The Lean entry is `Solution.lean`, and the verified declaration is `Erdos352.erdos_352`. The imported signed-area definition is the canonical one from the pinned support library.

The source build used Lean `v4.34.0-rc2` and Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0`. The exact comparator and the independent Lean, Nanoda and Eink0rn kernels accepted the same proof digest. `provenance.json` and `verification.log` record the digest and results.

Use the supplied toolchain and Lake configuration with `lake build`. To inspect the proof axioms, run `lake env lean CheckAxioms.lean` after the build. The archived verification used a pinned module-by-module Lean build.

The proof source is Apache-2.0. The challenge statement is attributed to the Formal Conjectures Authors under CC BY 4.0 with its original file notice retained. [Original proof](https://github.com/humanfia/math/tree/439eca295b9a8da3349bdc804287835b93d629f2/erdos/erdos_352) · [Original formal statement](https://github.com/google-deepmind/formal-conjectures/blob/0b6738965b16912ab122e797599a77a14de630f2/FormalConjectures/ErdosProblems/352.lean#L33-L43)
