# A rational elliptic curve of rank at least 32

`Proof.lean` proves the exact `EllipticCurveRank.RatEllipticCurve.exists_rank_ge_thirtytwo` statement using the curve and points found by Noam Elkies, Zev Klagsbrun and Samuel Li. The finite certificate checks the rational points, a 32-by-32 descent matrix and its inverse, and a witness modulo 7 for trivial rational 2-torsion. Michael Stoll’s Mordell–Weil theorem provides finite generation of the ambient group.

The local verification built the source directly, one module at a time. The standalone Lake configuration uses the same pins in `lean-toolchain` and `lake-manifest.json`. Build the proof using `lake build Rank32`, then inspect its axioms using `lake env lean CheckAxioms.lean`. `lake build ExactChallenge` builds the original research-statement file separately.

The strict comparator and standard Lean, Nanoda and Eink0rn accepted the same proof export. See `verification.log` for the export digest and timings. The verified source and the archived files have the same Lean code. Three adapted source files add only dated change-notice comments. `source-provenance.json` records both hashes.

See `NOTICE` and `LICENSES` for author credit and the individual source licenses.
