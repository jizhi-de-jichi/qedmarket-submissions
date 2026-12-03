# Plane is not three-colourable, Qedmarket #2085

This independently written Lean proof formalizes the Moser spindle: two unit-edge rhombi share a vertex, their opposite tips are unit distance apart, and a three-colouring forces those tips to share the common vertex’s colour. The chosen coordinates rotate one rhombus through an angle with cosine `5/6` and sine `√11/6`; Lean checks all eleven unit distances exactly and derives the finite colouring contradiction.

Mathematical source: Leo Moser and William Moser, [*Solution to Problem 10*](https://doi.org/10.1017/S0008439500025753), *Canadian Mathematical Bulletin* 4 (1961), 187–189. This Lean derivation was written independently from the mathematical construction and uses Mathlib; no third-party Lean proof was copied or translated. The exact market statement is from [PlaneNotThreeColorable.lean](https://github.com/benedict-armstrong/qedmarket-subproblems/blob/fd0423fb3204983ec4f4bd982b1bb0100688f319/Subproblems/PlaneNotThreeColorable.lean). This project includes the workspace’s Apache-2.0 license.

Lean 4.34.0-rc2 and Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0` passed exact statement comparison and independent Lean, Nanoda, and Eink0rn replays. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`.
