# Erdős Problem 1002 local proof port

The challenge is Qedmarket problem #1857 and target `Erdos1002.erdos_1002`. The proof at `ErdosProblems/Erdos1002/QedmarketProof.lean` applies the explicit Cauchy limit to the challenge’s existential formulation. The proof closure contains 286 locally compiled Lean modules.

The port uses Lean 4.34.0-rc2 and the pinned dependency revisions in `lake-manifest.json`. The upstream formalization is Shouqiao Wang’s proof at commit `b43def81f902a087cc0f27cd8a270986a84aa0f5`, using the corresponding MIT-licensed latest port at commit `8822f7ddef30fadbd92e1c6ab4ed897af356af5e`. See `LICENSE.WANG` for the upstream license. The pinned challenge statement and its Apache-2.0 notice are preserved in the challenge directory and wrapper.

- [Wang’s proof](https://github.com/ShouqiaoW/erdos/tree/b43def81f902a087cc0f27cd8a270986a84aa0f5/1002/lean)
- [Pinned upstream port](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1002)
- [Pinned challenge](https://github.com/theproofnetwork/open-problems/blob/860a535dad62fcdaca841e3b8f33547f078b70ea/FormalConjectures/ErdosProblems/Erdos1002.lean)

The exact statement comparator accepted the export. Lean’s axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The standalone Lean kernel, Nanoda, and Eink0rn accepted the same proof export.
