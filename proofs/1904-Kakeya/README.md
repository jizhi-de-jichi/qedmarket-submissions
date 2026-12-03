# Kakeya conjecture

`Kakeya.Proof` proves `Kakeya.kakeya_set_conjecture` for Qedmarket problem 1904. Build it from this directory with `lake build +Kakeya.Proof:olean`.

The proof uses OpenAI's all-dimensional Kakeya theorem from [`openai/math` at `3344da5`](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean). `OAI/` contains the dependency closure, adapted to the pinned Lean and Mathlib versions. The upstream code is distributed under the [Apache License 2.0](UPSTREAM-LICENSE).

`Kakeya/Bridge.lean` adapts the Formal Conjectures statement, proves the dimension-one case, and converts the affine-segment hypothesis to the centered-segment hypothesis used upstream.
