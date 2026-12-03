# Bounded Brennan spectrum

`Brennan.Proof` proves `BrennanConjecture.brennan_universalSpectrumBounded`. Build from the repository root with `lake build +Brennan.Proof:olean`.

The upper bound uses the uniform inverse-square integral-means estimate from [OpenAI's Lean development](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/IntegralMeans), adapted to the pinned toolchain. The bounded-image lower bound is proved using the normalized univalent quadratic `z - z²/2`. The vendored OpenAI sources retain their [Apache 2.0 license](UPSTREAM-LICENSE).
