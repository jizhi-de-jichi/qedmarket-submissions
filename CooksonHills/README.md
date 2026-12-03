# Cookson Hills series

`CooksonHills.Proof` proves `FlintCooksonHills.cookson_hills_series_converges`. Build it with `lake build +CooksonHills.Proof:olean`.

The proof uses the Flint Hills summability theorem from [OpenAI's Lean development](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent). The sine double-angle identity bounds each Cookson term by 32 times the corresponding even Flint term. The vendored OpenAI sources retain their [Apache 2.0 license](UPSTREAM-LICENSE).
