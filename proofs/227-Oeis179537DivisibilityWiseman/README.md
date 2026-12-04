# OEIS A179537 divisibility conjecture

Chris Wiseman’s Lean proof verifies Zhi-Wei Sun’s third conjecture for
OEIS A179537. For every positive integer `n`, the weighted alternating
sum through index `n - 1` is divisible by `n`. The exact endpoint is
`OeisA179537.conjecture3` in `Solution.lean`. [Upstream proof](https://github.com/wiseguy325/formal-conjectures/tree/4fa9b7b0003fb1b59ed5737f2bb9f8d4d94cb572/oeis_179537_conj3) · [Palomar record](https://data.palomar-registry.org/entries/PALOMAR-2026-12-04-000039-v1.json)

The published proof sources are byte-identical to the pinned upstream
files. The Lake project pins Lean 4.34.0-rc2 and Mathlib `85e3a25`.
The local comparator matched the pinned challenge, and standalone Lean,
Nanoda and Eink0rn accepted the same exported proof. The receipt and
source hashes are in `verification.log` and `provenance.json`.

```sh
lake build Challenge Proof
lake env lean CheckAxioms.lean
```

The proof uses Apache-2.0. The pinned challenge statement and text use
CC BY-SA 4.0, with the original file notice and authors preserved.
See `NOTICE` and `LICENSES` for attribution and license texts.
