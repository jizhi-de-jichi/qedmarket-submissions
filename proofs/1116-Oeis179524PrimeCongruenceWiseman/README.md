# OEIS A179524 weighted prime congruence

Chris Wiseman’s proof verifies Zhi-Wei Sun’s fifth conjecture for every odd prime. The sum of `(20k + 17) a(k)` over `0 ≤ k < p` is congruent modulo `p²` to `p` times the sum of ten times the quadratic symbol of `-1` and seven. The exact Lean endpoint is `OeisA179524.conjecture5` in `Solution.lean`. [Upstream proof](https://github.com/wiseguy325/formal-conjectures/tree/4fa9b7b0003fb1b59ed5737f2bb9f8d4d94cb572/oeis_179524_conj5)

The upstream proof sources are byte-identical to their pinned Git blobs.
The Lake project uses Lean 4.34.0-rc2 and Mathlib `85e3a25`.
Exact comparison and all three local kernels accepted the same exported
proof. See `verification.log` and `provenance.json` for the receipt and hashes.

```sh
lake build Challenge Proof
lake env lean CheckAxioms.lean
```

See `NOTICE` and `LICENSES` for the Apache-2.0 proof license and the
pinned challenge’s attribution and statement license.
