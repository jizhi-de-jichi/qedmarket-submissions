# Additive VC dimension of convex sets

Chris Wiseman’s proof establishes a uniform additive VC bound of 3 for convex sets in dimension n + 1 and the resulting exponential bound with base 3. The proof gives the stronger bound 2 when n ≥ 2. [Upstream proof](https://github.com/wiseguy325/formal-conjectures/blob/728dbc95d968365071ff97746781e02d4e5a5537/FormalConjecturesForMathlib/Combinatorics/Additive/VCDimConvex.lean)

Adapted module paths and wrapper sources are recorded in `NOTICE` and `provenance.json`.
The Lake project uses Lean 4.34.0-rc2 and Mathlib `85e3a25`.
Exact comparison and all three local kernels accepted the same exported
proof. See `verification.log` and `provenance.json` for the receipt and hashes.

```sh
lake build Challenge Proof
lake env lean CheckAxioms.lean
```

See `NOTICE` and `LICENSES` for the Apache-2.0 proof license and the
pinned challenge’s attribution and statement license.
