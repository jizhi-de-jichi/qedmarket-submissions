# Erdős 727, k = 2: local proof port

Market #128 asks `Set.Infinite {n : ℕ | (n + 2)! ^ 2 ∣ (2*n)!}`. The complete proof is `Erdos727/Proof.lean`. It assembles the Left to Solve reduction and three proved hypotheses, adjusted for the workspace Mathlib version by avoiding an accidentally global `open Nat`. The main theorem is `Erdos727.erdos_727.variants.k_2`.

The proof builds under Lean 4.34.0-rc2, and `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`. The exact statement comparator and the Lean, Nanoda, and Eink0rn replays passed.

Sources: reduction [PR 7051](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7051), H1 [PR 8687](https://github.com/lefttosolve2/open-math-agents/pull/8687), H2 credited to ivillar, H3 [PR 13713](https://github.com/lefttosolve2/open-math-agents/pull/13713). The source repository's Apache-2.0 license is retained at `LICENSE`. The H3 source credits Rexyysilent's quadratic family and prior analytic estimates by Marcus Buffett and senamakel.
