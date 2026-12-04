/-
Copyright 2026 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0

Adapted 2026-12-04 to split the original proof at its section boundaries.
Proof bodies are unchanged. See NOTICE.
-/

module

public import WisemanVCDim.Section06

@[expose] public section

namespace VCDimConvexLib

/- ### Section 7: Unified constant bound `VC_n(C) ≤ 3` for all `n ≥ 1` -/

/-- For every `n ≥ 1`, every convex set in `Fin (n + 1) → ℝ` has additive `VC_n` dimension at most `3`. -/
lemma hasAddVCNDimAtMost_three_of_convex_rn_add_one {n : ℕ} (hn : n ≠ 0)
    {C : Set (Fin (n + 1) → ℝ)} (hC : Convex ℝ C) :
    HasAddVCNDimAtMost C n 3 := by
  by_cases h1 : n = 1
  · subst h1
    rw [hasAddVCNDimAtMost_one]
    exact hasAddVCDimAtMost_three_of_convex_fin2 hC
  · have h2 : 2 ≤ n := by omega
    exact (hasAddVCNDimAtMost_two_of_convex_rn_add_one h2 hC).mono (by norm_num)

/-- For every `n ≥ 1`, every convex set in `EuclideanSpace ℝ (Fin (n + 1))` has additive `VC_n`
dimension at most `3`. -/
lemma hasAddVCNDimAtMost_three_of_convex_euclidean {n : ℕ} (hn : n ≠ 0)
    {C : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hC : Convex ℝ C) :
    HasAddVCNDimAtMost C n 3 := by
  let e := WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)
  exact hasAddVCNDimAtMost_of_addEquiv e.toAddEquiv
    (hasAddVCNDimAtMost_three_of_convex_rn_add_one hn (hC.linear_image e.toLinearMap))

/-- Exponential bound corollary with constant `c = 3` (since `3 ≤ 3^n` for all `n ≥ 1`). -/
lemma exists_exponential_bound_vcn_convex :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ C : Set (Fin (n + 1) → ℝ), Convex ℝ C → HasAddVCNDimAtMost C n (c ^ n) := by
  refine ⟨3, by norm_num, fun n hn C hC => ?_⟩
  refine (hasAddVCNDimAtMost_three_of_convex_rn_add_one (by omega) hC).mono ?_
  calc 3 = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn

end VCDimConvexLib
