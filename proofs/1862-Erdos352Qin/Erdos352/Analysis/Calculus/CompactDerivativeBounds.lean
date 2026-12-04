module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Choose

public section

open scoped BigOperators ContDiff

namespace Erdos352

/-- Finitely many derivatives of a smooth compactly supported map have a common bound. -/
theorem exists_bound_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hcompact : HasCompactSupport f)
    (hsmooth : ContDiff ℝ ∞ f) (order : ℕ) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ i ≤ order, ∀ point, ‖iteratedFDeriv ℝ i f point‖ ≤ bound := by
  have hbounded (i : ℕ) : ∃ bound : ℝ, ∀ point, ‖iteratedFDeriv ℝ i f point‖ ≤ bound :=
    (hcompact.iteratedFDeriv i).exists_bound_of_continuous
      (ContDiff.continuous_iteratedFDeriv (m := i) (by simp) hsmooth)
  choose bounds hbounds using hbounded
  refine ⟨∑ i ∈ Finset.range (order + 1), max (bounds i) 0,
    Finset.sum_nonneg (fun _ _ ↦ le_max_right _ _), ?_⟩
  intro i hi point
  exact ((hbounds i point).trans (le_max_left _ _)).trans
    (Finset.single_le_sum (fun _ _ ↦ le_max_right _ _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

end Erdos352
