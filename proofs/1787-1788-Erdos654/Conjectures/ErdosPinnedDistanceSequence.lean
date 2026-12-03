import Conjectures.ErdosPinnedDistanceConcentration
import Mathlib.Analysis.SpecificLimits.Basic

/-! Extracting a near-extremal sequence from failure of the exact headline statement. -/

namespace ErdosPinnedDistances
open Filter
open scoped Topology
noncomputable section
open Classical

/-- The negated headline supplies finite sets of growing size with vanishing exceptional-pair
density. This retains both geometric branches in the exact counterexample quantifiers. -/
theorem counterexample_sequence (h : ¬MeanGap) :
    ∃ P : ℕ → Finset Plane,
      (∀ k, k+1 ≤ (P k).card ∧ (NoThreeCollinear (P k) ∨ NoFourCocircular (P k))) ∧
      Tendsto (fun k => exceptionalPairs (P k) / ((P k).card : ℝ)^2) atTop (𝓝 0) := by
  have hn := mt meanGap_iff_exceptionalDensityGap.mpr h
  unfold ExceptionalDensityGap at hn
  push Not at hn
  have hs (k : ℕ) := hn (1 / ((k:ℝ)+1)) (k+1) (by positivity)
  choose P hcard hgeo he using hs
  refine ⟨P,fun k => ⟨hcard k,hgeo k⟩,?_⟩
  apply squeeze_zero (g := fun k : ℕ => 1 / ((k:ℝ)+1))
  · intro k
    have h0 : 0 ≤ exceptionalPairs (P k) := by
      unfold exceptionalPairs
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num
    positivity
  · intro k
    have hn' : 0 < (P k).card := lt_of_lt_of_le (Nat.succ_pos k) (hcard k)
    apply (div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hn'))).mpr
    exact (he k).le
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

end
end ErdosPinnedDistances
