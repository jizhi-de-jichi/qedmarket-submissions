import Conjectures.ErdosPinnedDistanceRankSelection
import Conjectures.ErdosPinnedDistanceHullPortmanteau

/-! Decomposing an actual finite sample into a longest chain and its complement. -/

namespace ErdosPinnedDistances
open Finset Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
open Classical

/-- Weighted empirical measures of a subset and its complement recover the full sample. -/
theorem split_empirical {I X : Type*} [DecidableEq I] [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    (A B : Finset I) (h : B ⊆ A) (hb : B.Nonempty) (g : I → X) :
    let C := A \ B
    let w : ℝ≥0 := B.card / (A.card : ℝ≥0)
    let selected := empirical B hb g
    let rest := if hc : C.Nonempty then empirical C hc g else selected
    w • selected.toFiniteMeasure + (1-w) • rest.toFiniteMeasure =
      (empirical A (hb.mono h) g).toFiniteMeasure := by
  dsimp only
  have ha := hb.mono h
  have a0 : (A.card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr ha
  have b0 : (B.card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hb
  have hw : ((B.card:ℝ≥0)/(A.card:ℝ≥0)) ≤ 1 := (div_le_one (by exact_mod_cast card_pos.mpr ha)).mpr
    (by exact_mod_cast Finset.card_le_card h)
  apply FiniteMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [FiniteMeasure.toMeasure_add, integral_add_measure (f.integrable _) (f.integrable _),
    FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_smul,
    integral_smul_nnreal_measure,integral_smul_nnreal_measure]
  change _ = ∫ x, f x ∂(empirical A ha g : Measure X)
  rw [empirical_integral]
  by_cases hc : (A \ B).Nonempty
  · simp only [hc, ↓reduceDIte]
    change _ • (∫ x, f x ∂(empirical B hb g : Measure X)) +
      _ • (∫ x, f x ∂(empirical (A \ B) hc g : Measure X)) = _
    rw [empirical_integral,empirical_integral]
    simp only [NNReal.smul_def,smul_eq_mul,NNReal.coe_div,NNReal.coe_natCast,
      NNReal.coe_sub hw,NNReal.coe_one]
    have hsplit := sum_sdiff h (f := fun i => f (g i))
    have hsize : ((A \ B).card:ℝ) + B.card = A.card := by exact_mod_cast card_sdiff_add_card_eq_card h
    have c0 : ((A \ B).card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hc
    field_simp [a0,b0,c0]
    linear_combination (∑ i ∈ A \ B, f (g i)) * (-hsize) + ((A \ B).card:ℝ) * hsplit
  · have he : A = B := subset_antisymm (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hc)) h
    subst B
    simp [show (A.card:ℝ≥0) ≠ 0 by exact_mod_cast card_ne_zero.mpr ha,empirical_integral]

end
end ErdosPinnedDistances
