module

public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Regular

public section

open scoped ENNReal
open Set

namespace MeasureTheory

theorem NullMeasurableSet.measure_le_of_forall_isCompact_subset {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} [Measure.InnerRegular μ] {region : Set α}
    (hregion : NullMeasurableSet region μ) {bound : ℝ≥0∞}
    (hbound : ∀ ⦃compact : Set α⦄, compact ⊆ region → IsCompact compact → μ compact ≤ bound) :
    μ region ≤ bound := by
  obtain ⟨subset, hsubset, hmeasurable, heq⟩ := hregion.exists_measurable_subset_ae_eq
  rw [← measure_congr heq, hmeasurable.measure_eq_iSup_isCompact μ]
  exact iSup_le fun _ ↦ iSup_le fun hmem ↦ iSup_le fun hcompact ↦
    hbound (hmem.trans hsubset) hcompact

end MeasureTheory
