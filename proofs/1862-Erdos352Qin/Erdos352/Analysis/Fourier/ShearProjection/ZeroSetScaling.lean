module

public import Erdos352.Analysis.Fourier.ShearProjection.Scaling

import Mathlib.MeasureTheory.Integral.Lebesgue.Map

public section

open MeasureTheory Set
open scoped ENNReal

namespace Erdos352

theorem setLIntegral_enorm_shearProjectionDoubleDifference_rescale_of_shearProjection_eq_zero
    (origin : ℝ) {left right input : ℝ × ℝ → ℂ}
    (hleft : Measurable left) (hright : Measurable right) (hinput : Measurable input) :
    (∫⁻ line in {line | shearProjection input line = 0},
      ‖shearProjectionDoubleDifference 1 left right line‖ₑ) =
      ∫⁻ line in {line | shearProjection (verticalRescale origin 1 1 input) line = 0},
        ‖shearProjectionDoubleDifference 1 (verticalRescale origin 1 1 left)
          (verticalRescale origin 1 1 right) line‖ₑ := by
  let lineMap := shearRescale origin 1 1
  let scaledZero := {line | shearProjection (verticalRescale origin 1 1 input) line = 0}
  have hline : Measurable lineMap := by
    unfold lineMap shearRescale
    fun_prop
  have hrescale {function : ℝ × ℝ → ℂ} (hfunction : Measurable function) :
      Measurable (verticalRescale origin 1 1 function) := by
    exact hfunction.comp (by
      show Measurable (fun point : ℝ × ℝ ↦ (origin + 1 * point.1, (1 / 1) * point.2))
      fun_prop)
  have hzero : MeasurableSet scaledZero :=
    (measurable_shearProjection (hrescale hinput)) (measurableSet_singleton 0)
  have hpreimage : lineMap ⁻¹' scaledZero = {line | shearProjection input line = 0} := by
    ext line
    change (shearProjection (verticalRescale origin 1 1 input) (lineMap line) = 0) ↔
      shearProjection input line = 0
    rw [shearProjection_rescale one_pos one_ne_zero origin input line]
    simp [lineMap]
  have hpreserving : MeasurePreserving lineMap := by
    refine ⟨hline, ?_⟩
    simpa [lineMap] using map_shearRescale_volume one_pos one_pos origin
  have hcomp : ∀ line,
      shearProjectionDoubleDifference 1 left right line =
        shearProjectionDoubleDifference 1 (verticalRescale origin 1 1 left)
          (verticalRescale origin 1 1 right) (lineMap line) := by
    intro line
    simpa [lineMap] using
      shearProjectionDoubleDifference_rescale one_pos one_pos origin left right line
  have hint := (measurable_shearProjectionDoubleDifference 1
    (hrescale hleft) (hrescale hright)).enorm
  simp_rw [hcomp]
  rw [← hpreimage, ← lintegral_map hint hline, ← Measure.restrict_map hline hzero,
    hpreserving.map_eq]

end Erdos352
