module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Measure.Haar.Unique

public section

open MeasureTheory

namespace Erdos352

@[expose] def horizontalReflection (point : ℝ × ℝ) : ℝ × ℝ :=
  (-point.1, point.2)

@[simp] theorem horizontalReflection_horizontalReflection (point : ℝ × ℝ) :
    horizontalReflection (horizontalReflection point) = point := by
  ext <;> simp only [horizontalReflection, neg_neg]

theorem horizontalReflection_involutive : Function.Involutive horizontalReflection :=
  horizontalReflection_horizontalReflection

@[fun_prop] theorem measurable_horizontalReflection : Measurable horizontalReflection := by
  change Measurable fun point : ℝ × ℝ ↦ (-point.1, point.2)
  fun_prop

private def horizontalReflectionEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)

private lemma coe_horizontalReflectionEquiv :
    (horizontalReflectionEquiv : ℝ × ℝ → ℝ × ℝ) = horizontalReflection :=
  rfl

theorem measurableEmbedding_horizontalReflection :
    MeasurableEmbedding horizontalReflection :=
  coe_horizontalReflectionEquiv ▸ horizontalReflectionEquiv.measurableEmbedding

theorem measurePreserving_horizontalReflection :
    MeasurePreserving horizontalReflection volume volume := by
  have hneg : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  refine ⟨measurable_horizontalReflection, ?_⟩
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact (hneg.prod (MeasurePreserving.id volume)).map_eq

end Erdos352
