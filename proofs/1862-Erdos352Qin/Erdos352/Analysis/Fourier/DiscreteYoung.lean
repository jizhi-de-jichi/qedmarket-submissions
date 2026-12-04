module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

public section

open MeasureTheory
open scoped ENNReal

namespace ENNReal

private theorem tsum_mul_sq_le {Index : Type*} [Countable Index]
    (weight data : Index → ℝ≥0∞) :
    (∑' index, weight index * data index) ^ 2 ≤
      (∑' index, weight index) * (∑' index, weight index * data index ^ 2) := by
  let : MeasurableSpace Index := ⊤
  let : MeasurableSingletonClass Index := ⟨fun _ ↦ trivial⟩
  let root (index : Index) := weight index ^ (1 / 2 : ℝ)
  have hsquare (value : ℝ≥0∞) : (value ^ (1 / 2 : ℝ)) ^ 2 = value := by
    rw [← rpow_two, ← rpow_mul]
    norm_num
  have hroot (index : Index) : root index ^ 2 = weight index := hsquare _
  have hholder := lintegral_mul_le_Lp_mul_Lq Measure.count Real.HolderConjugate.two_two
    (measurable_of_countable root).aemeasurable
    (measurable_of_countable (fun index ↦ root index * data index)).aemeasurable
  have h := pow_le_pow_left' hholder 2
  simpa only [Pi.mul_apply, ← mul_assoc, ← pow_two, rpow_two, mul_pow, hsquare, hroot,
    lintegral_count] using h

theorem tsum_sq_tsum_mul_sub_le {Index : Type*} [AddCommGroup Index] [Countable Index]
    (weight data : Index → ℝ≥0∞) :
    (∑' index, (∑' source, weight (index - source) * data source) ^ 2) ≤
      (∑' offset, weight offset) ^ 2 * (∑' source, data source ^ 2) := by
  let reflect (index : Index) : Index ≃ Index :=
    ⟨fun source ↦ index - source, fun offset ↦ index - offset,
      fun source ↦ by simp, fun offset ↦ by simp⟩
  let translate (source : Index) : Index ≃ Index :=
    ⟨fun index ↦ index - source, fun offset ↦ offset + source,
      fun index ↦ sub_add_cancel _ _, fun offset ↦ add_sub_cancel_right _ _⟩
  have hreflect (index : Index) : (∑' source, weight (index - source)) = ∑' offset, weight offset :=
    (reflect index).tsum_eq weight
  have htranslate (source : Index) :
      (∑' index, weight (index - source)) = ∑' offset, weight offset :=
    (translate source).tsum_eq weight
  calc
    _ ≤ ∑' index, (∑' offset, weight offset) *
          (∑' source, weight (index - source) * data source ^ 2) := by
        apply ENNReal.tsum_le_tsum
        intro index
        rw [← hreflect index]
        exact tsum_mul_sq_le (fun source ↦ weight (index - source)) data
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
      simp_rw [ENNReal.tsum_mul_right, htranslate]
      rw [ENNReal.tsum_mul_left, ← mul_assoc, ← pow_two]

end ENNReal
