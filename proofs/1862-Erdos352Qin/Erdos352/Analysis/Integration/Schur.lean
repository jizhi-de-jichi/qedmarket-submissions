module

public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.NormNum

public section

open scoped ENNReal

namespace MeasureTheory

theorem lintegral_sq_lintegral_mul_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {kernel : α × β → ℝ≥0∞} (hkernel : Measurable kernel)
    {input : β → ℝ≥0∞} (hinput : Measurable input) {rowBound columnBound : ℝ≥0∞}
    (hrow : ∀ row, ∫⁻ col, kernel (row, col) ∂ν ≤ rowBound)
    (hcol : ∀ col, ∫⁻ row, kernel (row, col) ∂μ ≤ columnBound) :
    (∫⁻ row, (∫⁻ col, kernel (row, col) * input col ∂ν) ^ (2 : ℕ) ∂μ) ≤
      rowBound * columnBound * ∫⁻ col, input col ^ (2 : ℕ) ∂ν := by
  have hsquare (weight : ℝ≥0∞) : (weight ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = weight := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hsplit (weight value : ℝ≥0∞) :
      weight ^ (1 / 2 : ℝ) * (weight * value ^ (2 : ℕ)) ^ (1 / 2 : ℝ) =
        weight * value := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc, ← pow_two, hsquare,
      ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hpoint (row : α) : (∫⁻ col, kernel (row, col) * input col ∂ν) ^ (2 : ℕ) ≤
      rowBound * ∫⁻ col, kernel (row, col) * input col ^ (2 : ℕ) ∂ν := by
    have hsection : Measurable (fun col ↦ kernel (row, col)) :=
      hkernel.comp measurable_prodMk_left
    have hholder := ENNReal.lintegral_mul_norm_pow_le (μ := ν) hsection.aemeasurable
      (hsection.mul (hinput.pow_const 2)).aemeasurable
      (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [Pi.mul_apply, hsplit] at hholder
    have hsquared := pow_le_pow_left' hholder 2
    rw [mul_pow, hsquare, hsquare] at hsquared
    exact hsquared.trans (mul_le_mul_left (hrow row) _)
  have hmeas : Measurable (fun point : α × β ↦ kernel point * input point.2 ^ (2 : ℕ)) :=
    hkernel.mul ((hinput.comp measurable_snd).pow_const 2)
  calc
    _ ≤ ∫⁻ row, rowBound * (∫⁻ col, kernel (row, col) * input col ^ (2 : ℕ) ∂ν) ∂μ :=
      lintegral_mono hpoint
    _ = rowBound * ∫⁻ col, (∫⁻ row, kernel (row, col) ∂μ) * input col ^ (2 : ℕ) ∂ν := by
      rw [lintegral_const_mul _ hmeas.lintegral_prod_right',
        lintegral_lintegral_swap hmeas.aemeasurable]
      congr 1
      refine lintegral_congr fun col ↦ ?_
      have hsection : Measurable (fun row ↦ kernel (row, col)) :=
        hkernel.comp measurable_prodMk_right
      exact lintegral_mul_const (input col ^ (2 : ℕ)) hsection
    _ ≤ rowBound * ∫⁻ col, columnBound * input col ^ (2 : ℕ) ∂ν :=
      mul_le_mul_right (lintegral_mono fun col ↦ mul_le_mul_left (hcol col) _) _
    _ = _ := by rw [lintegral_const_mul _ (hinput.pow_const 2), mul_assoc]

end MeasureTheory
