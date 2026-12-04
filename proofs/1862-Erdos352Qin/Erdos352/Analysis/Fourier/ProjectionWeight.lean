module

public import Erdos352.Analysis.Fourier.VerticalEnergy

import Erdos352.Analysis.Fourier.Moments

public section

open scoped FourierTransform
open MeasureTheory

namespace Erdos352

theorem norm_fourier_sub_integral_sq_div_le_verticalFrequencyWeight {input : ℝ → ℂ}
    (hinput : Integrable input) (hmoment : Integrable fun point ↦ |point| * ‖input point‖)
    (frequency : ℝ) :
    ‖𝓕 input frequency - ∫ point, input point‖ ^ 2 / |frequency| ≤
      max ((2 * ∫ point, ‖input point‖) ^ 2)
        ((2 * Real.pi * ∫ point, |point| * ‖input point‖) ^ 2) *
          verticalFrequencyWeight |frequency| := by
  let mass := 2 * ∫ point, ‖input point‖
  let moment := 2 * Real.pi * ∫ point, |point| * ‖input point‖
  let error := ‖𝓕 input frequency - ∫ point, input point‖
  change error ^ 2 / |frequency| ≤ max (mass ^ 2) (moment ^ 2) *
    verticalFrequencyWeight |frequency|
  have hnorm : error ≤ min mass (moment * |frequency|) := by
    simpa only [mass, moment, error, mul_assoc, mul_comm |frequency|] using
      Real.norm_fourier_sub_integral_le hinput hmoment frequency
  obtain rfl | hfrequency := eq_or_ne frequency 0
  · simp [verticalFrequencyWeight]
  have hpos : 0 < |frequency| := abs_pos.mpr hfrequency
  rw [verticalFrequencyWeight, ite_eq_right hpos.ne']
  rcases le_or_gt |frequency| 1 with hsmall | hlarge
  · rw [min_eq_left (Real.rpow_le_rpow_of_exponent_ge hpos hsmall (by norm_num))]
    have hbound : |frequency| ≤ |frequency| ^ (1 / 100 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hpos hsmall (by norm_num : (1 / 100 : ℝ) ≤ 1)
    calc
      error ^ 2 / |frequency| ≤ (moment * |frequency|) ^ 2 / |frequency| :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans (min_le_right _ _)) _) hpos.le
      _ = moment ^ 2 * |frequency| := by field_simp [hpos.ne']
      _ ≤ max (mass ^ 2) (moment ^ 2) * |frequency| ^ (1 / 100 : ℝ) :=
        mul_le_mul (le_max_right _ _) hbound hpos.le (by positivity)
  · rw [min_eq_right (Real.rpow_le_rpow_of_exponent_le hlarge.le (by norm_num))]
    have hbound : |frequency|⁻¹ ≤ |frequency| ^ (-1 / 100 : ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hlarge.le (by norm_num)
    calc
      error ^ 2 / |frequency| ≤ mass ^ 2 / |frequency| :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans (min_le_left _ _)) _) hpos.le
      _ = mass ^ 2 * |frequency|⁻¹ := div_eq_mul_inv _ _
      _ ≤ max (mass ^ 2) (moment ^ 2) * |frequency| ^ (-1 / 100 : ℝ) :=
        mul_le_mul (le_max_left _ _) hbound (inv_nonneg.mpr hpos.le) (by positivity)

end Erdos352
