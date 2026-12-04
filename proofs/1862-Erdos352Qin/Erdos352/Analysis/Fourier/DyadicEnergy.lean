module

public import Erdos352.Analysis.Fourier.VerticalEnergy

import Erdos352.Analysis.Fourier.VerticalPlancherel

public section

open scoped ENNReal
open MeasureTheory

namespace Erdos352

theorem tsum_verticalEnergy_zpow_le {input : ℝ × ℝ → ℂ}
    (hinput : MemLp input 2 volume) (hintegrable : Integrable input)
    {shift : ℝ} (hshift : 0 ≤ shift) :
    (∑' scale : ℤ, verticalEnergy shift (2 ^ scale) input) ≤
      ENNReal.ofReal (2 * (1 - (2 : ℝ) ^ (-(1 / 100 : ℝ)))⁻¹) *
        ∫⁻ point, ‖input point‖ₑ ^ 2 := by
  have hweight {radius : ℝ} (hradius : 0 ≤ radius) : 0 ≤ verticalFrequencyWeight radius := by
    unfold verticalFrequencyWeight
    split
    · exact le_rfl
    · exact le_min (Real.rpow_nonneg hradius _) (Real.rpow_nonneg hradius _)
  have hfreq : Measurable (fun point : ℝ × ℝ ↦ shift * point.2) :=
    measurable_const.mul measurable_snd
  have hdensity : AEMeasurable (fun point ↦ ‖verticalFourier input point‖ₑ ^ 2) volume :=
    (aemeasurable_verticalFourier hinput.aemeasurable).enorm.pow_const 2
  rw [← lintegral_sq_enorm_verticalFourier_eq hinput hintegrable]
  convert tsum_lintegral_verticalFrequencyWeight_div_zpow_le hfreq hdensity using 1
  apply tsum_congr
  intro scale
  unfold verticalEnergy
  apply lintegral_congr
  intro point
  have harg : 0 ≤ shift * |point.2| / (2 : ℝ) ^ scale :=
    div_nonneg (mul_nonneg hshift (abs_nonneg _)) (zpow_nonneg (by norm_num) _)
  rw [abs_mul, abs_of_nonneg hshift, ENNReal.ofReal_mul (hweight harg)]
  have hnorm : ENNReal.ofReal (‖verticalFourier input point‖ ^ 2) =
      ‖verticalFourier input point‖ₑ ^ 2 := by
    rw [pow_two, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, pow_two]
  rw [hnorm]

end Erdos352
