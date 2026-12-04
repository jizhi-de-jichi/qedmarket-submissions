module

public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

public section

open scoped FourierTransform
open MeasureTheory

namespace Real

theorem norm_fourier_sub_integral_le {input : ℝ → ℂ} (hinput : Integrable input)
    (hmoment : Integrable fun point ↦ |point| * ‖input point‖) (frequency : ℝ) :
    ‖𝓕 input frequency - ∫ point, input point‖ ≤
      min (2 * ∫ point, ‖input point‖)
        ((2 * π * |frequency|) * ∫ point, |point| * ‖input point‖) := by
  let phase (point : ℝ) := Complex.exp (↑(-2 * π * point * frequency) * Complex.I)
  have hphase : Continuous phase := by
    unfold phase
    fun_prop
  have hunit (point : ℝ) : ‖phase point‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have htwist : Integrable (fun point ↦ phase point • input point) :=
    hinput.mono (hphase.measurable.aestronglyMeasurable.smul hinput.aestronglyMeasurable)
      (ae_of_all _ fun point ↦ by rw [norm_smul, hunit, one_mul])
  have hdiff := htwist.sub hinput
  rw [fourier_real_eq_integral_exp_smul, ← integral_sub htwist hinput]
  change ‖∫ point, phase point • input point - input point‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans (le_min ?_ ?_)
  · rw [← integral_const_mul]
    exact integral_mono hdiff.norm (hinput.norm.const_mul 2) fun point ↦ by
      simpa only [norm_smul, hunit, one_mul, two_mul] using
        norm_sub_le (phase point • input point) (input point)
  · rw [← integral_const_mul]
    refine integral_mono hdiff.norm (hmoment.const_mul _) fun point ↦ ?_
    have hphaseDiff : ‖phase point - 1‖ ≤ (2 * π * |frequency|) * |point| := by
      have hbound := norm_exp_I_mul_ofReal_sub_one_le (x := -2 * π * point * frequency)
      rw [mul_comm Complex.I, norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos pi_pos] at hbound
      rw [mul_assoc (2 * π), mul_comm |point|, ← mul_assoc] at hbound
      exact hbound
    calc
      ‖phase point • input point - input point‖ = ‖(phase point - 1) • input point‖ := by
        rw [sub_smul, one_smul]
      _ ≤ (2 * π * |frequency|) * (|point| * ‖input point‖) := by
        rw [norm_smul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hphaseDiff (norm_nonneg _)

end Real
