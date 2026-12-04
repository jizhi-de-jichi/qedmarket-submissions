module

public import Erdos352.Analysis.Fourier.ShearProjection.Defs
public import Erdos352.Analysis.Fourier.VerticalBand

import Erdos352.Analysis.Fourier.ShearProjection.Plancherel
import Erdos352.Analysis.GeometricMeasure.PlaneCoordinates
import Erdos352.Analysis.Integration.LpNorm

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Erdos352

theorem memLp_shearProjection_of_verticallyBandLimited {input : ℝ × ℝ → ℂ}
    {radius : ℝ} (hradius : 0 < radius) (hinput : MemLp input 2 volume)
    (hband : VerticallyBandLimited input radius) {window : Set ℝ}
    (hbounded : Bornology.IsBounded window) (hsupport : HorizontallySupported input window) :
    MemLp (shearProjection input) 2 volume := by
  obtain ⟨spectrum, hspec, hrelation, hzero⟩ := hband
  exact (hasPlanarSpectrum_shearProjection hinput hspec hrelation radius hradius
    hzero window hbounded hsupport).1.choose.comp_measurePreserving measurePreserving_planeEquiv

theorem eLpNorm_shearProjection_le_of_verticallyBandLimited {input : ℝ × ℝ → ℂ}
    {radius : ℝ} (hradius : 0 < radius) (hinput : MemLp input 2 volume)
    (hband : VerticallyBandLimited input radius) {window : Set ℝ}
    (hbounded : Bornology.IsBounded window) (hsupport : HorizontallySupported input window) :
    eLpNorm (shearProjection input) 2 volume ≤
      (ENNReal.ofReal (2 / radius)) ^ (1 / 2 : ℝ) * eLpNorm input 2 volume := by
  obtain ⟨spectrum, hspec, hrelation, hzero⟩ := hband
  obtain ⟨hplanar, hsquare⟩ := hasPlanarSpectrum_shearProjection hinput hspec hrelation radius
    hradius hzero window hbounded hsupport
  have hprojected : MemLp (shearProjection input) 2 volume :=
    hplanar.choose.comp_measurePreserving measurePreserving_planeEquiv
  have hle : (∫⁻ point : ℝ × ℝ, ENNReal.ofReal (‖spectrum point‖ ^ 2 / |point.2|)) ≤
      ENNReal.ofReal (2 / radius) * ∫⁻ point : ℝ × ℝ, ‖spectrum point‖ₑ ^ 2 := by
    rw [← lintegral_const_mul'' _ (hspec.aemeasurable.enorm.pow_const 2)]
    apply lintegral_mono_ae
    filter_upwards [hzero] with point hpoint
    by_cases hfreq : |point.2| ∈ Icc (radius / 2) (2 * radius)
    · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hpositive : 0 < |point.2| := lt_of_lt_of_le (half_pos hradius) hfreq.1
      have hrecip : |point.2|⁻¹ ≤ 2 / radius := by
        rw [inv_eq_one_div, div_le_div_iff₀ hpositive hradius]
        linarith [hfreq.1]
      rw [div_eq_mul_inv, mul_comm (2 / radius)]
      exact mul_le_mul_of_nonneg_left hrecip (sq_nonneg ‖spectrum point‖)
    · simp [hpoint hfreq]
  rw [lintegral_sq_enorm_eq_eLpNorm_sq hspec.aestronglyMeasurable,
    hrelation.eLpNorm_eq hinput.aestronglyMeasurable hspec.aestronglyMeasurable] at hle
  rw [← hsquare, lintegral_sq_enorm_eq_eLpNorm_sq hprojected.aestronglyMeasurable] at hle
  have hroot := ENNReal.rpow_le_rpow hle (by positivity : 0 ≤ (1 / 2 : ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hroot
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul] at hroot
  simpa using hroot

end Erdos352
