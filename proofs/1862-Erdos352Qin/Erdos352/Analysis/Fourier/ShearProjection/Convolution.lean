module

public import Erdos352.Analysis.Fourier.ShearProjection.Plancherel

import Erdos352.Analysis.Fourier.Convolution
import Erdos352.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Group.Measure

public section

open Filter MeasureTheory Set
open scoped FourierTransform

namespace Erdos352

private theorem HasPlanarSpectrum.ae_eq_fourierInv_of_integrable
    {signal spectrum : ℝ × ℝ → ℂ} (hsignal : HasPlanarSpectrum signal spectrum)
    (hint : Integrable (fun freq : EuclideanSpace ℝ (Fin 2) ↦ spectrum (freq 0, freq 1))) :
    (fun line : EuclideanSpace ℝ (Fin 2) ↦ signal (line 0, line 1)) =ᵐ[volume]
      𝓕⁻ (fun freq : EuclideanSpace ℝ (Fin 2) ↦ spectrum (freq 0, freq 1)) := by
  obtain ⟨hline, hfreq, htransform⟩ := hsignal
  have hinverse := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 2)) ℂ).symm_apply_eq.mpr
    htransform.symm
  exact (hline.coeFn_toLp.symm).trans (hinverse ▸ hfreq.fourierInv_toLp_ae_eq hint)

theorem HasPlanarSpectrum.ae_eq_integral_of_fourier_eqOn
    {signal output spectrum symbol : ℝ × ℝ → ℂ} {kernel : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hsignal : HasPlanarSpectrum signal spectrum)
    (houtput : HasPlanarSpectrum output (symbol * spectrum)) (hkernel : Integrable kernel)
    (hspecInt : Integrable (fun freq : EuclideanSpace ℝ (Fin 2) ↦ spectrum (freq 0, freq 1)))
    (hprodInt : Integrable (fun freq : EuclideanSpace ℝ (Fin 2) ↦
      (symbol * spectrum) (freq 0, freq 1)))
    (hsymbol : EqOn (𝓕 kernel) (fun freq ↦ symbol (freq 0, freq 1))
      {freq | spectrum (freq 0, freq 1) ≠ 0}) :
    (fun line : EuclideanSpace ℝ (Fin 2) ↦ output (line 0, line 1)) =ᵐ[volume]
      fun line ↦ ∫ offset, kernel offset * signal ((line - offset) 0, (line - offset) 1) := by
  let spectral : EuclideanSpace ℝ (Fin 2) → ℂ := fun freq ↦ spectrum (freq 0, freq 1)
  have hproduct : (fun freq : EuclideanSpace ℝ (Fin 2) ↦ (symbol * spectrum) (freq 0, freq 1)) =
      fun freq ↦ (𝓕 kernel freq) * spectral freq := by
    funext freq
    by_cases hfreq : spectral freq = 0
    · simp only [Pi.mul_apply, ← show spectral freq = spectrum (freq 0, freq 1) from rfl,
        hfreq, mul_zero]
    · rw [hsymbol hfreq]
      rfl
  refine (houtput.ae_eq_fourierInv_of_integrable hprodInt).trans ?_
  rw [hproduct]
  refine Eventually.of_forall fun line ↦ ?_
  rw [Real.fourierInv_mul_fourier_eq_integral hspecInt hkernel]
  apply integral_congr_ae
  have htranslation : MeasurePreserving
      (fun offset : EuclideanSpace ℝ (Fin 2) ↦ line - offset) volume volume := by
    simpa only [Function.comp_def, sub_eq_neg_add] using
      (measurePreserving_add_right volume line).comp
        (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin 2))))
  filter_upwards [htranslation.quasiMeasurePreserving.ae
    (hsignal.ae_eq_fourierInv_of_integrable hspecInt)] with offset heq
  exact congrArg (kernel offset * ·) heq.symm

end Erdos352
