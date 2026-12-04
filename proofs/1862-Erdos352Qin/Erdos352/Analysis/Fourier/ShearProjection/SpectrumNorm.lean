/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.ShearProjection.Symbol

import Erdos352.Analysis.Fourier.Inversion
import Erdos352.Analysis.Fourier.ShearProjection.FrequencyCoordinates
import Erdos352.Analysis.GeometricMeasure.PlaneCoordinates
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Tactic.FunProp

public section

open Function MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace Erdos352

private theorem fourierInv_comp_planeEquiv (spectrum : ℝ × ℝ → ℂ) (line : ℝ × ℝ) :
    𝓕⁻ (spectrum ∘ planeEquiv.symm) (planeEquiv line) =
      ∫ point : ℝ × ℝ, inverseShearPhase line point * spectrum point := by
  rw [Real.fourierInv_eq', ← measurePreserving_planeEquiv.integral_comp
    planeEquiv.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with point
  have hinner : ⟪planeEquiv point, planeEquiv line⟫ =
      point.1 * line.1 + point.2 * line.2 := by
    rw [planeEquiv_apply, planeEquiv_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [planePoint, mul_comm]
  simp [hinner, inverseShearPhase, smul_eq_mul]

theorem HasPlanarSpectrum.ae_eq_shearSpectrumInverse {input spectrum : ℝ × ℝ → ℂ}
    (hplanar : HasPlanarSpectrum input (shearProjectionSpectrum spectrum))
    (hmeas : Measurable spectrum) (hint : Integrable spectrum) :
    input =ᵐ[volume] shearSpectrumInverse spectrum := by
  obtain ⟨hinput, hspec, hfourier⟩ := hplanar
  let density := shearProjectionSpectrum spectrum ∘ planeEquiv.symm
  have hpres : MeasurePreserving planeEquiv.symm :=
    measurePreserving_planeEquiv.symm planeEquiv
  have hdensity : Integrable density := hpres.integrable_comp_of_integrable
    ((integrable_shearProjectionSpectrum_iff hmeas).mpr hint)
  have heq := hspec.fourierInv_toLp_ae_eq hdensity
  have hLp := congrArg (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 2)) ℂ).symm hfourier
  rw [LinearIsometryEquiv.symm_apply_apply] at hLp
  change hinput.toLp _ = 𝓕⁻ (hspec.toLp _) at hLp
  rw [← hLp] at heq
  filter_upwards [measurePreserving_planeEquiv.quasiMeasurePreserving.ae
    (hinput.coeFn_toLp.symm.trans heq)] with line hline
  change input line = 𝓕⁻ density (planeEquiv line) at hline
  rw [hline, fourierInv_comp_planeEquiv, integral_mul_shearProjectionSpectrum hmeas
    (by unfold inverseShearPhase; fun_prop), shearSpectrumInverse]

theorem eLpNorm_shearSpectrumInverse_mul_horizontal_le
    {input spectrum : ℝ × ℝ → ℂ} {bound : ℝ} (hbound : 0 ≤ bound)
    (hmeas : Measurable spectrum) (hint : Integrable spectrum)
    (hplanar : HasPlanarSpectrum input (shearProjectionSpectrum spectrum))
    {weight : ℝ → ℂ} (hweight : Measurable weight)
    (hweightBound : ∀ point ∈ support spectrum, ‖weight point.1‖ ≤ bound) :
    eLpNorm (shearSpectrumInverse (fun point ↦ weight point.1 * spectrum point)) 2 volume ≤
      ENNReal.ofReal bound * eLpNorm input 2 volume := by
  let weighted (point : ℝ × ℝ) := weight point.1 * spectrum point
  have hmeasWeighted : Measurable weighted := (hweight.comp measurable_fst).mul hmeas
  have hpoint (point : ℝ × ℝ) : ‖weighted point‖ ≤ bound * ‖spectrum point‖ := by
    by_cases hp : spectrum point = 0
    · simp [weighted, hp]
    · dsimp only [weighted]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hweightBound point hp) (norm_nonneg _)
  have hintWeighted : Integrable weighted := (hint.norm.const_mul bound).mono
    hmeasWeighted.aestronglyMeasurable (ae_of_all _ fun point ↦
      by simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hbound (norm_nonneg _))]
        using hpoint point)
  obtain ⟨hinput, hspec, hfourier⟩ := hplanar
  let density := shearProjectionSpectrum weighted ∘ planeEquiv.symm
  have hpres : MeasurePreserving planeEquiv.symm :=
    measurePreserving_planeEquiv.symm planeEquiv
  have hdensity : Integrable density := hpres.integrable_comp_of_integrable
    ((integrable_shearProjectionSpectrum_iff hmeasWeighted).mpr hintWeighted)
  have hnorm (point : EuclideanSpace ℝ (Fin 2)) : ‖density point‖ ≤
      bound * ‖shearProjectionSpectrum spectrum (point 0, point 1)‖ := by
    change ‖weighted (point 0 / point 1, point 1) / ((|point 1| : ℝ) : ℂ)‖ ≤
      bound * ‖spectrum (point 0 / point 1, point 1) / ((|point 1| : ℝ) : ℂ)‖
    rw [norm_div, norm_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hpoint _) (norm_nonneg _)
  have hmem : MemLp density 2 volume := (hspec.norm.const_mul bound).mono'
    hdensity.aestronglyMeasurable (ae_of_all _ hnorm)
  let inverseLp := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 2)) ℂ).symm (hmem.toLp density)
  have hinv := hmem.fourierInv_toLp_ae_eq hdensity
  have hphysical : (⇑inverseLp ∘ planeEquiv) =ᵐ[volume] shearSpectrumInverse weighted := by
    filter_upwards [measurePreserving_planeEquiv.quasiMeasurePreserving.ae hinv]
      with line hline
    change inverseLp (planeEquiv line) =
      𝓕⁻ density (planeEquiv line) at hline
    rw [Function.comp_apply, hline, fourierInv_comp_planeEquiv,
      integral_mul_shearProjectionSpectrum hmeasWeighted
        (by unfold inverseShearPhase; fun_prop),
      shearSpectrumInverse]
  calc
    _ = ‖inverseLp‖ₑ := by
      rw [← eLpNorm_congr_ae hphysical,
        eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable inverseLp)
          measurePreserving_planeEquiv, Lp.enorm_def]
    _ = eLpNorm density 2 volume := by
      rw [show ‖inverseLp‖ₑ = ‖hmem.toLp density‖ₑ from
        (Lp.fourierTransformₗᵢ _ ℂ).symm.toLinearIsometry.enorm_map _, Lp.enorm_def]
      exact eLpNorm_congr_ae hmem.coeFn_toLp
    _ ≤ ENNReal.ofReal bound * eLpNorm (fun point : EuclideanSpace ℝ (Fin 2) ↦
          shearProjectionSpectrum spectrum (point 0, point 1)) 2 volume :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ hnorm) _
    _ = _ := by
      congr 1
      calc
        _ = ‖hspec.toLp _‖ₑ := by rw [Lp.enorm_def, eLpNorm_congr_ae hspec.coeFn_toLp]
        _ = ‖hinput.toLp _‖ₑ := by
          rw [← hfourier]
          exact (Lp.fourierTransformₗᵢ _ ℂ).toLinearIsometry.enorm_map _
        _ = _ := by
          rw [Lp.enorm_def, eLpNorm_congr_ae hinput.coeFn_toLp]
          exact (eLpNorm_comp_measurePreserving (p := 2) hinput.aestronglyMeasurable
            measurePreserving_planeEquiv).symm

end Erdos352
