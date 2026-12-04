module

public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.MeasureTheory.Integral.Prod

public section

open scoped FourierTransform
open MeasureTheory Set

namespace Erdos352

@[expose] noncomputable def verticalFourier (input : ℝ × ℝ → ℂ) (point : ℝ × ℝ) : ℂ :=
  𝓕 (fun ordinate : ℝ ↦ input (point.1, ordinate)) point.2

theorem measurable_verticalFourier {input : ℝ × ℝ → ℂ} (hinput : Measurable input) :
    Measurable (verticalFourier input) := by
  have hfourier : verticalFourier input = fun point ↦ ∫ ordinate : ℝ,
      Complex.exp (↑(-2 * Real.pi * ordinate * point.2) * Complex.I) •
        input (point.1, ordinate) :=
    funext fun point ↦ Real.fourier_real_eq_integral_exp_smul _ point.2
  rw [hfourier]
  have hphase : Continuous (fun pair : (ℝ × ℝ) × ℝ ↦
      Complex.exp (↑(-2 * Real.pi * pair.2 * pair.1.2) * Complex.I)) := by
    fun_prop
  have hcomposition : Measurable (fun pair : (ℝ × ℝ) × ℝ ↦ input (pair.1.1, pair.2)) :=
    hinput.comp (measurable_fst.fst.prodMk measurable_snd)
  exact (hphase.measurable.smul hcomposition).stronglyMeasurable.integral_prod_right'.measurable

theorem verticalFourier_congr_ae {left right : ℝ × ℝ → ℂ} (h : left =ᵐ[volume] right) :
    verticalFourier left =ᵐ[volume] verticalFourier right := by
  change left =ᵐ[(volume : Measure ℝ).prod volume] right at h
  change verticalFourier left =ᵐ[(volume : Measure ℝ).prod volume] verticalFourier right
  have hsections : ∀ᵐ coord : ℝ ∂volume,
      (fun ord : ℝ ↦ left (coord, ord)) =ᵐ[volume] (fun ord : ℝ ↦ right (coord, ord)) :=
    Measure.ae_ae_of_ae_prod h
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsections] with point hpoint
  exact Real.fourier_congr_ae hpoint point.2

theorem aemeasurable_verticalFourier {input : ℝ × ℝ → ℂ}
    (hinput : AEMeasurable input volume) : AEMeasurable (verticalFourier input) volume :=
  (measurable_verticalFourier hinput.measurable_mk).aemeasurable.congr
    (verticalFourier_congr_ae hinput.ae_eq_mk).symm

theorem verticalFourier_indicator_preimage_fst (window : Set ℝ) (input : ℝ × ℝ → ℂ) :
    verticalFourier ((Prod.fst ⁻¹' window).indicator input) =
      (Prod.fst ⁻¹' window).indicator (verticalFourier input) := by
  funext point
  by_cases hpoint : point.1 ∈ window
  · rw [indicator_of_mem (show point ∈ Prod.fst ⁻¹' window from hpoint)]
    have hsection (ordinate : ℝ) :
        (Prod.fst ⁻¹' window).indicator input (point.1, ordinate) = input (point.1, ordinate) :=
      indicator_of_mem (show (point.1, ordinate) ∈ Prod.fst ⁻¹' window from hpoint) _
    simp only [verticalFourier, hsection]
  · rw [indicator_of_notMem (show point ∉ Prod.fst ⁻¹' window from hpoint)]
    have hsection (ordinate : ℝ) : (Prod.fst ⁻¹' window).indicator input (point.1, ordinate) = 0 :=
      indicator_of_notMem (show (point.1, ordinate) ∉ Prod.fst ⁻¹' window from hpoint) _
    simp only [verticalFourier, Real.fourier_real_eq_integral_exp_smul, hsection, smul_zero,
      integral_zero]

end Erdos352
