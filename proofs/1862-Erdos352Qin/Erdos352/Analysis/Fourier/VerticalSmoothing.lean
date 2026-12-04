module

public import Erdos352.Analysis.Fourier.VerticalFourier

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

public section

open Filter MeasureTheory MeasureTheory.Measure
open scoped FourierTransform Convolution

namespace Erdos352

@[expose] noncomputable def verticalSmoothing (kernel : ℝ → ℝ) (input : ℝ × ℝ → ℂ)
    (point : ℝ × ℝ) : ℂ :=
  ∫ ordinate : ℝ, (kernel (point.2 - ordinate) : ℂ) * input (point.1, ordinate)

theorem measurable_verticalSmoothing {kernel : ℝ → ℝ} {input : ℝ × ℝ → ℂ}
    (hkernel : Measurable kernel) (hinput : Measurable input) :
    Measurable (verticalSmoothing kernel input) := by
  have hmeas : Measurable (fun point : (ℝ × ℝ) × ℝ ↦
      (kernel (point.1.2 - point.2) : ℂ) * input (point.1.1, point.2)) :=
    (Complex.continuous_ofReal.measurable.comp
      (hkernel.comp (measurable_fst.snd.sub measurable_snd))).mul
      (hinput.comp (measurable_fst.fst.prodMk measurable_snd))
  exact hmeas.stronglyMeasurable.integral_prod_right'.measurable

theorem verticalSmoothing_congr_ae (kernel : ℝ → ℝ) {left right : ℝ × ℝ → ℂ}
    (heq : left =ᵐ[volume] right) :
    verticalSmoothing kernel left =ᵐ[volume] verticalSmoothing kernel right := by
  have hsections := ae_ae_of_ae_prod heq
  have hpull : ∀ᵐ point : ℝ × ℝ ∂volume, ∀ᵐ ord : ℝ ∂volume,
      left (point.1, ord) = right (point.1, ord) := quasiMeasurePreserving_fst.ae hsections
  filter_upwards [hpull] with point hp
  simp only [verticalSmoothing]
  apply integral_congr_ae
  filter_upwards [hp] with ord heq'
  rw [heq']

theorem integrable_verticalSmoothing {kernel : ℝ → ℝ} (hkernel : Measurable kernel)
    (hkernelInt : Integrable kernel) {input : ℝ × ℝ → ℂ} (hinput : Measurable input)
    (hinputInt : Integrable input) : Integrable (verticalSmoothing kernel input) := by
  let integrand (param : (ℝ × ℝ) × ℝ) :=
    (kernel (param.2 - param.1.2) : ℂ) * input param.1
  have hmeas : Measurable integrand :=
    (Complex.continuous_ofReal.measurable.comp
      (hkernel.comp (measurable_snd.sub measurable_fst.snd))).mul (hinput.comp measurable_fst)
  have hnorm (param : ℝ × ℝ) :
      (∫ ordinate : ℝ, ‖integrand (param, ordinate)‖) = ‖input param‖ * ∫ ord, ‖kernel ord‖ := by
    simp only [integrand, norm_mul, Complex.norm_real, mul_comm _ ‖input param‖, integral_const_mul]
    congr 1
    exact integral_sub_right_eq_self (fun ord ↦ ‖kernel ord‖) param.2
  have hint : Integrable integrand ((volume : Measure (ℝ × ℝ)).prod volume) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun param ↦ ?_, ?_⟩
    · have hcomp : Integrable (fun ordinate : ℝ ↦ kernel (ordinate - param.2)) :=
        hkernelInt.comp_sub_right param.2
      simpa only [Function.comp_apply, Complex.ofRealCLM_apply, integrand] using
        (Complex.ofRealCLM.integrable_comp hcomp).mul_const (input param)
    · simpa only [hnorm] using hinputInt.norm.mul_const (∫ ord, ‖kernel ord‖)
  let reassoc : (ℝ × ℝ) × ℝ ≃ᵐ (ℝ × ℝ) × ℝ :=
    MeasurableEquiv.prodAssoc.trans <|
      (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)) |>.trans
        MeasurableEquiv.prodAssoc.symm
  have hassoc : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ))
      (((volume : Measure ℝ).prod volume).prod volume) (volume.prod (volume.prod volume)) :=
    measurePreserving_prodAssoc _ _ _
  have hreassoc : MeasurePreserving reassoc
      ((volume : Measure (ℝ × ℝ)).prod volume) ((volume : Measure (ℝ × ℝ)).prod volume) :=
    (hassoc.symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id (volume : Measure ℝ)).prod measurePreserving_swap).comp hassoc)
  have hresult := (hreassoc.integrable_comp_of_integrable hint).integral_prod_left
  exact hresult

theorem verticalFourier_verticalSmoothing {kernel : ℝ → ℝ} (hkernel : Integrable kernel)
    {input : ℝ × ℝ → ℂ} (hinput : Integrable input) :
    verticalFourier (verticalSmoothing kernel input) =ᵐ[volume] fun point ↦
      𝓕 (fun ord ↦ (kernel ord : ℂ)) point.2 * verticalFourier input point := by
  have hpull : ∀ᵐ point : ℝ × ℝ ∂volume,
      Integrable (fun ord : ℝ ↦ input (point.1, ord)) :=
    quasiMeasurePreserving_fst.ae hinput.prod_right_ae
  filter_upwards [hpull] with point hint
  have hkernel' : Integrable (fun ord ↦ (kernel ord : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hkernel
  let sectionInput (ord : ℝ) := input (point.1, ord)
  let kernelComplex (ord : ℝ) : ℂ := kernel ord
  have hsmooth : (fun ord : ℝ ↦ verticalSmoothing kernel input (point.1, ord)) =
      sectionInput ⋆[ContinuousLinearMap.mul ℂ ℂ] kernelComplex := by
    funext ord
    rw [convolution_def]
    simp only [verticalSmoothing, sectionInput, kernelComplex, ContinuousLinearMap.mul_apply',
      mul_comm]
  simpa only [verticalFourier, hsmooth, mul_comm] using
    (Real.fourier_mul_convolution_eq hint hkernel' point.2)

end Erdos352
