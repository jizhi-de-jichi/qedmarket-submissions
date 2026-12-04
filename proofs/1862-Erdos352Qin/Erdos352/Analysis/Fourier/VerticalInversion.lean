/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.VerticalSpectrum

import Erdos352.Analysis.Fourier.Inversion
import Erdos352.Analysis.Integration.LpSections
import Mathlib.MeasureTheory.Integral.Prod

public section

open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal FourierTransform

namespace Erdos352

@[expose] noncomputable def verticalFourierInv (spectrum : ℝ × ℝ → ℂ) (point : ℝ × ℝ) : ℂ :=
  𝓕⁻ (fun freq : ℝ ↦ spectrum (point.1, freq)) point.2

private theorem verticalFourierInv_eq_verticalFourier_neg (spectrum : ℝ × ℝ → ℂ) :
    verticalFourierInv spectrum = fun point ↦ verticalFourier spectrum (point.1, -point.2) :=
  funext fun point ↦ Real.fourierInv_eq_fourier_neg _ point.2

theorem verticalFourierInv_eq_integral (spectrum : ℝ × ℝ → ℂ) (point : ℝ × ℝ) :
    verticalFourierInv spectrum point = ∫ freq : ℝ,
      Complex.exp (Complex.ofReal (2 * Real.pi * freq * point.2) * Complex.I) *
        spectrum (point.1, freq) := by
  rw [verticalFourierInv_eq_verticalFourier_neg]
  simp only [verticalFourier, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul,
    mul_neg, neg_mul, neg_neg]

theorem measurable_verticalFourierInv {spectrum : ℝ × ℝ → ℂ} (hspectrum : Measurable spectrum) :
    Measurable (verticalFourierInv spectrum) := by
  rw [verticalFourierInv_eq_verticalFourier_neg]
  exact (measurable_verticalFourier hspectrum).comp (measurable_fst.prodMk measurable_snd.neg)

theorem aemeasurable_verticalFourierInv {spectrum : ℝ × ℝ → ℂ}
    (hspectrum : AEMeasurable spectrum volume) :
    AEMeasurable (verticalFourierInv spectrum) volume := by
  rw [verticalFourierInv_eq_verticalFourier_neg]
  have hreflection : MeasurePreserving (fun point : ℝ × ℝ ↦ (point.1, -point.2)) volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_neg (volume : Measure ℝ))
  exact (aemeasurable_verticalFourier hspectrum).comp_quasiMeasurePreserving
    hreflection.quasiMeasurePreserving

theorem hasVerticalSpectrum_verticalFourierInv_of_ae_integrable {spectrum : ℝ × ℝ → ℂ}
    (hspectrum : MemLp spectrum 2 volume)
    (hsections : ∀ᵐ coord : ℝ ∂volume, Integrable (fun freq : ℝ ↦ spectrum (coord, freq))) :
    HasVerticalSpectrum (verticalFourierInv spectrum) spectrum := by
  filter_upwards [hspectrum.prod_right_ae_two, hsections] with coord hmem hint
  let sectionLp : Lp (α := ℝ) ℂ 2 volume := hmem.toLp _
  let inverse : Lp (α := ℝ) ℂ 2 volume := 𝓕⁻ sectionLp
  have heq : (inverse : ℝ → ℂ) =ᵐ[volume] fun ord ↦ verticalFourierInv spectrum (coord, ord) :=
    hmem.fourierInv_toLp_ae_eq hint
  have hin := (Lp.memLp inverse).ae_eq heq
  refine ⟨hin, hmem, ?_⟩
  rw [← (Lp.memLp inverse).toLp_congr hin heq, Lp.toLp_coeFn]
  exact LinearIsometryEquiv.apply_symm_apply (Lp.fourierTransformₗᵢ ℝ ℂ) sectionLp

theorem memLp_verticalFourierInv_of_ae_integrable {spectrum : ℝ × ℝ → ℂ}
    (hspectrum : MemLp spectrum 2 volume)
    (hsections : ∀ᵐ coord : ℝ ∂volume, Integrable (fun freq : ℝ ↦ spectrum (coord, freq))) :
    MemLp (verticalFourierInv spectrum) 2 volume := by
  have hmeas := (aemeasurable_verticalFourierInv hspectrum.aemeasurable).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [← (hasVerticalSpectrum_verticalFourierInv_of_ae_integrable
    hspectrum hsections).eLpNorm_eq hmeas hspectrum.aemeasurable.aestronglyMeasurable]
  exact hspectrum.eLpNorm_lt_top

theorem hasVerticalSpectrum_verticalFourierInv {spectrum : ℝ × ℝ → ℂ}
    (hspectrum : MemLp spectrum 2 volume) (hintegrable : Integrable spectrum) :
    HasVerticalSpectrum (verticalFourierInv spectrum) spectrum :=
  hasVerticalSpectrum_verticalFourierInv_of_ae_integrable hspectrum hintegrable.prod_right_ae

theorem memLp_verticalFourierInv {spectrum : ℝ × ℝ → ℂ}
    (hspectrum : MemLp spectrum 2 volume) (hintegrable : Integrable spectrum) :
    MemLp (verticalFourierInv spectrum) 2 volume :=
  memLp_verticalFourierInv_of_ae_integrable hspectrum hintegrable.prod_right_ae

end Erdos352
