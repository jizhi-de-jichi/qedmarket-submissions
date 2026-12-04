module

public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.MeasureTheory.Integral.Prod

public section

open Filter MeasureTheory
open scoped FourierTransform RealInnerProductSpace

namespace Real

theorem fourierInv_mul_fourier_eq_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {spectrum kernel : E → ℂ} (hspectrum : Integrable spectrum) (hkernel : Integrable kernel)
    (position : E) :
    (𝓕⁻ (fun freq ↦ (𝓕 kernel freq) * spectrum freq)) position =
      ∫ offset : E, kernel offset * (𝓕⁻ spectrum (position - offset)) := by
  let phase : E × E → ℂ := fun point ↦
    Complex.exp ((↑(2 * Real.pi * ⟪point.2, position - point.1⟫) : ℂ) * Complex.I)
  let integrand : E × E → ℂ := fun point ↦ kernel point.1 * (phase point * spectrum point.2)
  have hmeas : Measurable phase := by
    dsimp only [phase]
    fun_prop
  have hprod := hkernel.mul_prod hspectrum
  have hint : Integrable integrand ((volume : Measure E).prod volume) := by
    apply hprod.mono
    · rw [show integrand = phase * (fun point ↦ kernel point.1 * spectrum point.2) from
        funext fun point ↦ mul_left_comm (kernel point.1) (phase point) (spectrum point.2)]
      exact hmeas.aestronglyMeasurable.mul hprod.aestronglyMeasurable
    · refine Eventually.of_forall fun point ↦ ?_
      simp only [integrand, phase, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  have horigin (freq offset : E) :
      Complex.exp ((↑(2 * Real.pi * ⟪freq, position⟫) : ℂ) * Complex.I) *
        Complex.exp ((↑(-2 * Real.pi * ⟪offset, freq⟫) : ℂ) * Complex.I) =
          phase (offset, freq) := by
    rw [← Complex.exp_add]
    unfold phase
    rw [inner_sub_right, real_inner_comm offset freq]
    push_cast
    congr 1
    ring
  calc
    _ = ∫ freq : E, ∫ offset : E, integrand (offset, freq) := by
      simp only [fourierInv_eq', fourier_eq', smul_eq_mul, ← integral_mul_const,
        ← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun freq ↦ integral_congr_ae ?_
      refine Eventually.of_forall fun offset ↦ ?_
      dsimp only [integrand]
      rw [← horigin]
      ring
    _ = ∫ offset : E, ∫ freq : E, integrand (offset, freq) :=
      (integral_prod_symm _ hint).symm.trans (integral_prod _ hint)
    _ = _ := by
      simp only [integrand, phase, fourierInv_eq', smul_eq_mul, integral_const_mul]

end Real
