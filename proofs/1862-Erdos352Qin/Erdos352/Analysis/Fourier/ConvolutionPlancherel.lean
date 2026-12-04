/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Erdos352.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Group.Measure

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ENNReal FourierTransform NNReal RealInnerProductSpace
open scoped Convolution

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem MemLp.eLpNorm_fourierInv_eq {input : E → ℂ} (hinput : MemLp input 2 volume)
    (hint : Integrable input) : eLpNorm (𝓕⁻ input) 2 volume = eLpNorm input 2 volume := by
  let inputLp := hinput.toLp input
  have heq := hinput.fourierInv_toLp_ae_eq hint
  have hnorm : ‖𝓕⁻ inputLp‖ₑ = ‖inputLp‖ₑ :=
    (Lp.fourierTransformₗᵢ E ℂ).symm.toLinearIsometry.enorm_map inputLp
  rw [← eLpNorm_congr_ae heq, ← Lp.enorm_def, hnorm, Lp.enorm_def]
  exact eLpNorm_congr_ae hinput.coeFn_toLp

theorem MemLp.eLpNorm_fourier_eq {input : E → ℂ} (hinput : MemLp input 2 volume)
    (hint : Integrable input) : eLpNorm (𝓕 input) 2 volume = eLpNorm input 2 volume := by
  have hinv := hinput.fourierInv_toLp_ae_eq hint
  have hmeas := ((Lp.memLp _).ae_eq hinv).aestronglyMeasurable
  have hneg := eLpNorm_comp_measurePreserving (p := 2) hmeas
    (Measure.measurePreserving_neg (volume : Measure E))
  have heq : (𝓕⁻ input) ∘ Neg.neg = 𝓕 input := by
    funext point
    simp [Real.fourierInv_eq_fourier_neg]
  rw [heq] at hneg
  exact hneg.trans (hinput.eLpNorm_fourierInv_eq hint)

theorem eLpNorm_integral_mul_sub_le_of_fourier_bound {kernel input : E → ℂ}
    (hkernel : Integrable kernel) (hinput : Integrable input) (hinputLp : MemLp input 2 volume)
    (hcontinuous : Continuous kernel) (hbounded : BddAbove (range fun point ↦ ‖kernel point‖))
    {bound : ℝ≥0} (hbound : ∀ freq, ‖𝓕 kernel freq‖ ≤ bound)
    (hcompact : HasCompactSupport (𝓕 kernel)) :
    eLpNorm (fun position ↦ ∫ offset, kernel offset * input (position - offset)) 2 volume ≤
      (bound : ℝ≥0∞) * eLpNorm input 2 volume := by
  let symbol := 𝓕 kernel
  let spectrum := 𝓕 input
  have hsymbol : Continuous symbol :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hkernel
  have hspectrum : Continuous spectrum :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hinput
  have hmeas : AEStronglyMeasurable (symbol * spectrum) volume :=
    (hsymbol.mul hspectrum).aestronglyMeasurable
  have hproductInt : Integrable (symbol * spectrum) :=
    (hsymbol.mul hspectrum).integrable_of_hasCompactSupport hcompact.mul_right
  have hproductBound : eLpNorm (symbol * spectrum) 2 volume ≤
      (bound : ℝ≥0∞) * eLpNorm input 2 volume := by
    rw [← hinputLp.eLpNorm_fourier_eq hinput]
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := bound) ?_ 2
    exact Eventually.of_forall fun freq ↦ by
      rw [Pi.mul_apply, nnnorm_mul]
      exact mul_le_mul_left (by exact_mod_cast hbound freq) _
  have hproductLp : MemLp (symbol * spectrum) 2 volume :=
    ⟨hmeas, hproductBound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hinputLp.eLpNorm_lt_top)⟩
  let conv := (kernel ⋆[mul ℂ ℂ] input)
  have hconvInt : Integrable conv := hkernel.integrable_convolution _ hinput
  have hconvCont : Continuous conv :=
    hbounded.continuous_convolution_left_of_integrable _ hcontinuous hinput
  have hconvFT : 𝓕 conv = symbol * spectrum :=
    funext (Real.fourier_mul_convolution_eq hkernel hinput)
  have heq := hconvCont.fourierInv_fourier_eq hconvInt (hconvFT.symm ▸ hproductInt)
  rw [hconvFT] at heq
  change eLpNorm conv 2 volume ≤ _
  rw [← heq, hproductLp.eLpNorm_fourierInv_eq hproductInt]
  exact hproductBound

end MeasureTheory
