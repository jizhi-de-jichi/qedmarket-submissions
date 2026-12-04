module

public import Mathlib.Analysis.Fourier.LpSpace

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform

public section

open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap

namespace MeasureTheory

theorem MemLp.fourierInv_toLp_ae_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {input : E → ℂ} (hinput : MemLp input 2 volume) (hintegrable : Integrable input) :
    ((𝓕⁻ (hinput.toLp input) : Lp (α := E) ℂ 2 volume) : E → ℂ) =ᵐ[volume] 𝓕⁻ input := by
  let inputLp : Lp (α := E) ℂ 2 volume := hinput.toLp input
  have hleft : LocallyIntegrable ((𝓕⁻ inputLp : Lp (α := E) ℂ 2 volume) : E → ℂ) volume :=
    (Lp.memLp (𝓕⁻ inputLp)).locallyIntegrable (by norm_num)
  have hcontinuous : Continuous (fun pair : E × E ↦ (-innerₗ E) pair.1 pair.2) := by
    simpa only [LinearMap.neg_apply, innerₗ_apply_apply, Function.comp_def] using
      continuous_neg.comp (continuous_inner : Continuous fun pair : E × E ↦ ⟪pair.1, pair.2⟫)
  have hright : LocallyIntegrable (𝓕⁻ input) volume :=
    (VectorFourier.fourierIntegral_continuous (e := Real.fourierChar) (L := -innerₗ E)
      Real.continuous_fourierChar hcontinuous hintegrable).locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hleft hright ?_
  intro test hsmooth hcompact
  have hcompact' : HasCompactSupport (fun value ↦ (test value : ℂ)) :=
    hcompact.comp_left (g := fun value : ℝ ↦ (value : ℂ)) rfl
  have hsmooth' : ContDiff ℝ ∞ (fun value ↦ (test value : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.contDiff.comp hsmooth
  let testSchwartz : 𝓢(E, ℂ) := hcompact'.toSchwartzMap hsmooth'
  have htest : (testSchwartz : E → ℂ) = fun value ↦ (test value : ℂ) := rfl
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -innerₗ E) (e := Real.fourierChar) (μ := volume) (ν := volume)
    Real.continuous_fourierChar hcontinuous testSchwartz.integrable hintegrable
  calc
    ∫ point, test point • ((𝓕⁻ inputLp : Lp (α := E) ℂ 2 volume) : E → ℂ) point
        = ((𝓕⁻ inputLp : Lp (α := E) ℂ 2 volume) : 𝓢'(E, ℂ)) testSchwartz := by
          rw [Lp.toTemperedDistribution_apply]
          simp only [htest, Complex.real_smul, smul_eq_mul]
    _ = (𝓕⁻ (inputLp : 𝓢'(E, ℂ))) testSchwartz := by
          rw [← Lp.fourierInv_toTemperedDistribution_eq]
    _ = (inputLp : 𝓢'(E, ℂ)) (𝓕⁻ testSchwartz) :=
          TemperedDistribution.fourierInv_apply _ _
    _ = ∫ point, ((𝓕⁻ testSchwartz : 𝓢(E, ℂ)) : E → ℂ) point • input point := by
          rw [Lp.toTemperedDistribution_apply]
          apply integral_congr_ae
          filter_upwards [hinput.coeFn_toLp] with point hpoint
          rw [hpoint]
    _ = ∫ point, test point • 𝓕⁻ input point := by
          rw [SchwartzMap.fourierInv_coe]
          change (∫ point, VectorFourier.fourierIntegral Real.fourierChar volume
            (-innerₗ E) testSchwartz point • input point) = _
          rw [hflip, htest]
          apply integral_congr_ae
          filter_upwards with point
          rw [Complex.real_smul, Real.fourierInv_eq]
          congr 1
          simp only [VectorFourier.fourierIntegral, LinearMap.flip_apply,
            LinearMap.neg_apply, innerₗ_apply_apply, neg_neg, real_inner_comm]

end MeasureTheory
