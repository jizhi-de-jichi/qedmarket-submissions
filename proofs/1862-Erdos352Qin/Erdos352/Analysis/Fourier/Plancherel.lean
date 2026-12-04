module

public import Mathlib.Analysis.Fourier.LpSpace

import Erdos352.Analysis.Integration.LpNorm
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform

public section

open MeasureTheory
open scoped MeasureTheory ContDiff ENNReal FourierTransform RealInnerProductSpace SchwartzMap

namespace MeasureTheory

theorem MemLp.fourier_toLp_ae_eq {input : ℝ → ℂ} (hinput : MemLp input 2 volume)
    (hintegrable : Integrable input) :
    ((𝓕 (hinput.toLp input) : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕 input := by
  let F : Lp (α := ℝ) ℂ 2 volume := hinput.toLp input
  have hleft : LocallyIntegrable ((𝓕 F : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) volume :=
    (Lp.memLp (𝓕 F)).locallyIntegrable (by norm_num)
  have hright : LocallyIntegrable (𝓕 input) volume :=
    (VectorFourier.fourierIntegral_continuous (e := Real.fourierChar) (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hintegrable).locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hleft hright ?_
  intro g hg_smooth hg_cpt
  have hGcpt : HasCompactSupport (fun value : ℝ ↦ (g value : ℂ)) :=
    hg_cpt.comp_left (g := fun value : ℝ ↦ (value : ℂ)) rfl
  have hGsmooth : ContDiff ℝ ∞ (fun value : ℝ ↦ (g value : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.contDiff.comp hg_smooth
  let G : 𝓢(ℝ, ℂ) := hGcpt.toSchwartzMap hGsmooth
  have hGfun : (G : ℝ → ℂ) = fun value ↦ (g value : ℂ) := rfl
  have hFG : (↑(𝓕 G : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = 𝓕 (fun value : ℝ ↦ (g value : ℂ)) := by
    rw [SchwartzMap.fourier_coe, hGfun]
  have hg_int : Integrable (fun value : ℝ ↦ (g value : ℂ)) volume := by
    simpa only [Function.comp_apply, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.integrable_comp
        (hg_smooth.continuous.integrable_of_hasCompactSupport hg_cpt)
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) (e := Real.fourierChar) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner hg_int hintegrable
  calc
    ∫ x, g x • ((𝓕 F : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) x
        = ((𝓕 F : Lp (α := ℝ) ℂ 2 volume) : 𝓢'(ℝ, ℂ)) G := by
          rw [Lp.toTemperedDistribution_apply]
          apply integral_congr_ae
          filter_upwards with x
          simp [G]
    _ = (𝓕 (F : 𝓢'(ℝ, ℂ))) G := by
          rw [← Lp.fourier_toTemperedDistribution_eq]
    _ = (F : 𝓢'(ℝ, ℂ)) (𝓕 G) := by
          rw [TemperedDistribution.fourier_apply]
    _ = ∫ x, ((𝓕 G : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x • input x := by
          rw [Lp.toTemperedDistribution_apply]
          apply integral_congr_ae
          filter_upwards [hinput.coeFn_toLp] with x hx
          rw [hx]
    _ = ∫ x, (g x : ℂ) • 𝓕 input x := by
          rw [hFG]
          calc
            ∫ x, (𝓕 (fun value : ℝ ↦ (g value : ℂ))) x • input x
                = ∫ x, (fun value : ℝ ↦ (g value : ℂ)) x •
                    VectorFourier.fourierIntegral Real.fourierChar volume
                      (innerₗ ℝ).flip input x := hflip
            _ = ∫ x, (g x : ℂ) • 𝓕 input x := by
                  apply integral_congr_ae
                  filter_upwards with x
                  rw [Real.fourier_eq]
                  simp only [VectorFourier.fourierIntegral, LinearMap.flip_apply,
                    innerₗ_apply_apply, real_inner_comm]
    _ = ∫ x, g x • 𝓕 input x := by
          apply integral_congr_ae
          filter_upwards with x
          simp

theorem Integrable.memLp_two_of_fourier {input : ℝ → ℂ} (hintegrable : Integrable input)
    (htransform : MemLp (𝓕 input) 2 volume) : MemLp input 2 volume := by
  let candidate : Lp (α := ℝ) ℂ 2 volume := 𝓕⁻ (htransform.toLp (𝓕 input))
  let inputL1 : Lp (α := ℝ) ℂ 1 volume := hintegrable.toL1 input
  have hfourier : 𝓕 (candidate : 𝓢'(ℝ, ℂ)) = 𝓕 (inputL1 : 𝓢'(ℝ, ℂ)) := by
    ext G
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) (e := Real.fourierChar) (μ := volume) (ν := volume)
      Real.continuous_fourierChar continuous_inner G.integrable hintegrable
    calc
      (𝓕 (candidate : 𝓢'(ℝ, ℂ))) G
          = ((𝓕 candidate : Lp (α := ℝ) ℂ 2 volume) : 𝓢'(ℝ, ℂ)) G := by
            rw [Lp.fourier_toTemperedDistribution_eq]
      _ = ((htransform.toLp (𝓕 input) : Lp (α := ℝ) ℂ 2 volume) : 𝓢'(ℝ, ℂ)) G := by
            rw [FourierTransform.fourier_fourierInv_eq (htransform.toLp (𝓕 input))]
      _ = ∫ x, (G : ℝ → ℂ) x • (htransform.toLp (𝓕 input) : ℝ → ℂ) x := by
            rw [Lp.toTemperedDistribution_apply]
      _ = ∫ x, (G : ℝ → ℂ) x • 𝓕 input x := by
            apply integral_congr_ae
            filter_upwards [htransform.coeFn_toLp] with x hx
            rw [hx]
      _ = ∫ x, (G : ℝ → ℂ) x •
            VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ).flip input x := by
            apply integral_congr_ae
            filter_upwards with x
            rw [Real.fourier_eq]
            simp only [VectorFourier.fourierIntegral, LinearMap.flip_apply,
              innerₗ_apply_apply, real_inner_comm]
      _ = ∫ x, (𝓕 (G : ℝ → ℂ)) x • input x := hflip.symm
      _ = ∫ x, ((𝓕 G : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x • (inputL1 : ℝ → ℂ) x := by
            rw [← SchwartzMap.fourier_coe]
            apply integral_congr_ae
            filter_upwards [hintegrable.coeFn_toL1] with x hx
            change ((𝓕 G : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x • input x =
              ((𝓕 G : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x • (hintegrable.toL1 input : ℝ → ℂ) x
            rw [hx]
      _ = (inputL1 : 𝓢'(ℝ, ℂ)) (𝓕 G) := by
            rw [Lp.toTemperedDistribution_apply]
      _ = (𝓕 (inputL1 : 𝓢'(ℝ, ℂ))) G := by
            rw [TemperedDistribution.fourier_apply]
  have hdist : (candidate : 𝓢'(ℝ, ℂ)) = (inputL1 : 𝓢'(ℝ, ℂ)) := by
    calc
      (candidate : 𝓢'(ℝ, ℂ)) = 𝓕⁻ (𝓕 (candidate : 𝓢'(ℝ, ℂ))) :=
        (FourierTransform.fourierInv_fourier_eq _).symm
      _ = 𝓕⁻ (𝓕 (inputL1 : 𝓢'(ℝ, ℂ))) := by rw [hfourier]
      _ = (inputL1 : 𝓢'(ℝ, ℂ)) := FourierTransform.fourierInv_fourier_eq _
  have hleft : LocallyIntegrable (candidate : ℝ → ℂ) volume :=
    (Lp.memLp candidate).locallyIntegrable (by norm_num)
  have hright : LocallyIntegrable input volume := hintegrable.locallyIntegrable
  have hae : (candidate : ℝ → ℂ) =ᵐ[volume] input := by
    refine ae_eq_of_integral_contDiff_smul_eq hleft hright ?_
    intro g hg_smooth hg_cpt
    have hGcpt : HasCompactSupport (fun v : ℝ ↦ (g v : ℂ)) :=
      hg_cpt.comp_left (g := fun v : ℝ ↦ (v : ℂ)) rfl
    have hGsmooth : ContDiff ℝ ∞ (fun v : ℝ ↦ (g v : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.contDiff.comp hg_smooth
    let G : 𝓢(ℝ, ℂ) := hGcpt.toSchwartzMap hGsmooth
    calc
      ∫ x, g x • (candidate : ℝ → ℂ) x
          = ∫ x, (G : ℝ → ℂ) x • (candidate : ℝ → ℂ) x := by
            apply integral_congr_ae
            filter_upwards with x
            simp [G]
      _ = (candidate : 𝓢'(ℝ, ℂ)) G := (Lp.toTemperedDistribution_apply candidate G).symm
      _ = (inputL1 : 𝓢'(ℝ, ℂ)) G := by rw [hdist]
      _ = ∫ x, (G : ℝ → ℂ) x • (inputL1 : ℝ → ℂ) x := Lp.toTemperedDistribution_apply inputL1 G
      _ = ∫ x, g x • input x := by
            apply integral_congr_ae
            filter_upwards [hintegrable.coeFn_toL1] with x hx
            change (G : ℝ → ℂ) x • (hintegrable.toL1 input : ℝ → ℂ) x = g x • input x
            rw [hx]
            simp [G]
  exact (Lp.memLp candidate).ae_eq hae

theorem MemLp.lintegral_sq_enorm_fourier_eq {input : ℝ → ℂ}
    (hinput : MemLp input 2 volume) (hintegrable : Integrable input) :
    (∫⁻ freq, ‖(𝓕 input) freq‖ₑ ^ 2) = ∫⁻ coord, ‖input coord‖ₑ ^ 2 := by
  let rep := hinput.toLp input
  let transform : Lp (α := ℝ) ℂ 2 volume := 𝓕 rep
  have htransform : (transform : ℝ → ℂ) =ᵐ[volume] 𝓕 input :=
    hinput.fourier_toLp_ae_eq hintegrable
  calc
    (∫⁻ freq, ‖(𝓕 input) freq‖ₑ ^ 2) = ∫⁻ freq, ‖transform freq‖ₑ ^ 2 :=
      lintegral_congr_ae (htransform.symm.mono fun _ heq ↦ by simp only [heq])
    _ = ‖transform‖ₑ ^ 2 := by
      rw [lintegral_sq_enorm_eq_eLpNorm_sq (Lp.aestronglyMeasurable transform), Lp.enorm_def]
    _ = ‖rep‖ₑ ^ 2 := by
      simp only [transform, ← ofReal_norm, Lp.norm_fourier_eq]
    _ = ∫⁻ coord, ‖input coord‖ₑ ^ 2 := by
      rw [lintegral_sq_enorm_eq_eLpNorm_sq hinput.aestronglyMeasurable,
        show ‖rep‖ₑ = eLpNorm input 2 volume from Lp.enorm_toLp hinput]

end MeasureTheory
