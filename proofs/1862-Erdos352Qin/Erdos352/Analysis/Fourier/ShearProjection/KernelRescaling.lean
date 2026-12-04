module

public import Erdos352.Analysis.Fourier.ShearProjection.LocalizedKernel

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

public section

open Filter MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace

namespace Erdos352

theorem fourierInv_localizedShearProjectionMultiplier_eq_integral
    {cutoff extend : ℝ × (ℝ × ℝ) → ℝ}
    (hextend : EqOn extend (fun point ↦ (point.1 - point.2.1 / point.2.2)⁻¹) (tsupport cutoff))
    (coord carrier : ℝ) {radius : ℝ} (hradius : 0 < radius)
    (displacement : EuclideanSpace ℝ (Fin 2)) :
    (𝓕⁻ (localizedShearProjectionMultiplier cutoff coord carrier radius)) displacement =
      radius ^ 2 • ∫ freq : EuclideanSpace ℝ (Fin 2),
        let point := (coord, (freq 0, freq 1))
        let phase (extra : ℝ) := 2 * Real.pi * radius *
          (⟪freq, displacement⟫ - (extra * freq 1 + carrier / radius) * extend point)
        (cutoff point : ℂ) *
          (Complex.exp ((phase 1 : ℂ) * Complex.I) - Complex.exp ((phase 0 : ℂ) * Complex.I)) := by
  let integrand : EuclideanSpace ℝ (Fin 2) → ℂ := fun freq ↦
    Complex.exp ((↑(2 * Real.pi * ⟪freq, displacement⟫) : ℂ) * Complex.I) *
      localizedShearProjectionMultiplier cutoff coord carrier radius freq
  have hchange := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun freq : EuclideanSpace ℝ (Fin 2) ↦ integrand (radius • freq)) hradius.le
  rw [finrank_euclideanSpace_fin] at hchange
  simp only [smul_smul, mul_inv_cancel₀ hradius.ne', one_smul] at hchange
  rw [Real.fourierInv_eq']
  change (∫ freq, integrand freq) = _
  rw [hchange]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun freq ↦ ?_
  let point := (coord, (freq 0, freq 1))
  have hscaleTau : (radius • freq) 0 / radius = freq 0 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [mul_comm, mul_div_cancel_right₀ _ hradius.ne']
  have hscaleXi : (radius • freq) 1 / radius = freq 1 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [mul_comm, mul_div_cancel_right₀ _ hradius.ne']
  unfold integrand localizedShearProjectionMultiplier
  dsimp only
  rw [hscaleTau, hscaleXi]
  by_cases hz : cutoff point = 0
  · simp [point] at hz
    simp [hz]
  have hpoint : point ∈ tsupport cutoff := subset_closure hz
  have heq : extend point = (coord - freq 0 / freq 1)⁻¹ := hextend hpoint
  have hratio : (radius • freq) 0 / (radius • freq) 1 = freq 0 / freq 1 := by
    rw [← hscaleTau, ← hscaleXi, div_div_div_cancel_right₀ hradius.ne']
  have hphase (extra : ℝ) :
      Complex.exp ((↑(2 * Real.pi * (radius * ⟪freq, displacement⟫)) : ℂ) * Complex.I) *
          Complex.exp ((↑(-2 * Real.pi * (extra * (radius * freq 1) + carrier) /
            (coord - freq 0 / freq 1)) : ℂ) * Complex.I) =
        Complex.exp ((↑(2 * Real.pi * radius * (⟪freq, displacement⟫ -
          (extra * freq 1 + carrier / radius) * extend point)) : ℂ) * Complex.I) := by
    have hfactor : radius * (extra * freq 1 + carrier / radius) =
        extra * (radius * freq 1) + carrier := by
      rw [mul_add, mul_comm radius (carrier / radius), div_mul_cancel₀ _ hradius.ne', mul_left_comm]
    have hreal : 2 * Real.pi * (radius * ⟪freq, displacement⟫) +
        -2 * Real.pi * (extra * (radius * freq 1) + carrier) / (coord - freq 0 / freq 1) =
      2 * Real.pi * radius * (⟪freq, displacement⟫ -
        (extra * freq 1 + carrier / radius) * extend point) := by
      rw [heq, ← hfactor]
      simp only [div_eq_mul_inv]
      ring
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hreal]
  have hone := hphase 1
  have hzero := hphase 0
  simp only [one_mul] at hone
  simp only [zero_mul, zero_add] at hzero
  rw [real_inner_smul_left]
  unfold modulatedShearProjectionMultiplier
  rw [hratio]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [mul_left_comm, mul_sub, hone, hzero]
  simp only [point, one_mul, zero_mul, zero_add]

end Erdos352
