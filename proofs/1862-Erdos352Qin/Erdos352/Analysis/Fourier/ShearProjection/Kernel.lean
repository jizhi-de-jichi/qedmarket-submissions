/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.VerticalSmoothing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public section

open Filter MeasureTheory Topology

namespace Erdos352

@[expose] noncomputable def coarseProjectionKernel (ordinate : ℝ) : ℝ :=
  (2 / Real.pi) * (1 + ordinate ^ 2)⁻¹ ^ 2

private lemma continuous_inv_one_add_sq : Continuous (fun point : ℝ ↦ (1 + point ^ 2)⁻¹) := by
  exact (continuous_const.add (continuous_id.pow 2)).inv₀
    (fun point : ℝ ↦ (show (1 : ℝ) + point ^ 2 ≠ 0 by positivity))

theorem continuous_coarseProjectionKernel : Continuous coarseProjectionKernel := by
  unfold coarseProjectionKernel
  exact continuous_const.mul (continuous_inv_one_add_sq.pow 2)

private lemma integrable_inv_one_add_sq_sq : Integrable fun point : ℝ ↦ (1 + point ^ 2)⁻¹ ^ 2 := by
  apply integrable_inv_one_add_sq.mono_nonneg
  · exact (continuous_inv_one_add_sq.pow 2).aestronglyMeasurable
  · exact ae_of_all _ fun _ ↦ sq_nonneg _
  · refine ae_of_all _ fun point ↦ ?_
    have hle : (1 + point ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [sq_nonneg point])
    nlinarith [mul_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 1 + point ^ 2))
      (sub_nonneg.mpr hle)]

theorem integrable_coarseProjectionKernel : Integrable coarseProjectionKernel :=
  integrable_inv_one_add_sq_sq.const_mul _

theorem integrable_abs_mul_norm_coarseProjectionKernel :
    Integrable (fun point : ℝ ↦ |point| * ‖coarseProjectionKernel point‖) := by
  refine (integrable_inv_one_add_sq.const_mul (2 / Real.pi)).mono_nonneg
    ((continuous_abs.mul continuous_coarseProjectionKernel.norm).aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)) (ae_of_all _ fun point ↦ ?_)
  have hnonneg : 0 ≤ coarseProjectionKernel point := by
    unfold coarseProjectionKernel
    positivity
  rw [Real.norm_of_nonneg hnonneg, coarseProjectionKernel]
  have hdenom : 0 < 1 + point ^ 2 := by positivity
  have habs : |point| ≤ 1 + point ^ 2 := by
    nlinarith [sq_nonneg (|point| - 1 / 2), sq_abs point]
  calc
    _ = (2 / Real.pi) * ((|point| / (1 + point ^ 2)) * (1 + point ^ 2)⁻¹) := by
      ring
    _ ≤ _ := by
      have h := (div_le_one hdenom).mpr habs
      gcongr
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hdenom.le)

private lemma tendsto_div_one_add_sq {filter : Filter ℝ}
    (hfilter : Tendsto (fun point : ℝ ↦ point⁻¹) filter (𝓝 0)) :
    Tendsto (fun point : ℝ ↦ point / (1 + point ^ 2)) filter (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero (g := fun point : ℝ ↦ |point⁻¹|) (fun _ ↦ dist_nonneg) (fun point ↦ ?_) ?_
  · have hdenom : 0 < 1 + point ^ 2 := by positivity
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hdenom, abs_inv]
    by_cases hpoint : point = 0
    · simp [hpoint]
    · rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (abs_pos.mpr hpoint)]
      nlinarith [sq_abs point]
  · simpa only [abs_zero, Function.comp_def] using
      continuous_abs.continuousAt.tendsto.comp hfilter

theorem integral_coarseProjectionKernel : ∫ point, coarseProjectionKernel point = 1 := by
  have hderiv (point : ℝ) : HasDerivAt (fun x : ℝ ↦ x / (1 + x ^ 2))
      (2 * (1 + point ^ 2)⁻¹ ^ 2 - (1 + point ^ 2)⁻¹) point := by
    have h := (hasDerivAt_id point).div ((hasDerivAt_pow 2 point).const_add 1)
      (by positivity : 1 + point ^ 2 ≠ 0)
    simp only [id_eq, Pi.div_def] at h
    refine h.congr_deriv ?_
    field_simp [show 1 + point ^ 2 ≠ 0 by positivity] <;> ring
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv
    ((integrable_inv_one_add_sq_sq.const_mul 2).sub integrable_inv_one_add_sq)
    (tendsto_div_one_add_sq tendsto_inv_atBot_zero) (tendsto_div_one_add_sq tendsto_inv_atTop_zero)
  rw [integral_sub (integrable_inv_one_add_sq_sq.const_mul 2) integrable_inv_one_add_sq,
    integral_const_mul, integral_univ_inv_one_add_sq, sub_self] at hzero
  change (∫ point : ℝ, (2 / Real.pi) * (1 + point ^ 2)⁻¹ ^ 2) = 1
  rw [integral_const_mul, div_mul_eq_mul_div, sub_eq_zero.mp hzero, div_self Real.pi_ne_zero]

theorem coarseProjectionKernel_pos (ordinate : ℝ) : 0 < coarseProjectionKernel ordinate := by
  unfold coarseProjectionKernel
  positivity

theorem coarseProjectionKernel_nonneg (ordinate : ℝ) : 0 ≤ coarseProjectionKernel ordinate :=
  (coarseProjectionKernel_pos ordinate).le

theorem coarseProjectionKernel_add_le {ordinate shift bound : ℝ}
    (hshift : |shift| ≤ bound) :
    coarseProjectionKernel (ordinate + shift) ≤
      (2 * (1 + bound ^ 2)) ^ 2 * coarseProjectionKernel ordinate := by
  have hshiftSq : shift ^ 2 ≤ bound ^ 2 := by
    nlinarith [sq_abs shift, abs_nonneg shift]
  have hsq : ordinate ^ 2 ≤ 2 * (ordinate + shift) ^ 2 + 2 * shift ^ 2 := by
    nlinarith [sq_nonneg (ordinate + 2 * shift)]
  have hdenom : 1 + ordinate ^ 2 ≤ 2 * (1 + bound ^ 2) * (1 + (ordinate + shift) ^ 2) := by
    nlinarith [sq_nonneg bound, sq_nonneg (ordinate + shift)]
  have hleftPos : 0 < 1 + ordinate ^ 2 := by positivity
  have hrightPos : 0 < 1 + (ordinate + shift) ^ 2 := by positivity
  have hfactorPos : 0 < 2 * (1 + bound ^ 2) := by positivity
  have hinvMul : (2 * (1 + bound ^ 2) * (1 + (ordinate + shift) ^ 2))⁻¹ ≤
      (1 + ordinate ^ 2)⁻¹ :=
    (inv_le_inv₀ (by positivity) hleftPos).mpr hdenom
  have hinv : (1 + (ordinate + shift) ^ 2)⁻¹ ≤
      2 * (1 + bound ^ 2) * (1 + ordinate ^ 2)⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left hinvMul hfactorPos.le
    rwa [mul_inv_rev, mul_comm (1 + (ordinate + shift) ^ 2)⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hfactorPos.ne', one_mul] at hmul
  have hsqInv : (1 + (ordinate + shift) ^ 2)⁻¹ ^ 2 ≤
      (2 * (1 + bound ^ 2)) ^ 2 * (1 + ordinate ^ 2)⁻¹ ^ 2 := by
    calc
      (1 + (ordinate + shift) ^ 2)⁻¹ ^ 2
          ≤ (2 * (1 + bound ^ 2) * (1 + ordinate ^ 2)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr hrightPos.le) hinv 2
      _ = (2 * (1 + bound ^ 2)) ^ 2 * (1 + ordinate ^ 2)⁻¹ ^ 2 := mul_pow _ _ 2
  unfold coarseProjectionKernel
  calc
    (2 / Real.pi) * (1 + (ordinate + shift) ^ 2)⁻¹ ^ 2
        ≤ (2 / Real.pi) * ((2 * (1 + bound ^ 2)) ^ 2 * (1 + ordinate ^ 2)⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left hsqInv (by positivity)
    _ = (2 * (1 + bound ^ 2)) ^ 2 * ((2 / Real.pi) * (1 + ordinate ^ 2)⁻¹ ^ 2) := by ring

theorem coarseProjectionKernel_sub_le {ordinate shift bound : ℝ}
    (hshift : |shift| ≤ bound) :
    coarseProjectionKernel (ordinate - shift) ≤
      (2 * (1 + bound ^ 2)) ^ 2 * coarseProjectionKernel ordinate := by
  simpa only [sub_eq_add_neg] using coarseProjectionKernel_add_le (abs_neg shift ▸ hshift)

theorem coarseProjectionKernel_le_of_abs_sub_le {target ordinate bound : ℝ}
    (hdist : |target - ordinate| ≤ bound) :
    coarseProjectionKernel target ≤
      (2 * (1 + bound ^ 2)) ^ 2 * coarseProjectionKernel ordinate := by
  simpa only [add_sub_cancel] using
    coarseProjectionKernel_add_le (ordinate := ordinate) hdist

private lemma integrable_coarseProjectionKernel_sub_mul {sectionFn : ℝ → ℝ}
    (hsection : Integrable sectionFn) (ordinate : ℝ) :
    Integrable (fun point : ℝ ↦ coarseProjectionKernel (ordinate - point) * sectionFn point) := by
  refine hsection.bdd_mul (c := 2 / Real.pi) ?_ (ae_of_all _ fun point ↦ ?_)
  · exact (continuous_coarseProjectionKernel.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (coarseProjectionKernel_nonneg _)]
    unfold coarseProjectionKernel
    have hinv : (1 + (ordinate - point) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [sq_nonneg (ordinate - point)])
    have hinvSq : (1 + (ordinate - point) ^ 2)⁻¹ ^ 2 ≤ 1 := by
      nlinarith [inv_nonneg.mpr (by positivity : 0 ≤ 1 + (ordinate - point) ^ 2), hinv]
    exact mul_le_of_le_one_right (by positivity) hinvSq

private lemma norm_verticalSmoothing_coarseProjectionKernel_norm_eq
    (input : ℝ × ℝ → ℂ) (coord ordinate : ℝ) :
    ‖verticalSmoothing coarseProjectionKernel (fun point ↦ (‖input point‖ : ℂ))
        (coord, ordinate)‖ =
      ∫ point : ℝ, coarseProjectionKernel (ordinate - point) * ‖input (coord, point)‖ := by
  have hreal : verticalSmoothing coarseProjectionKernel (fun point ↦ (‖input point‖ : ℂ))
      (coord, ordinate) =
      ((∫ point : ℝ, coarseProjectionKernel (ordinate - point) * ‖input (coord, point)‖ : ℝ) :
        ℂ) := by
    simp only [verticalSmoothing, ← Complex.ofReal_mul, integral_complex_ofReal]
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg]
  exact integral_nonneg fun _ ↦ mul_nonneg (coarseProjectionKernel_nonneg _) (norm_nonneg _)

theorem norm_verticalSmoothing_coarseProjectionKernel_add_le {input : ℝ × ℝ → ℂ}
    {coord ordinate shift bound : ℝ}
    (hsection : Integrable (fun point : ℝ ↦ input (coord, point)))
    (hshift : |shift| ≤ bound) :
    ‖verticalSmoothing coarseProjectionKernel input (coord, ordinate + shift)‖ ≤
      (2 * (1 + bound ^ 2)) ^ 2 *
        ‖verticalSmoothing coarseProjectionKernel (fun point ↦ (‖input point‖ : ℂ))
          (coord, ordinate)‖ := by
  have hleft : Integrable (fun point : ℝ ↦
      coarseProjectionKernel ((ordinate + shift) - point) * ‖input (coord, point)‖) :=
    integrable_coarseProjectionKernel_sub_mul hsection.norm (ordinate + shift)
  have hright : Integrable (fun point : ℝ ↦
      (2 * (1 + bound ^ 2)) ^ 2 *
        (coarseProjectionKernel (ordinate - point) * ‖input (coord, point)‖)) :=
    (integrable_coarseProjectionKernel_sub_mul hsection.norm ordinate).const_mul _
  calc
    ‖verticalSmoothing coarseProjectionKernel input (coord, ordinate + shift)‖
        ≤ ∫ point : ℝ,
            ‖(coarseProjectionKernel ((ordinate + shift) - point) : ℂ) * input (coord, point)‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ point : ℝ,
          coarseProjectionKernel ((ordinate + shift) - point) * ‖input (coord, point)‖ := by
      refine integral_congr_ae (ae_of_all _ fun point ↦ ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (coarseProjectionKernel_nonneg _)]
    _ ≤ ∫ point : ℝ, (2 * (1 + bound ^ 2)) ^ 2 *
          (coarseProjectionKernel (ordinate - point) * ‖input (coord, point)‖) := by
      refine integral_mono hleft hright fun point ↦ ?_
      rw [add_sub_right_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (coarseProjectionKernel_add_le hshift) (norm_nonneg _)
    _ = (2 * (1 + bound ^ 2)) ^ 2 *
          ∫ point : ℝ, coarseProjectionKernel (ordinate - point) * ‖input (coord, point)‖ :=
      integral_const_mul _ _
    _ = (2 * (1 + bound ^ 2)) ^ 2 *
          ‖verticalSmoothing coarseProjectionKernel (fun point ↦ (‖input point‖ : ℂ))
            (coord, ordinate)‖ := by
      rw [norm_verticalSmoothing_coarseProjectionKernel_norm_eq]

theorem norm_verticalSmoothing_ofReal_coarseProjectionKernel_add_le {input : ℝ × ℝ → ℝ}
    {coord ordinate shift bound : ℝ}
    (hsection : Integrable (fun point : ℝ ↦ input (coord, point)))
    (hnonneg : ∀ᵐ point : ℝ ∂volume, 0 ≤ input (coord, point))
    (hshift : |shift| ≤ bound) :
    ‖verticalSmoothing coarseProjectionKernel (fun point ↦ (input point : ℂ))
        (coord, ordinate + shift)‖ ≤
      (2 * (1 + bound ^ 2)) ^ 2 *
        ‖verticalSmoothing coarseProjectionKernel (fun point ↦ (input point : ℂ))
          (coord, ordinate)‖ := by
  have hcomp : Integrable (fun point : ℝ ↦ (input (coord, point) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hsection
  have hbound := norm_verticalSmoothing_coarseProjectionKernel_add_le
    (input := fun point ↦ (input point : ℂ)) (ordinate := ordinate) hcomp hshift
  have heq : verticalSmoothing coarseProjectionKernel
      (fun point ↦ (‖(input point : ℂ)‖ : ℂ)) (coord, ordinate) =
      verticalSmoothing coarseProjectionKernel (fun point ↦ (input point : ℂ))
        (coord, ordinate) := by
    refine integral_congr_ae (hnonneg.mono fun point hp ↦ ?_)
    dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg hp]
  simpa only [heq] using hbound

theorem norm_verticalSmoothing_ofReal_coarseProjectionKernel_le_of_abs_sub_le
    {input : ℝ × ℝ → ℝ} {coord target ordinate bound : ℝ}
    (hsection : Integrable (fun point : ℝ ↦ input (coord, point)))
    (hnonneg : ∀ᵐ point : ℝ ∂volume, 0 ≤ input (coord, point))
    (hdist : |target - ordinate| ≤ bound) :
    ‖verticalSmoothing coarseProjectionKernel (fun point ↦ (input point : ℂ))
        (coord, target)‖ ≤
      (2 * (1 + bound ^ 2)) ^ 2 *
        ‖verticalSmoothing coarseProjectionKernel (fun point ↦ (input point : ℂ))
          (coord, ordinate)‖ := by
  simpa only [add_sub_cancel] using
    norm_verticalSmoothing_ofReal_coarseProjectionKernel_add_le
      (ordinate := ordinate) hsection hnonneg hdist

end Erdos352
