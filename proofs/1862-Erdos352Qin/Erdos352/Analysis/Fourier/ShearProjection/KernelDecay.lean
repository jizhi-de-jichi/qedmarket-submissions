module

public import Erdos352.Analysis.Fourier.ShearProjection.Cutoff

import Erdos352.Analysis.Fourier.ShearProjection.KernelRescaling
import Erdos352.Analysis.Fourier.NonstationaryPhasePlane
import Erdos352.Analysis.GeometricMeasure.PlaneCoordinates
import Mathlib.Analysis.Real.Pi.Bounds

public section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform RealInnerProductSpace

namespace Erdos352

private theorem norm_le_two_mul_norm_coordinates (vector : EuclideanSpace ℝ (Fin 2)) :
    ‖vector‖ ≤ 2 * ‖(vector 0, vector 1)‖ := by
  have hfirst : ‖vector 0‖ ≤ ‖(vector 0, vector 1)‖ := le_max_left _ _
  have hsecond : ‖vector 1‖ ≤ ‖(vector 0, vector 1)‖ := le_max_right _ _
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
  calc
    _ ≤ ‖(vector 0, vector 1)‖ ^ 2 + ‖(vector 0, vector 1)‖ ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg ‖(vector 0, vector 1)‖]

theorem IsShearProjectionCutoff.exists_norm_fourierInv_localizedShearProjectionMultiplier_le
    {upper : ℝ} {cutoff : ℝ × (ℝ × ℝ) → ℝ} (hcutoff : IsShearProjectionCutoff upper cutoff) :
    ∃ displacementBound constant : ℝ, 0 ≤ displacementBound ∧ 0 ≤ constant ∧
      ∀ coord carrier radius : ℝ, |coord| ≤ upper → 1 ≤ radius → |carrier| ≤ 3 * radius →
        ∀ displacement : EuclideanSpace ℝ (Fin 2), displacementBound ≤ ‖displacement‖ →
          ‖(𝓕⁻ (localizedShearProjectionMultiplier cutoff coord carrier radius)) displacement‖ ≤
            constant / (1 + ‖displacement‖) ^ (3 : ℕ) := by
  obtain ⟨extend, hextendDiff, hextend⟩ := hcutoff.exists_contDiff_inv_gap_eqOn_tsupport
  let parameters := Icc (-upper) upper ×ˢ (Icc (-3 : ℝ) 3 ×ˢ Icc (0 : ℝ) 1)
  let coordinates (point : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)) := (point.1.1, point.2)
  let amplitude (point : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)) := (cutoff (coordinates point) : ℂ)
  let perturbation (point : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)) :=
    -(point.1.2.2 * point.2.2 + point.1.2.1) * extend (coordinates point)
  have hparameters : IsCompact parameters := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcoordDiff : ContDiff ℝ ∞ coordinates := by dsimp [coordinates]; fun_prop
  have hA : ContDiff ℝ ∞ amplitude :=
    Complex.ofRealCLM.contDiff.comp (hcutoff.1.comp hcoordDiff)
  have hG : ContDiff ℝ ∞ perturbation := by
    have he := hextendDiff.comp hcoordDiff
    dsimp only [perturbation]
    fun_prop (disch := assumption)
  obtain ⟨bound, hbound⟩ :=
    ((hcutoff.2.1.image continuous_snd).image continuous_norm).bddAbove
  have hbox (param : ℝ × (ℝ × ℝ)) (point : ℝ × ℝ) (hne : amplitude (param, point) ≠ 0) :
      |point.1| ≤ max 0 bound ∧ |point.2| ≤ max 0 bound := by
    have hmem : (param.1, point) ∈ tsupport cutoff := by
      apply subset_closure
      intro hz
      exact hne (by simp [amplitude, coordinates, hz])
    have hn := (hbound (mem_image_of_mem _ (mem_image_of_mem _ hmem))).trans (le_max_right 0 bound)
    simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using hn
  obtain ⟨ball, coefficient, hball, hcoefficient, hoscillatory⟩ :=
    exists_norm_integral_cexp_mul_le_of_contDiff_family_prod hparameters (le_max_left 0 bound)
      hA hG (fun param _ point hne ↦ hbox param point hne)
  refine ⟨max 1 (2 * ball), 128 * coefficient, (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _),
    by positivity, ?_⟩
  intro coord carrier radius hcoord hradius hcarrier displacement hdisplacement
  have hr : 0 < radius := by linarith
  let xy := (displacement 0, displacement 1)
  let scale := 2 * Real.pi * radius
  let param (extra : ℝ) : ℝ × (ℝ × ℝ) := (coord, (carrier / radius, extra))
  have hparam (extra : ℝ) (he : extra ∈ Icc (0 : ℝ) 1) : param extra ∈ parameters := by
    have hn : |carrier / radius| ≤ 3 := by
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
      exact hcarrier
    exact ⟨abs_le.mp hcoord, abs_le.mp hn, he⟩
  have hscale : radius ≤ scale := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three]) hr.le
  have hn : ‖displacement‖ ≤ 2 * ‖xy‖ := norm_le_two_mul_norm_coordinates displacement
  have hxy : 0 < ‖xy‖ := by linarith [(le_max_left 1 (2 * ball)).trans hdisplacement]
  have hnear : ball ≤ ‖xy‖ := by linarith [(le_max_right 1 (2 * ball)).trans hdisplacement]
  let integrand (extra : ℝ) (point : ℝ × ℝ) : ℂ :=
    Complex.exp ((↑(scale * (xy.1 * point.1 + xy.2 * point.2 +
      perturbation (param extra, point))) : ℂ) * Complex.I) * amplitude (param extra, point)
  have hI (extra : ℝ) : Integrable (integrand extra) := by
    have hAc : Continuous (fun point ↦ amplitude (param extra, point)) :=
      hA.continuous.comp (continuous_const.prodMk continuous_id)
    have hGc : Continuous (fun point ↦ perturbation (param extra, point)) :=
      hG.continuous.comp (continuous_const.prodMk continuous_id)
    have hc : Continuous (integrand extra) := by
      dsimp only [integrand]
      fun_prop (disch := assumption)
    let side := Icc (-(max 0 bound)) (max 0 bound)
    have hs : Function.support (integrand extra) ⊆ side ×ˢ side := by
      intro point hp
      have hne : amplitude (param extra, point) ≠ 0 := by
        intro hz
        exact hp (by simp [integrand, hz])
      exact ⟨abs_le.mp (hbox _ _ hne).1, abs_le.mp (hbox _ _ hne).2⟩
    exact hc.integrable_of_hasCompactSupport ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      isClosed_closure (closure_minimal hs (isClosed_Icc.prod isClosed_Icc)))
  have hinner (point : ℝ × ℝ) : ⟪planeEquiv point, displacement⟫ =
      xy.1 * point.1 + xy.2 * point.2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    rfl
  have hfst (point : ℝ × ℝ) : planeEquiv point 0 = point.1 := rfl
  have hsnd (point : ℝ × ℝ) : planeEquiv point 1 = point.2 := rfl
  have hkernel :
      (𝓕⁻ (localizedShearProjectionMultiplier cutoff coord carrier radius)) displacement =
      radius ^ 2 • ((∫ point, integrand 1 point) - ∫ point, integrand 0 point) := by
    rw [fourierInv_localizedShearProjectionMultiplier_eq_integral hextend coord carrier hr,
      ← integral_sub (hI 1) (hI 0), ← measurePreserving_planeEquiv.integral_comp']
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun point ↦ ?_
    simp only [hinner, hfst, hsnd, integrand, scale, amplitude, perturbation, coordinates, param,
      one_mul, zero_mul, zero_add, sub_eq_add_neg, neg_mul, mul_add, mul_neg,
      mul_comm (Complex.exp _)]
  rw [hkernel, norm_smul, Real.norm_of_nonneg (sq_nonneg radius)]
  have hO (extra : ℝ) (he : extra ∈ Icc (0 : ℝ) 1) :
      ‖∫ point, integrand extra point‖ ≤ coefficient / (scale * ‖xy‖) ^ (3 : ℕ) :=
    hoscillatory (param extra) (hparam extra he) scale (hr.trans_le hscale) xy hnear
  calc
    _ ≤ radius ^ 2 * (2 * (coefficient / (scale * ‖xy‖) ^ (3 : ℕ))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg radius)
      exact (norm_sub_le _ _).trans ((add_le_add (hO 1 (by norm_num))
        (hO 0 (by norm_num))).trans_eq (by ring))
    _ ≤ radius ^ 2 * (2 * (coefficient / (radius * ‖xy‖) ^ (3 : ℕ))) := by gcongr
    _ ≤ 2 * coefficient / ‖xy‖ ^ (3 : ℕ) := by
      rw [show radius ^ 2 * (2 * (coefficient / (radius * ‖xy‖) ^ (3 : ℕ))) =
        (2 * coefficient / ‖xy‖ ^ (3 : ℕ)) / radius from by
          field_simp [hr.ne', hxy.ne']]
      apply div_le_self (by positivity) hradius
    _ ≤ 128 * coefficient / (1 + ‖displacement‖) ^ (3 : ℕ) := by
      have hnd : 1 + ‖displacement‖ ≤ 4 * ‖xy‖ := by
        linarith [(le_max_left 1 (2 * ball)).trans hdisplacement]
      calc
        _ = 128 * coefficient / (4 * ‖xy‖) ^ (3 : ℕ) := by
          field_simp [hxy.ne']; ring
        _ ≤ _ := by gcongr

end Erdos352
