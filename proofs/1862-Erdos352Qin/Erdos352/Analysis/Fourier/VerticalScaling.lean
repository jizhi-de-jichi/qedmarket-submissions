module

public import Erdos352.Analysis.Fourier.VerticalEnergy

import Erdos352.Analysis.Integration.AffineMaps
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.Tactic.FieldSimp

public section

open scoped ENNReal
open MeasureTheory

namespace Erdos352

theorem verticalEnergy_congr_ae (shift scale : ℝ) {left right : ℝ × ℝ → ℂ}
    (h : left =ᵐ[volume] right) :
    verticalEnergy shift scale left = verticalEnergy shift scale right := by
  unfold verticalEnergy
  refine lintegral_congr_ae ?_
  filter_upwards [verticalFourier_congr_ae h] with point hpoint
  rw [hpoint]

theorem verticalFourier_comp_affine (origin horizontal : ℝ) {stretch : ℝ}
    (hstretch : 0 < stretch) (input : ℝ × ℝ → ℂ) (point : ℝ × ℝ) :
    verticalFourier (fun coord ↦ input (origin + horizontal * coord.1, stretch * coord.2)) point =
      stretch⁻¹ • verticalFourier input (origin + horizontal * point.1, point.2 / stretch) := by
  let integrand (ordinate : ℝ) :=
    Complex.exp (↑(-2 * Real.pi * ordinate * (point.2 / stretch)) * Complex.I) •
      input (origin + horizontal * point.1, ordinate)
  have hcomp : (fun ordinate : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ordinate * point.2) *
      Complex.I) • input (origin + horizontal * point.1, stretch * ordinate)) =
      fun ordinate ↦ integrand (stretch * ordinate) := by
    funext ordinate
    have hphase : -2 * Real.pi * ordinate * point.2 =
        -2 * Real.pi * (stretch * ordinate) * (point.2 / stretch) := by
      field_simp [hstretch.ne']
    dsimp only [integrand]
    rw [hphase]
  simp only [verticalFourier, Real.fourier_real_eq_integral_exp_smul, hcomp]
  change (∫ ordinate, integrand (stretch * ordinate)) = stretch⁻¹ • ∫ ordinate, integrand ordinate
  rw [Measure.integral_comp_mul_left integrand stretch, abs_of_pos (inv_pos.mpr hstretch)]

private lemma verticalEnergy_comp_affine_measurable {scale shift : ℝ} (hscale : 0 < scale)
    (hshift : 0 < shift) (origin : ℝ) {input : ℝ × ℝ → ℂ} (hinput : Measurable input) :
    verticalEnergy 1 1 (fun point ↦ input (origin + scale * point.1, shift / scale * point.2)) =
      ENNReal.ofReal shift⁻¹ * verticalEnergy shift scale input := by
  let stretch := shift / scale
  have hstretch : 0 < stretch := div_pos hshift hscale
  let frequencyMap (point : ℝ × ℝ) := (origin + scale * point.1, point.2 / stretch)
  let integrand (point : ℝ × ℝ) := ENNReal.ofReal
    (verticalFrequencyWeight (shift * |point.2| / scale) * ‖verticalFourier input point‖ ^ 2)
  have hmapMeas : Measurable frequencyMap :=
    ((measurable_fst.const_mul scale).const_add origin).prodMk (measurable_snd.div_const stretch)
  have hintegrand : Measurable integrand :=
    ((measurable_verticalFrequencyWeight.comp
      (((continuous_abs.measurable.comp measurable_snd).const_mul shift).div_const scale)).mul
      ((measurable_verticalFourier hinput).norm.pow_const 2)).ennreal_ofReal
  have hfun : frequencyMap = fun point : ℝ × ℝ ↦
      (scale * point.1 + origin, stretch⁻¹ * point.2 + (0 : ℝ)) := by
    funext point
    simp only [frequencyMap, add_zero, add_comm origin, div_eq_inv_mul]
  have hmap : Measure.map frequencyMap volume =
      (ENNReal.ofReal scale⁻¹ * ENNReal.ofReal stretch) • volume := by
    rw [hfun, Measure.map_volume_prod_affine hscale (inv_pos.mpr hstretch) origin
      (measurable_const : Measurable (fun _ : ℝ ↦ (0 : ℝ))), inv_inv]
  have harg (point : ℝ × ℝ) : shift * |(frequencyMap point).2| / scale = |point.2| := by
    simp only [frequencyMap, abs_div, abs_of_pos hstretch, stretch]
    field_simp [hscale.ne', hshift.ne']
  have hfactor : ENNReal.ofReal (stretch⁻¹ ^ 2) *
      (ENNReal.ofReal scale⁻¹ * ENNReal.ofReal stretch) = ENNReal.ofReal shift⁻¹ := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hscale.le), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [stretch]
    field_simp [hscale.ne', hshift.ne']
  calc
    _ = ∫⁻ point, ENNReal.ofReal (stretch⁻¹ ^ 2) * integrand (frequencyMap point) := by
      refine lintegral_congr fun point ↦ ?_
      rw [one_mul, div_one, verticalFourier_comp_affine origin scale hstretch,
        norm_smul_of_nonneg (inv_nonneg.mpr hstretch.le)]
      change ENNReal.ofReal (verticalFrequencyWeight |point.2| *
        (stretch⁻¹ * ‖verticalFourier input (frequencyMap point)‖) ^ 2) = _
      dsimp only [integrand]
      rw [← ENNReal.ofReal_mul (by positivity), harg, mul_pow, mul_left_comm]
    _ = ENNReal.ofReal (stretch⁻¹ ^ 2) * ∫⁻ point, integrand point
        ∂Measure.map frequencyMap volume := by
      have hcomp : Measurable (fun point ↦ integrand (frequencyMap point)) :=
        hintegrand.comp hmapMeas
      rw [lintegral_const_mul _ hcomp, lintegral_map hintegrand hmapMeas]
    _ = _ := by rw [hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, hfactor]; rfl

theorem verticalEnergy_comp_affine {scale shift : ℝ} (hscale : 0 < scale) (hshift : 0 < shift)
    (origin : ℝ) {input : ℝ × ℝ → ℂ} (hinput : AEMeasurable input volume) :
    verticalEnergy 1 1 (fun point ↦ input (origin + scale * point.1, shift / scale * point.2)) =
      ENNReal.ofReal shift⁻¹ * verticalEnergy shift scale input := by
  let spatialMap (point : ℝ × ℝ) := (origin + scale * point.1, shift / scale * point.2)
  have hspatialMeas : Measurable spatialMap :=
    ((measurable_fst.const_mul scale).const_add origin).prodMk
      (measurable_snd.const_mul (shift / scale))
  have hfun : spatialMap = fun point : ℝ × ℝ ↦
      (scale * point.1 + origin, (shift / scale) * point.2 + (0 : ℝ)) := by
    funext point
    simp only [spatialMap, add_zero, add_comm origin]
  have hmap : Measure.map spatialMap volume =
      (ENNReal.ofReal scale⁻¹ * ENNReal.ofReal (shift / scale)⁻¹) • volume := by
    rw [hfun, Measure.map_volume_prod_affine hscale (div_pos hshift hscale) origin
      (measurable_const : Measurable (fun _ : ℝ ↦ (0 : ℝ)))]
  have hqmp : Measure.QuasiMeasurePreserving spatialMap volume volume :=
    ⟨hspatialMeas, by rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
  let repr := hinput.mk input
  have hae : input =ᵐ[volume] repr := hinput.ae_eq_mk
  have haeComp : (fun point ↦ input (spatialMap point)) =ᵐ[volume]
      (fun point ↦ repr (spatialMap point)) :=
    hqmp.ae_eq_comp hae
  rw [verticalEnergy_congr_ae 1 1 haeComp,
    verticalEnergy_comp_affine_measurable hscale hshift origin hinput.measurable_mk,
    verticalEnergy_congr_ae shift scale hae]

end Erdos352
