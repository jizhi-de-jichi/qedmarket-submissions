module

public import Erdos352.Analysis.Fourier.ShearProjection.Defs
public import Erdos352.Analysis.Fourier.VerticalEnergy
public import Erdos352.Analysis.Fourier.VerticalSpectrum
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Erdos352.Analysis.Fourier.VerticalScaling
import Erdos352.Analysis.Integration.AffineMaps
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

open scoped ENNReal
open MeasureTheory Set

namespace Erdos352

@[expose] noncomputable def verticalRescale (origin scale shift : ℝ) (input : ℝ × ℝ → ℂ)
    (point : ℝ × ℝ) : ℂ :=
  input (origin + scale * point.1, (shift / scale) * point.2)

@[expose] noncomputable def shearRescale (origin scale shift : ℝ) (line : ℝ × ℝ) : ℝ × ℝ :=
  (scale ^ 2 * line.1 / shift, scale * (line.2 + line.1 * origin) / shift)

theorem map_shearRescale_volume {scale shift : ℝ} (hscale : 0 < scale) (hshift : 0 < shift)
    (origin : ℝ) :
    Measure.map (shearRescale origin scale shift) volume =
      ENNReal.ofReal (shift ^ 2 / scale ^ 3) • volume := by
  have hfirst : 0 < scale ^ 2 / shift := by positivity
  have hsecond : 0 < scale / shift := div_pos hscale hshift
  have htranslate : Measurable fun slope : ℝ ↦ scale / shift * (slope * origin) := by
    fun_prop
  have hmap := Measure.map_volume_prod_affine hfirst hsecond 0 htranslate
  have hfunction : shearRescale origin scale shift = fun line : ℝ × ℝ ↦
      ((scale ^ 2 / shift) * line.1 + 0,
        (scale / shift) * line.2 + (scale / shift) * (line.1 * origin)) := by
    funext line
    dsimp only [shearRescale]
    congr 1 <;> ring
  rw [hfunction, hmap, ← ENNReal.ofReal_mul (inv_nonneg.mpr hfirst.le)]
  congr 2
  rw [inv_div, inv_div]
  field_simp [hscale.ne']

private lemma mul_shearRescale_ordinate {scale shift : ℝ} (hscale : scale ≠ 0)
    (hshift : shift ≠ 0) (origin : ℝ) (line : ℝ × ℝ) (coord : ℝ) :
    (shift / scale) * ((shearRescale origin scale shift line).2 +
      (shearRescale origin scale shift line).1 * coord) =
      line.2 + line.1 * (origin + scale * coord) := by
  dsimp only [shearRescale]
  field_simp [hscale, hshift]
  ring

theorem shearProjection_rescale {scale shift : ℝ} (hscale : 0 < scale) (hshift : shift ≠ 0)
    (origin : ℝ) (input : ℝ × ℝ → ℂ) (line : ℝ × ℝ) :
    shearProjection input line = (scale : ℂ) *
      shearProjection (verticalRescale origin scale shift input)
        (shearRescale origin scale shift line) := by
  let integrand (coord : ℝ) := input (coord, line.2 + line.1 * coord)
  have hchange : (∫ coord, integrand (origin + scale * coord)) =
      scale⁻¹ • ∫ coord, integrand coord := by
    rw [Measure.integral_comp_mul_left (fun coord ↦ integrand (origin + coord)),
      abs_of_nonneg (inv_nonneg.mpr hscale.le), integral_add_left_eq_self]
  have hprojection : shearProjection (verticalRescale origin scale shift input)
      (shearRescale origin scale shift line) = ∫ coord, integrand (origin + scale * coord) := by
    simp only [shearProjection, verticalRescale, integrand,
      mul_shearRescale_ordinate hscale.ne' hshift]
  rw [hprojection, hchange, ← Complex.real_smul, smul_smul,
    mul_inv_cancel₀ hscale.ne', one_smul]
  rfl

theorem shearProjectionDoubleDifference_rescale {scale shift : ℝ}
    (hscale : 0 < scale) (hshift : 0 < shift) (origin : ℝ)
    (left right : ℝ × ℝ → ℂ) (line : ℝ × ℝ) :
    shearProjectionDoubleDifference shift left right line = (scale : ℂ) ^ 3 *
      shearProjectionDoubleDifference 1 (verticalRescale origin scale shift left)
        (verticalRescale origin scale shift right) (shearRescale origin scale shift line) := by
  let normalizedLine := shearRescale origin scale shift line
  let offset : ℝ × ℝ := (origin, origin)
  let original (coords : ℝ × ℝ) : ℂ :=
    let gap := coords.2 - coords.1
    let ordLeft := line.2 + line.1 * coords.1
    let ordRight := line.2 + line.1 * coords.2
    (gap : ℂ) * (left (coords.1, ordLeft - shift / gap) - left (coords.1, ordLeft)) *
      (right (coords.2, ordRight - shift / gap) - right (coords.2, ordRight))
  let normalized (coords : ℝ × ℝ) : ℂ :=
    let gap := coords.2 - coords.1
    let ordLeft := normalizedLine.2 + normalizedLine.1 * coords.1
    let ordRight := normalizedLine.2 + normalizedLine.1 * coords.2
    (gap : ℂ) * (verticalRescale origin scale shift left (coords.1, ordLeft - 1 / gap) -
      verticalRescale origin scale shift left (coords.1, ordLeft)) *
      (verticalRescale origin scale shift right (coords.2, ordRight - 1 / gap) -
        verticalRescale origin scale shift right (coords.2, ordRight))
  have hchange : (∫ coords, original (offset + scale • coords)) =
      (scale ^ 2)⁻¹ • ∫ coords, original coords := by
    let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
    have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by
      simp [Module.finrank_prod]
    rw [Measure.integral_comp_smul_of_nonneg volume (fun coords ↦ original (offset + coords))
      scale (hR := hscale.le), hdim, integral_add_left_eq_self]
  have hpoint (coords : ℝ × ℝ) :
      original (offset + scale • coords) = scale • normalized coords := by
    let gap := coords.2 - coords.1
    have hgap : (offset + scale • coords).2 - (offset + scale • coords).1 = scale * gap := by
      change (origin + scale * coords.2) - (origin + scale * coords.1) = _
      dsimp only [gap]
      ring
    have hord (coord : ℝ) :
        (shift / scale) * (normalizedLine.2 + normalizedLine.1 * coord) =
          line.2 + line.1 * (origin + scale * coord) :=
      mul_shearRescale_ordinate hscale.ne' hshift.ne' origin line coord
    have hlift (coord : ℝ) :
        (shift / scale) * (normalizedLine.2 + normalizedLine.1 * coord - 1 / gap) =
          line.2 + line.1 * (origin + scale * coord) - shift / (scale * gap) := by
      rw [mul_sub, hord, div_mul_eq_div_div, div_eq_mul_inv (shift / scale), one_div]
    change original (offset + scale • coords) = scale • normalized coords
    dsimp only [original, normalized, verticalRescale]
    rw [hgap]
    change ↑(scale * gap) *
      (left (origin + scale * coords.1, line.2 + line.1 * (origin + scale * coords.1) -
        shift / (scale * gap)) - left (origin + scale * coords.1,
          line.2 + line.1 * (origin + scale * coords.1))) *
      (right (origin + scale * coords.2, line.2 + line.1 * (origin + scale * coords.2) -
        shift / (scale * gap)) - right (origin + scale * coords.2,
          line.2 + line.1 * (origin + scale * coords.2))) = _
    rw [hlift, hlift, hord, hord, Complex.real_smul, Complex.ofReal_mul]
    simp only [mul_assoc, gap]
  have hscaled : (scale ^ 2)⁻¹ • (∫ coords, original coords) =
      scale • ∫ coords, normalized coords := by
    rw [← hchange, integral_congr_ae (ae_of_all _ hpoint), integral_smul]
  change (∫ coords, original coords) = (scale : ℂ) ^ 3 * ∫ coords, normalized coords
  calc
    (∫ coords, original coords) = scale ^ 2 • ((scale ^ 2)⁻¹ • ∫ coords, original coords) := by
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hscale.ne'), one_smul]
    _ = (scale : ℂ) ^ 3 * ∫ coords, normalized coords := by
      rw [hscaled, smul_smul, ← pow_succ, Complex.real_smul, Complex.ofReal_pow]

theorem measurable_shearProjectionDoubleDifference (shift : ℝ) {left right : ℝ × ℝ → ℂ}
    (hleft : Measurable left) (hright : Measurable right) :
    Measurable (shearProjectionDoubleDifference shift left right) := by
  have hmeas : Measurable (fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦
      let gap := pair.2.2 - pair.2.1
      let ordLeft := pair.1.2 + pair.1.1 * pair.2.1
      let ordRight := pair.1.2 + pair.1.1 * pair.2.2
      (gap : ℂ) * (left (pair.2.1, ordLeft - shift / gap) - left (pair.2.1, ordLeft)) *
        (right (pair.2.2, ordRight - shift / gap) - right (pair.2.2, ordRight))) := by
    dsimp only
    fun_prop
  exact hmeas.stronglyMeasurable.integral_prod_right'.measurable

theorem lintegral_enorm_shearProjectionDoubleDifference_rescale {scale shift : ℝ}
    (hscale : 0 < scale) (hshift : 0 < shift) (origin : ℝ) {left right : ℝ × ℝ → ℂ}
    (hleft : Measurable left) (hright : Measurable right) :
    let scaledLeft := verticalRescale origin scale shift left
    let scaledRight := verticalRescale origin scale shift right
    (∫⁻ line in {line | shearProjection left line = 0 ∧ shearProjection right line = 0},
      ‖shearProjectionDoubleDifference shift left right line‖ₑ) = ENNReal.ofReal (shift ^ 2) *
      ∫⁻ line in {line | shearProjection scaledLeft line = 0 ∧
          shearProjection scaledRight line = 0},
        ‖shearProjectionDoubleDifference 1 scaledLeft scaledRight line‖ₑ := by
  let scaledLeft := verticalRescale origin scale shift left
  let scaledRight := verticalRescale origin scale shift right
  let originalZero := {line | shearProjection left line = 0 ∧ shearProjection right line = 0}
  let scaledZero := {line | shearProjection scaledLeft line = 0 ∧
    shearProjection scaledRight line = 0}
  let lineMap := shearRescale origin scale shift
  let integrand (line : ℝ × ℝ) := ‖shearProjectionDoubleDifference 1 scaledLeft scaledRight line‖ₑ
  have hline : Measurable lineMap := by
    change Measurable (fun line : ℝ × ℝ ↦
      (scale ^ 2 * line.1 / shift, scale * (line.2 + line.1 * origin) / shift))
    fun_prop
  have hscaledLeft : Measurable scaledLeft := by
    change Measurable (fun point : ℝ × ℝ ↦ left (origin + scale * point.1,
      (shift / scale) * point.2))
    fun_prop
  have hscaledRight : Measurable scaledRight := by
    change Measurable (fun point : ℝ × ℝ ↦ right (origin + scale * point.1,
      (shift / scale) * point.2))
    fun_prop
  have hscaledZero : MeasurableSet scaledZero :=
    (measurable_shearProjection hscaledLeft (measurableSet_singleton 0)).inter
      (measurable_shearProjection hscaledRight (measurableSet_singleton 0))
  have hint : Measurable integrand :=
    (measurable_shearProjectionDoubleDifference 1 hscaledLeft hscaledRight).enorm
  have hzero : lineMap ⁻¹' scaledZero = originalZero := by
    ext line
    change (shearProjection scaledLeft (lineMap line) = 0 ∧
      shearProjection scaledRight (lineMap line) = 0) ↔ _
    change _ ↔ shearProjection left line = 0 ∧ shearProjection right line = 0
    rw [shearProjection_rescale hscale hshift.ne' origin left line,
      shearProjection_rescale hscale hshift.ne' origin right line]
    simp only [mul_eq_zero, Complex.ofReal_ne_zero.mpr hscale.ne', false_or,
      scaledLeft, scaledRight, lineMap]
  have hmap : (volume.restrict originalZero).map lineMap =
      ENNReal.ofReal (shift ^ 2 / scale ^ 3) • volume.restrict scaledZero := by
    rw [← hzero, ← Measure.restrict_map hline hscaledZero,
      map_shearRescale_volume hscale hshift, Measure.restrict_smul]
  have hnorm : ‖(scale : ℂ) ^ 3‖ₑ = ENNReal.ofReal (scale ^ 3) := by
    rw [← ofReal_norm, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
  have hfactor : ENNReal.ofReal (scale ^ 3) * ENNReal.ofReal (shift ^ 2 / scale ^ 3) =
      ENNReal.ofReal (shift ^ 2) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hscale.le _), mul_comm (scale ^ 3),
      div_mul_cancel₀ _ (pow_ne_zero _ hscale.ne')]
  change (∫⁻ line in originalZero, ‖shearProjectionDoubleDifference shift left right line‖ₑ) =
    ENNReal.ofReal (shift ^ 2) * ∫⁻ line in scaledZero, integrand line
  calc
    _ = ∫⁻ line in originalZero, ENNReal.ofReal (scale ^ 3) * integrand (lineMap line) := by
      refine lintegral_congr fun line ↦ ?_
      rw [shearProjectionDoubleDifference_rescale hscale hshift origin, enorm_mul, hnorm]
    _ = ENNReal.ofReal (scale ^ 3) * ∫⁻ line, integrand line
        ∂(volume.restrict originalZero).map lineMap := by
      have hcomp : Measurable (fun line ↦ integrand (lineMap line)) := hint.comp hline
      rw [lintegral_const_mul _ hcomp, lintegral_map hint hline]
    _ = _ := by rw [hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, hfactor]

theorem verticalEnergy_rescale {scale shift : ℝ} (hscale : 0 < scale) (hshift : 0 < shift)
    (origin : ℝ) (input : ℝ × ℝ → ℂ) (hinput : MemLp input 1 volume) :
    verticalEnergy 1 1 (verticalRescale origin scale shift input) =
      ENNReal.ofReal shift⁻¹ * verticalEnergy shift scale input :=
  verticalEnergy_comp_affine hscale hshift origin hinput.aemeasurable

theorem HorizontallySupported.rescale {scale shift : ℝ} (hscale : 0 < scale)
    (hshift : 0 < shift) (origin : ℝ) {input : ℝ × ℝ → ℂ} {window : Set ℝ}
    (hsupport : HorizontallySupported input window) :
    HorizontallySupported (verticalRescale origin scale shift input)
      ((fun coord ↦ origin + scale * coord) ⁻¹' window) := by
  have hqmp : Measure.QuasiMeasurePreserving
      (fun point : ℝ × ℝ ↦ (origin + scale * point.1, (shift / scale) * point.2))
      volume volume := by
    simpa only [add_comm origin, add_zero] using
      Measure.quasiMeasurePreserving_volume_prod_affine hscale (div_pos hshift hscale) origin
        (measurable_const : Measurable fun _ : ℝ ↦ (0 : ℝ))
  exact hqmp.ae hsupport

end Erdos352
