/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Erdos352.Analysis.Integration.FiberScaling
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

public section

open MeasureTheory
open scoped ENNReal

namespace Erdos352

private theorem measurePreserving_sub_const_plane (shift : ℝ × ℝ) :
    MeasurePreserving (fun point : ℝ × ℝ ↦ point - shift) volume volume := by
  have hfirst := measurePreserving_add_right (volume : Measure ℝ) (-shift.1)
  have hsecond := measurePreserving_add_right (volume : Measure ℝ) (-shift.2)
  have hmap : (fun point : ℝ × ℝ ↦ point - shift) =
      Prod.map (· + -shift.1) (· + -shift.2) := by
    funext point
    exact Prod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  rw [hmap]
  change MeasurePreserving _ ((volume : Measure ℝ).prod volume) (volume.prod volume)
  exact hfirst.prod hsecond

private theorem lintegral_enorm_mul_sub_le {left right : ℝ × ℝ → ℂ}
    (hleft : Measurable left) (hright : Measurable right) (shift : (ℝ × ℝ) × (ℝ × ℝ)) :
    (∫⁻ line : ℝ × ℝ, ‖left (line - shift.1)‖ₑ * ‖right (line - shift.2)‖ₑ) ≤
      eLpNorm left 2 volume * eLpNorm right 2 volume := by
  have hls := hleft.comp (measurePreserving_sub_const_plane shift.1).measurable
  have hrs := hright.comp (measurePreserving_sub_const_plane shift.2).measurable
  have hnorm (input : ℝ × ℝ → ℂ) (hinput : Measurable input) (offset : ℝ × ℝ) :
      (∫⁻ line : ℝ × ℝ, ‖input (line - offset)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        eLpNorm input 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    norm_num only [ENNReal.toReal_ofNat]
    rw [(measurePreserving_sub_const_plane offset).lintegral_comp (hinput.enorm.pow_const _)]
  rw [← hnorm left hleft shift.1, ← hnorm right hright shift.2]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hls.enorm.aemeasurable hrs.enorm.aemeasurable

theorem lintegral_lintegral_mul_enorm_sub_le
    {weight : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} (hweight : Measurable weight)
    {left right : ℝ × ℝ → ℂ} (hleft : Measurable left) (hright : Measurable right) :
    (∫⁻ line : ℝ × ℝ, ∫⁻ shift : (ℝ × ℝ) × (ℝ × ℝ),
      weight shift * (‖left (line - shift.1)‖ₑ * ‖right (line - shift.2)‖ₑ)) ≤
      (∫⁻ shift, weight shift) * eLpNorm left 2 volume * eLpNorm right 2 volume := by
  let integrand (pair : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    weight pair.2 * (‖left (pair.1 - pair.2.1)‖ₑ * ‖right (pair.1 - pair.2.2)‖ₑ)
  have hm : Measurable integrand := by unfold integrand; fun_prop
  change (∫⁻ line : ℝ × ℝ, ∫⁻ shift, integrand (line, shift)) ≤ _
  rw [← lintegral_prod _ hm.aemeasurable, lintegral_prod_symm _ hm.aemeasurable]
  calc
    _ = ∫⁻ shift, weight shift * (∫⁻ line : ℝ × ℝ,
        ‖left (line - shift.1)‖ₑ * ‖right (line - shift.2)‖ₑ) := by
      apply lintegral_congr
      intro shift
      have hprod : Measurable (fun line : ℝ × ℝ ↦
          ‖left (line - shift.1)‖ₑ * ‖right (line - shift.2)‖ₑ) :=
        (hleft.comp (measurePreserving_sub_const_plane shift.1).measurable).enorm.mul
          (hright.comp (measurePreserving_sub_const_plane shift.2).measurable).enorm
      exact lintegral_const_mul (weight shift) hprod
    _ ≤ ∫⁻ shift, weight shift * (eLpNorm left 2 volume * eLpNorm right 2 volume) := by
      apply lintegral_mono
      intro shift
      exact mul_le_mul_right (lintegral_enorm_mul_sub_le hleft hright shift) (weight shift)
    _ = _ := by rw [lintegral_mul_const _ hweight, mul_assoc]

theorem lintegral_enorm_integral_kernel_mul_sub_le
    {kernel : (ℝ × ℝ) × (ℝ × ℝ) → ℂ} (hkernel : Measurable kernel)
    {left right : ℝ × ℝ → ℂ} (hleft : Measurable left) (hright : Measurable right) :
    (∫⁻ line : ℝ × ℝ, ‖∫ shift : (ℝ × ℝ) × (ℝ × ℝ),
      kernel shift * left (line - shift.1) * right (line - shift.2)‖ₑ) ≤
      (∫⁻ shift, ‖kernel shift‖ₑ) * eLpNorm left 2 volume * eLpNorm right 2 volume := by
  refine le_trans (lintegral_mono fun line ↦ enorm_integral_le_lintegral_enorm _) ?_
  simp only [enorm_mul, mul_assoc]
  rw [← mul_assoc]
  exact lintegral_lintegral_mul_enorm_sub_le hkernel.enorm hleft hright

theorem lintegral_div_fst_add_mul_snd {integrand : ℝ × ℝ → ℝ≥0∞}
    (hintegrand : Measurable integrand) {scale : ℝ} (hscale : 0 < scale) (center : ℝ) :
    (∫⁻ displacement : ℝ × ℝ,
      integrand (displacement.1 / scale, displacement.2 + center * displacement.1)) =
      ENNReal.ofReal scale * ∫⁻ displacement : ℝ × ℝ, integrand displacement := by
  have hchange : Measurable (fun displacement : ℝ × ℝ ↦
      integrand (displacement.1 / scale, displacement.2 + center * displacement.1)) := by
    fun_prop
  change (∫⁻ displacement : ℝ × ℝ,
      integrand (displacement.1 / scale, displacement.2 + center * displacement.1)
        ∂(volume : Measure ℝ).prod volume) =
    ENNReal.ofReal scale * ∫⁻ displacement, integrand displacement
      ∂(volume : Measure ℝ).prod volume
  rw [lintegral_prod _ hchange.aemeasurable, lintegral_prod _ hintegrand.aemeasurable]
  calc
    _ = ∫⁻ slope : ℝ, ∫⁻ ordinate : ℝ, integrand (slope / scale, ordinate) := by
      apply lintegral_congr
      intro slope
      have hsection : Measurable (fun ordinate : ℝ ↦ integrand (slope / scale, ordinate)) :=
        hintegrand.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ ordinate : ℝ, integrand (slope / scale, ordinate + center * slope)) = _
      exact (measurePreserving_add_right (volume : Measure ℝ) (center * slope)).lintegral_comp
        hsection
    _ = _ := by
      simp only [div_eq_mul_inv, mul_comm _ (scale⁻¹ : ℝ)]
      rw [lintegral_comp_mul_left (function := fun slope ↦ ∫⁻ ordinate : ℝ,
        integrand (slope, ordinate)) (inv_ne_zero hscale.ne'),
        inv_inv, abs_of_pos hscale]

theorem integral_mul_fst_add_mul_snd_mul_snd {integrand : ℝ × ℝ → ℂ}
    {firstScale secondScale : ℝ} (hfirst : 0 < firstScale) (hsecond : 0 < secondScale)
    (center : ℝ) (hint : Integrable integrand)
    (hpull : Integrable (fun point : ℝ × ℝ ↦
      integrand (firstScale * point.1 + center * (secondScale * point.2),
        secondScale * point.2))) :
    (∫ point : ℝ × ℝ,
      integrand (firstScale * point.1 + center * (secondScale * point.2),
        secondScale * point.2)) = (firstScale * secondScale)⁻¹ • ∫ point, integrand point := by
  change (∫ point : ℝ × ℝ,
    integrand (firstScale * point.1 + center * (secondScale * point.2), secondScale * point.2)
      ∂(volume : Measure ℝ).prod volume) =
    (firstScale * secondScale)⁻¹ • ∫ point, integrand point ∂(volume : Measure ℝ).prod volume
  rw [integral_prod_symm _ hpull, integral_prod_symm _ hint]
  calc
    _ = ∫ ordinate : ℝ, firstScale⁻¹ • ∫ abscissa : ℝ,
        integrand (abscissa, secondScale * ordinate) := by
      apply integral_congr_ae
      filter_upwards with ordinate
      rw [Measure.integral_comp_mul_left (fun abscissa : ℝ ↦
        integrand (abscissa + center * (secondScale * ordinate), secondScale * ordinate))]
      rw [abs_of_pos (inv_pos.mpr hfirst), integral_add_right_eq_self
        (fun abscissa : ℝ ↦ integrand (abscissa, secondScale * ordinate))]
    _ = _ := by
      rw [integral_smul, Measure.integral_comp_mul_left (fun ordinate : ℝ ↦
        ∫ abscissa : ℝ, integrand (abscissa, ordinate)), abs_of_pos (inv_pos.mpr hsecond),
        smul_smul, mul_inv]

end Erdos352
