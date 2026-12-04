/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.ShearProjection.Defs
public import Erdos352.Analysis.Fourier.VerticalFourier

import Erdos352.Analysis.Fourier.Plancherel
import Erdos352.Analysis.Integration.FiberScaling
import Erdos352.Analysis.Integration.LpNorm
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod

public section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal FourierTransform

namespace Erdos352

private def shearEquiv (slope : ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun point := (point.1, point.2 + slope * point.1)
  invFun point := (point.1, point.2 - slope * point.1)
  left_inv point := by simp
  right_inv point := by simp
  measurable_toFun :=
    measurable_fst.prodMk (measurable_snd.add (measurable_const.mul measurable_fst))
  measurable_invFun :=
    measurable_fst.prodMk (measurable_snd.sub (measurable_const.mul measurable_fst))

private lemma measurePreserving_shearEquiv (slope : ℝ) : MeasurePreserving (shearEquiv slope) :=
  (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun coord ordinate ↦ ordinate + slope * coord)
    (measurable_snd.add (measurable_const.mul measurable_fst))
    (ae_of_all _ fun coord ↦ map_add_right_eq_self (volume : Measure ℝ) (slope * coord))

theorem integrable_shearProjection_section {input : ℝ × ℝ → ℂ}
    (hinput : Integrable input) (slope : ℝ) :
    Integrable (fun intercept : ℝ ↦ shearProjection input (slope, intercept)) :=
  ((measurePreserving_shearEquiv slope).integrable_comp_of_integrable hinput).integral_prod_right

theorem fourier_shearProjection_section {input : ℝ × ℝ → ℂ}
    (hinput : Integrable input) (slope freq : ℝ) :
    𝓕 (fun intercept : ℝ ↦ shearProjection input (slope, intercept)) freq =
      𝓕 (fun coord : ℝ ↦ verticalFourier input (coord, freq)) (-slope * freq) := by
  let phase (point : ℝ × ℝ) := Real.fourierChar (-((point.2 - slope * point.1) * freq))
  have hphase : Continuous phase := Real.continuous_fourierChar.comp (by fun_prop)
  have hphaseComplex : Continuous (fun point ↦ (phase point : ℂ)) :=
    continuous_subtype_val.comp hphase
  have hint : Integrable (fun point ↦ phase point • input point) :=
    hinput.mono (hphaseComplex.measurable.aestronglyMeasurable.mul hinput.aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ le_of_eq (Circle.norm_smul _ _))
  have hchange := (measurePreserving_shearEquiv slope).integral_comp'
    (fun point ↦ phase point • input point)
  have hphaseShear (point : ℝ × ℝ) : phase (shearEquiv slope point) =
      Real.fourierChar (-(point.2 * freq)) := by
    change Real.fourierChar (-((point.2 + slope * point.1 - slope * point.1) * freq)) = _
    rw [add_sub_cancel_right]
  have hphaseSplit (coord intercept : ℝ) : phase (coord, intercept) =
      Real.fourierChar (-(coord * (-slope * freq))) * Real.fourierChar (-(intercept * freq)) := by
    rw [← Real.fourierChar.map_add_eq_mul]
    exact congrArg Real.fourierChar (by change -((intercept - slope * coord) * freq) = _; ring)
  calc
    _ = ∫ intercept : ℝ, ∫ coord : ℝ,
        phase (shearEquiv slope (coord, intercept)) •
          input (shearEquiv slope (coord, intercept)) := by
      rw [Real.fourier_real_eq]
      apply integral_congr_ae
      filter_upwards with intercept
      simp only [hphaseShear, shearProjection, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
      rfl
    _ = ∫ point : ℝ × ℝ, phase (shearEquiv slope point) • input (shearEquiv slope point) :=
      (integral_prod_symm _ ((measurePreserving_shearEquiv slope).integrable_comp_of_integrable
        hint)).symm
    _ = ∫ point : ℝ × ℝ, phase point • input point := hchange
    _ = ∫ coord : ℝ, ∫ intercept : ℝ, phase (coord, intercept) • input (coord, intercept) :=
      integral_prod _ hint
    _ = _ := by
      rw [Real.fourier_real_eq]
      apply integral_congr_ae
      filter_upwards with coord
      simp only [hphaseSplit, mul_smul, verticalFourier, Real.fourier_real_eq, Circle.smul_def,
        smul_eq_mul, integral_const_mul]

private lemma memLp_of_sq_enorm_lintegral_lt_top {α : Type*} [MeasureSpace α] {input : α → ℂ}
    (hmeas : AEStronglyMeasurable input volume)
    (hfinite : (∫⁻ point, ‖input point‖ₑ ^ 2) < ∞) : MemLp input 2 volume := by
  refine ⟨hmeas, ?_⟩
  by_contra! hnorm
  have htop : eLpNorm input 2 volume = ∞ := top_le_iff.mp hnorm
  rw [lintegral_sq_enorm_eq_eLpNorm_sq hmeas, htop] at hfinite
  simp at hfinite

private lemma integrable_verticalFourier_section {input : ℝ × ℝ → ℂ}
    (hmeas : Measurable input) (hinput : Integrable input) (freq : ℝ) :
    Integrable (fun coord : ℝ ↦ verticalFourier input (coord, freq)) := by
  apply hinput.integral_norm_prod_left.mono'
    ((measurable_verticalFourier hmeas).comp (measurable_id.prodMk measurable_const)
      |>.aestronglyMeasurable)
  exact ae_of_all _ fun coord ↦ by
    change ‖𝓕 (fun ord : ℝ ↦ input (coord, ord)) freq‖ ≤ _
    rw [Real.fourier_real_eq]
    simpa only [Circle.norm_smul] using norm_integral_le_integral_norm
      (fun ord : ℝ ↦ Real.fourierChar (-(ord * freq)) • input (coord, ord))

private lemma ae_memLp_of_weighted {function : ℝ × ℝ → ℂ} (hmeas : Measurable function)
    {weight : ℝ → ℝ≥0∞} (hw : Measurable weight) (hnonzero : ∀ᵐ freq : ℝ ∂volume, weight freq ≠ 0)
    (hfinite : (∫⁻ point : ℝ × ℝ, weight point.2 * ‖function point‖ₑ ^ 2) < ∞) :
    ∀ᵐ freq : ℝ ∂volume, MemLp (fun coord : ℝ ↦ function (coord, freq)) 2 volume := by
  let weighted (point : ℝ × ℝ) := weight point.2 * ‖function point‖ₑ ^ 2
  have hwMeas : Measurable weighted := (hw.comp measurable_snd).mul (hmeas.enorm.pow_const 2)
  have hwSections : ∀ᵐ freq : ℝ ∂volume, (∫⁻ coord : ℝ, weighted (coord, freq)) < ∞ := by
    apply ae_lt_top (hwMeas.lintegral_prod_left')
    rw [← lintegral_prod_symm _ hwMeas.aemeasurable]
    exact hfinite.ne
  filter_upwards [hwSections, hnonzero] with freq hbound hfreq
  have hsec : Measurable (fun coord : ℝ ↦ function (coord, freq)) :=
    hmeas.comp (measurable_id.prodMk measurable_const)
  refine memLp_of_sq_enorm_lintegral_lt_top hsec.aestronglyMeasurable ?_
  change (∫⁻ coord : ℝ, weight freq * ‖function (coord, freq)‖ₑ ^ 2) < ∞ at hbound
  rw [lintegral_const_mul _ (hsec.enorm.pow_const 2)] at hbound
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  rw [htop, ENNReal.mul_top hfreq] at hbound
  exact (lt_irrefl ∞) hbound

private lemma lintegral_fourier_fst_weighted {function : ℝ × ℝ → ℂ}
    (hmeas : Measurable function) (hint : ∀ freq : ℝ, Integrable fun coord ↦ function (coord, freq))
    (hmem : ∀ᵐ freq : ℝ ∂volume, MemLp (fun coord : ℝ ↦ function (coord, freq)) 2 volume)
    {weight : ℝ → ℝ≥0∞} (hw : Measurable weight) :
    (∫⁻ point : ℝ × ℝ, weight point.2 * ‖𝓕 (fun coord ↦ function (coord, point.2)) point.1‖ₑ ^ 2) =
      ∫⁻ point : ℝ × ℝ, weight point.2 * ‖function point‖ₑ ^ 2 := by
  let transform (point : ℝ × ℝ) := 𝓕 (fun coord ↦ function (coord, point.2)) point.1
  have htrans : Measurable transform :=
    (measurable_verticalFourier (hmeas.comp measurable_swap)).comp measurable_swap
  have ht : Measurable (fun point : ℝ × ℝ ↦ weight point.2 * ‖transform point‖ₑ ^ 2) :=
    (hw.comp measurable_snd).mul (htrans.enorm.pow_const 2)
  have hf : Measurable (fun point : ℝ × ℝ ↦ weight point.2 * ‖function point‖ₑ ^ 2) :=
    (hw.comp measurable_snd).mul (hmeas.enorm.pow_const 2)
  change (∫⁻ point : ℝ × ℝ, weight point.2 * ‖transform point‖ₑ ^ 2
      ∂(volume : Measure ℝ).prod volume) =
    ∫⁻ point : ℝ × ℝ, weight point.2 * ‖function point‖ₑ ^ 2 ∂(volume : Measure ℝ).prod volume
  rw [lintegral_prod_symm _ ht.aemeasurable, lintegral_prod_symm _ hf.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hmem] with freq hfreq
  have htSec : Measurable (fun coord : ℝ ↦ transform (coord, freq)) :=
    htrans.comp (measurable_id.prodMk measurable_const)
  have hfSec : Measurable (fun coord : ℝ ↦ function (coord, freq)) :=
    hmeas.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_const_mul _ (htSec.enorm.pow_const 2),
    lintegral_const_mul _ (hfSec.enorm.pow_const 2)]
  exact congrArg (weight freq * ·) (hfreq.lintegral_sq_enorm_fourier_eq (hint freq))

private lemma lintegral_sq_enorm_eq_verticalFourier_of_lt_top {input : ℝ × ℝ → ℂ}
    (hmeas : Measurable input)
    (hint : ∀ coord : ℝ, Integrable (fun ord : ℝ ↦ input (coord, ord)))
    (hfinite : (∫⁻ point : ℝ × ℝ, ‖verticalFourier input point‖ₑ ^ 2) < ∞) :
    (∫⁻ point : ℝ × ℝ, ‖input point‖ₑ ^ 2) =
      ∫⁻ point : ℝ × ℝ, ‖verticalFourier input point‖ₑ ^ 2 := by
  let transformed := verticalFourier input
  have htMeas := measurable_verticalFourier hmeas
  have htSec : ∀ᵐ slope : ℝ ∂volume,
      MemLp (fun freq : ℝ ↦ transformed (slope, freq)) 2 volume := by
    have hmeas' : Measurable (fun point : ℝ × ℝ ↦ ‖transformed point‖ₑ ^ 2) :=
      htMeas.enorm.pow_const 2
    have hbound : (∫⁻ slope : ℝ, ∫⁻ freq : ℝ, ‖transformed (slope, freq)‖ₑ ^ 2) < ∞ := by
      exact (lintegral_prod _ hmeas'.aemeasurable).symm.trans_lt hfinite
    filter_upwards [ae_lt_top hmeas'.lintegral_prod_right' hbound.ne] with slope hs
    exact memLp_of_sq_enorm_lintegral_lt_top
      ((htMeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) hs
  change (∫⁻ point : ℝ × ℝ, ‖input point‖ₑ ^ 2 ∂(volume : Measure ℝ).prod volume) =
    ∫⁻ point : ℝ × ℝ, ‖transformed point‖ₑ ^ 2 ∂(volume : Measure ℝ).prod volume
  rw [lintegral_prod _ (hmeas.enorm.pow_const 2).aemeasurable,
    lintegral_prod _ (htMeas.enorm.pow_const 2).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [htSec] with coord hmem
  exact (((hint coord).memLp_two_of_fourier hmem).lintegral_sq_enorm_fourier_eq (hint coord)).symm

private lemma measurable_inverse_abs_weight : Measurable (fun freq : ℝ ↦ ENNReal.ofReal |freq|⁻¹) :=
  continuous_abs.measurable.inv.ennreal_ofReal

private lemma measurable_fourier_fst {function : ℝ × ℝ → ℂ} (hmeas : Measurable function) :
    Measurable (fun point : ℝ × ℝ ↦ 𝓕 (fun coord ↦ function (coord, point.2)) point.1) :=
  (measurable_verticalFourier (hmeas.comp measurable_swap)).comp measurable_swap

private lemma lintegral_sq_enorm_comp_neg_mul_fst {transform : ℝ × ℝ → ℂ}
    (hmeas : Measurable transform) :
    (∫⁻ point : ℝ × ℝ, ‖transform (-point.2 * point.1, point.2)‖ₑ ^ 2) =
      ∫⁻ point : ℝ × ℝ, ENNReal.ofReal |point.2|⁻¹ * ‖transform point‖ₑ ^ 2 := by
  have hfreq : ∀ᵐ freq : ℝ ∂volume, freq ≠ 0 := by simp [ae_iff]
  have hsq : Measurable (fun point : ℝ × ℝ ↦ ‖transform point‖ₑ ^ 2) := hmeas.enorm.pow_const 2
  have hscale : Measurable (fun freq : ℝ ↦ -freq) := measurable_id.neg
  have hnzero : ∀ᵐ freq : ℝ ∂volume, -freq ≠ 0 := hfreq.mono fun _ hp ↦ neg_ne_zero.mpr hp
  simpa only [inv_neg, abs_neg, abs_inv] using lintegral_prod_comp_mul_fst hsq hscale hnzero

private lemma lintegral_sq_enorm_verticalFourier_shearProjection_eq_iterated
    {input : ℝ × ℝ → ℂ} (hmeas : Measurable input) (hinput : Integrable input) :
    (∫⁻ point : ℝ × ℝ, ‖verticalFourier (shearProjection input) point‖ₑ ^ 2) =
      ∫⁻ point : ℝ × ℝ, ENNReal.ofReal |point.2|⁻¹ *
        ‖𝓕 (fun coord : ℝ ↦ verticalFourier input (coord, point.2)) point.1‖ₑ ^ 2 := by
  let iterated (point : ℝ × ℝ) := 𝓕 (fun coord ↦ verticalFourier input (coord, point.2)) point.1
  have hiterMeas : Measurable iterated := measurable_fourier_fst (function := verticalFourier input)
    (measurable_verticalFourier hmeas)
  calc
    _ = ∫⁻ point : ℝ × ℝ, ‖iterated (-point.2 * point.1, point.2)‖ₑ ^ 2 := by
      apply lintegral_congr
      intro point
      have hp := fourier_shearProjection_section hinput point.1 point.2
      have hcomm : -point.2 * point.1 = -point.1 * point.2 := by
        simp only [neg_mul, mul_comm point.2 point.1]
      simpa only [verticalFourier, iterated, hcomm] using
        congrArg (fun value : ℂ ↦ ‖value‖ₑ ^ 2) hp
    _ = _ := lintegral_sq_enorm_comp_neg_mul_fst hiterMeas

private lemma lintegral_sq_enorm_verticalFourier_shearProjection_eq
    {input : ℝ × ℝ → ℂ} (hmeas : Measurable input) (hinput : Integrable input)
    (hfinite : (∫⁻ point : ℝ × ℝ,
      ENNReal.ofReal |point.2|⁻¹ * ‖verticalFourier input point‖ₑ ^ 2) < ∞) :
    (∫⁻ point : ℝ × ℝ, ‖verticalFourier (shearProjection input) point‖ₑ ^ 2) =
      ∫⁻ point : ℝ × ℝ, ENNReal.ofReal |point.2|⁻¹ * ‖verticalFourier input point‖ₑ ^ 2 := by
  have hnzero : ∀ᵐ freq : ℝ ∂volume, ENNReal.ofReal |freq|⁻¹ ≠ 0 := by
    have hfreq : ∀ᵐ freq : ℝ ∂volume, freq ≠ 0 := by simp [ae_iff]
    exact hfreq.mono fun freq hp ↦ (ENNReal.ofReal_pos.mpr (inv_pos.mpr (abs_pos.mpr hp))).ne'
  have hvmeas := measurable_verticalFourier hmeas
  have hvMem := ae_memLp_of_weighted (function := verticalFourier input) hvmeas
    measurable_inverse_abs_weight hnzero hfinite
  exact (lintegral_sq_enorm_verticalFourier_shearProjection_eq_iterated hmeas hinput).trans
    (lintegral_fourier_fst_weighted (function := verticalFourier input) hvmeas
      (integrable_verticalFourier_section hmeas hinput) hvMem measurable_inverse_abs_weight)

theorem lintegral_sq_enorm_shearProjection_eq {input : ℝ × ℝ → ℂ} (hmeas : Measurable input)
    (hinput : Integrable input)
    (hfinite : (∫⁻ point : ℝ × ℝ,
      ENNReal.ofReal (‖verticalFourier input point‖ ^ 2 / |point.2|)) < ∞) :
    (∫⁻ line : ℝ × ℝ, ‖shearProjection input line‖ₑ ^ 2) =
      ∫⁻ point : ℝ × ℝ, ENNReal.ofReal (‖verticalFourier input point‖ ^ 2 / |point.2|) := by
  have hwEq : (∫⁻ point : ℝ × ℝ, ENNReal.ofReal |point.2|⁻¹ * ‖verticalFourier input point‖ₑ ^ 2) =
      ∫⁻ point : ℝ × ℝ, ENNReal.ofReal (‖verticalFourier input point‖ ^ 2 / |point.2|) := by
    exact lintegral_congr (fun point ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)), div_eq_inv_mul])
  have htrans := (lintegral_sq_enorm_verticalFourier_shearProjection_eq hmeas hinput
    (hwEq.trans_lt hfinite)).trans hwEq
  exact (lintegral_sq_enorm_eq_verticalFourier_of_lt_top (measurable_shearProjection hmeas)
    (integrable_shearProjection_section hinput) (htrans.trans_lt hfinite)).trans htrans

end Erdos352
