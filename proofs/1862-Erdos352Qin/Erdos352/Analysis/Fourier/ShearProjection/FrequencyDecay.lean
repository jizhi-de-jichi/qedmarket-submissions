/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Integration.DyadicIntervals
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Erdos352.Analysis.Calculus.CompactDerivativeBounds
import Erdos352.Analysis.Fourier.HorizontalOscillation
import Erdos352.Analysis.GeometricMeasure.PlaneCoordinates
import Erdos352.Analysis.Integration.FiberScaling
import Erdos352.Analysis.Integration.LpNorm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open scoped ENNReal
open MeasureTheory Set

namespace Erdos352

@[expose] noncomputable def phasedShearConvolution (phase : Fin 3)
    (leftCutoff rightCutoff : ℝ × ℝ → ℂ) (left right : ℝ × ℝ → ℂ)
    (output : ℝ × ℝ) : ℂ :=
  ∫ low : ℝ × ℝ,
    let high := output - low
    let gap := low.1 / low.2 - high.1 / high.2
    let numerator := ![high.2 + low.2, high.2, low.2] phase
    (gap : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * numerator / gap) *
      leftCutoff high * rightCutoff low * left high * right low

private theorem enorm_exp_horizontalPhase_neg (numerator gap : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * numerator / gap)‖ₑ = 1 := by
  have heq : -2 * (Real.pi : ℂ) * Complex.I * numerator / gap =
      ((-2 * Real.pi * numerator / gap : ℝ) : ℂ) * Complex.I := by
    push_cast
    simp only [div_eq_mul_inv]
    ring
  rw [heq, Complex.enorm_exp_ofReal_mul_I]

theorem enorm_phasedShearConvolution_le (phase : Fin 3)
    {leftCutoff rightCutoff left right : ℝ × ℝ → ℂ} {bound : ℝ≥0∞}
    (hbound : ∀ high low, ‖((low.1 / low.2 - high.1 / high.2 : ℝ) : ℂ)‖ₑ *
      ‖leftCutoff high‖ₑ * ‖rightCutoff low‖ₑ ≤ bound)
    (hleft : AEStronglyMeasurable left volume) (hright : AEStronglyMeasurable right volume)
    (output : ℝ × ℝ) :
    ‖phasedShearConvolution phase leftCutoff rightCutoff left right output‖ₑ ≤
      bound * eLpNorm left 2 volume * eLpNorm right 2 volume := by
  have hpres := measurePreserving_plane_sub_left output
  have hleftShift := hleft.comp_quasiMeasurePreserving hpres.quasiMeasurePreserving
  have hleftNorm : eLpNorm left 2 volume =
      (∫⁻ low, ‖left (output - low)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    norm_num only [ENNReal.toReal_ofNat]
    have hmeas : AEMeasurable (fun point ↦ ‖left point‖ₑ ^ (2 : ℝ))
        (Measure.map (fun point : ℝ × ℝ ↦ output - point) volume) := by
      rw [hpres.map_eq]
      exact hleft.enorm.pow_const _
    rw [← lintegral_map' hmeas hpres.measurable.aemeasurable, hpres.map_eq]
  have hrightNorm : eLpNorm right 2 volume =
      (∫⁻ low, ‖right low‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    norm_num
  unfold phasedShearConvolution
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc
    _ ≤ ∫⁻ low, bound * (‖left (output - low)‖ₑ * ‖right low‖ₑ) := by
      apply lintegral_mono
      intro low
      let high := output - low
      let gap := low.1 / low.2 - high.1 / high.2
      let numerator := ![high.2 + low.2, high.2, low.2] phase
      change ‖(gap : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * numerator / gap) *
        leftCutoff high * rightCutoff low * left high * right low‖ₑ ≤
          bound * (‖left high‖ₑ * ‖right low‖ₑ)
      simp only [enorm_mul, enorm_exp_horizontalPhase_neg, mul_one]
      rw [mul_assoc _ ‖left high‖ₑ ‖right low‖ₑ]
      gcongr
      exact hbound high low
    _ = bound * ∫⁻ low, ‖left (output - low)‖ₑ * ‖right low‖ₑ :=
      lintegral_const_mul'' _ (hleftShift.enorm.mul hright.enorm)
    _ ≤ _ := by
      rw [mul_assoc, hleftNorm, hrightNorm]
      gcongr bound * ?_
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        hleftShift.enorm hright.enorm

private noncomputable def phaseNumerator (phase : Fin 3) (first second : ℝ) : ℝ :=
  ![first + second, first, second] phase

private theorem comparable_phaseIntensity_le (phase : Fin 3) {first second : ℝ}
    (hfirst : |first| ∈ Set.Icc (1 / 4) 256) (hsecond : |second| ∈ Set.Icc (1 / 4) 4) :
    |first + second| ^ 2 / (1024 * 1040) ≤
      |phaseNumerator phase first second * (second⁻¹ + first⁻¹)| := by
  have hfirstPos : 0 < |first| := lt_of_lt_of_le (by norm_num) hfirst.1
  have hsecondPos : 0 < |second| := lt_of_lt_of_le (by norm_num) hsecond.1
  have hfirstNe := abs_pos.mp hfirstPos
  have hsecondNe := abs_pos.mp hsecondPos
  have hsum : |first + second| ≤ 260 :=
    (abs_add_le first second).trans (by linarith [hfirst.2, hsecond.2])
  have hp : |first + second| / 1040 ≤ |phaseNumerator phase first second| := by
    fin_cases phase
    · change |first + second| / 1040 ≤ |first + second|
      linarith [abs_nonneg (first + second)]
    · change |first + second| / 1040 ≤ |first|
      linarith [hfirst.1]
    · change |first + second| / 1040 ≤ |second|
      linarith [hsecond.1]
  have hsumInv : second⁻¹ + first⁻¹ = (first + second) / (first * second) := by
    field_simp
  have hprod : |first * second| ≤ 1024 := by
    rw [abs_mul]
    exact (mul_le_mul hfirst.2 hsecond.2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  rw [hsumInv, abs_mul, abs_div]
  calc
    _ = (|first + second| / 1040) * (|first + second| / 1024) := by ring
    _ ≤ _ := by
      apply mul_le_mul hp
      · exact div_le_div_of_nonneg_left (abs_nonneg _)
          (abs_pos.mpr (mul_ne_zero hfirstNe hsecondNe)) hprod
      · positivity
      · positivity

private theorem disparate_phaseIntensity_le (phase : Fin 3) {ratio first second : ℝ}
    (hratio : 0 < ratio) (hratioSmall : ratio ≤ 1 / 64)
    (hfirst : |first| ∈ Set.Icc (1 / 4) 4) (hsecond : |second| ∈ Set.Icc (1 / 4) 4) :
    (if phase = 2 then ratio else 1) / 32 ≤
      |phaseNumerator phase first (ratio * second) * (second⁻¹ + ratio * first⁻¹)| := by
  have hsecondPos : 0 < |second| := lt_of_lt_of_le (by norm_num) hsecond.1
  have hsmall : |ratio * second| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_pos hratio]
    exact (mul_le_mul hratioSmall hsecond.2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hlarge : 3 / 16 ≤ |first + ratio * second| := by
    have h := abs_sub_abs_le_abs_sub first (-(ratio * second))
    rw [sub_neg_eq_add, abs_neg] at h
    linarith [hfirst.1]
  have hInvSmall : |ratio * first⁻¹| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_pos hratio, abs_inv]
    have hinv : |first|⁻¹ ≤ 4 :=
      (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hfirst.1).trans_eq (by norm_num)
    exact (mul_le_mul hratioSmall hinv (inv_nonneg.mpr (abs_nonneg _)) (by norm_num)).trans_eq
      (by norm_num)
  have hInvLarge : 3 / 16 ≤ |second⁻¹ + ratio * first⁻¹| := by
    have hinv : 1 / 4 ≤ |second⁻¹| := by
      rw [abs_inv, one_div]
      exact inv_anti₀ hsecondPos hsecond.2
    have h := abs_sub_abs_le_abs_sub (second⁻¹) (-(ratio * first⁻¹))
    rw [sub_neg_eq_add, abs_neg] at h
    linarith
  rw [abs_mul]
  fin_cases phase
  · change (if (0 : Fin 3) = 2 then ratio else 1) / 32 ≤
      |first + ratio * second| * |second⁻¹ + ratio * first⁻¹|
    rw [ite_eq_right (by decide : (0 : Fin 3) ≠ 2)]
    exact (by norm_num : (1 : ℝ) / 32 ≤ 3 / 16 * (3 / 16)).trans
      (mul_le_mul hlarge hInvLarge (by norm_num) (abs_nonneg _))
  · change (if (1 : Fin 3) = 2 then ratio else 1) / 32 ≤
      |first| * |second⁻¹ + ratio * first⁻¹|
    rw [ite_eq_right (by decide : (1 : Fin 3) ≠ 2)]
    exact (by norm_num : (1 : ℝ) / 32 ≤ 1 / 4 * (3 / 16)).trans
      (mul_le_mul hfirst.1 hInvLarge (by norm_num) (abs_nonneg _))
  · change (if (2 : Fin 3) = 2 then ratio else 1) / 32 ≤
      |ratio * second| * |second⁻¹ + ratio * first⁻¹|
    simp only [ite_true, abs_mul, abs_of_pos hratio, mul_assoc]
    rw [div_eq_mul_inv]
    gcongr
    exact (by norm_num : (32 : ℝ)⁻¹ ≤ 1 / 4 * (3 / 16)).trans
      (mul_le_mul hsecond.1 hInvLarge (by norm_num) (abs_nonneg _))

private noncomputable def angularAmplitude (leftAngular rightAngular : ℝ → ℝ)
    (point : ℝ × ℝ) : ℂ :=
  ((point.2 - point.1) * leftAngular point.1 * rightAngular point.2 : ℝ)

private noncomputable def sectionAmplitude (leftAngular rightAngular vertical : ℝ → ℝ)
    (verticalRatio first second : ℝ) (point : ℝ × ℝ) : ℂ :=
  ((vertical (verticalRatio * first) * vertical second : ℝ) : ℂ) *
    angularAmplitude leftAngular rightAngular (first⁻¹ * point.1, second⁻¹ * point.2)

private theorem sectionAmplitude_derivative_bound
    {extent : ℝ} {leftAngular rightAngular vertical : ℝ → ℝ}
    (leftSmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) leftAngular)
    (rightSmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) rightAngular)
    (verticalSmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) vertical)
    (leftSupport : Function.support leftAngular ⊆ Set.Icc (-extent) extent)
    (rightSupport : Function.support rightAngular ⊆ Set.Icc (-extent) extent)
    (verticalSupport : Function.support vertical ⊆ {freq | |freq| ∈ Set.Icc (1 / 4) 4}) :
    ∃ bound : ℝ, 0 ≤ bound ∧
      (∀ (first second : ℝ) (point : ℝ × ℝ),
        ‖((vertical first * vertical second : ℝ) : ℂ) *
          angularAmplitude leftAngular rightAngular point‖ ≤ bound) ∧
      ∀ (verticalRatio first second : ℝ),
      1 / 4 ≤ |first| → 1 / 4 ≤ |second| →
      ContDiff ℝ 2 (sectionAmplitude leftAngular rightAngular vertical verticalRatio first second) ∧
      ∀ order : ℕ, order ≤ 2 → ∀ point,
        ‖iteratedFDeriv ℝ order
          (sectionAmplitude leftAngular rightAngular vertical verticalRatio first second) point‖ ≤
          bound := by
  let angular := angularAmplitude leftAngular rightAngular
  have hangDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) angular := by
    exact Complex.ofRealCLM.contDiff.comp (((contDiff_snd.sub contDiff_fst).mul
      (leftSmooth.comp contDiff_fst)).mul (rightSmooth.comp contDiff_snd))
  have hangSupport : HasCompactSupport angular := by
    refine (isCompact_Icc.prod isCompact_Icc : IsCompact
      (Set.Icc (-extent) extent ×ˢ Set.Icc (-extent) extent)).of_isClosed_subset isClosed_closure ?_
    apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
    intro point hp
    have hleft : leftAngular point.1 ≠ 0 := fun hz ↦ hp (by simp [angular, angularAmplitude, hz])
    have hright : rightAngular point.2 ≠ 0 := fun hz ↦ hp (by simp [angular, angularAmplitude, hz])
    exact ⟨leftSupport hleft, rightSupport hright⟩
  have hverticalSupport : HasCompactSupport vertical := by
    apply IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Set.Icc (-4 : ℝ) 4))
      isClosed_closure
    apply closure_minimal _ isClosed_Icc
    exact fun _ hp ↦ abs_le.mp (verticalSupport hp).2
  obtain ⟨angBound, hangBound, hang⟩ := exists_bound_iteratedFDeriv hangSupport hangDiff 2
  obtain ⟨vertBound, hvertBound, hvert⟩ :=
    exists_bound_iteratedFDeriv hverticalSupport verticalSmooth 0
  have hvertNorm (coord : ℝ) : ‖vertical coord‖ ≤ vertBound := by
    simpa only [norm_iteratedFDeriv_zero] using hvert 0 le_rfl coord
  have hvFactor (first second : ℝ) : ‖((vertical first * vertical second : ℝ) : ℂ)‖ ≤
      vertBound ^ 2 := by
    rw [Complex.norm_real, norm_mul, pow_two]
    exact mul_le_mul (hvertNorm _) (hvertNorm _) (norm_nonneg _) hvertBound
  refine ⟨vertBound ^ 2 * angBound * 16, by positivity, ?_, ?_⟩
  · intro first second point
    rw [norm_mul]
    have hnorm : ‖angular point‖ ≤ angBound := by
      simpa only [norm_iteratedFDeriv_zero] using hang 0 (by norm_num) point
    have h := mul_le_mul (hvFactor first second) hnorm (norm_nonneg _) (sq_nonneg vertBound)
    exact h.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
  intro verticalRatio first second hfirst hsecond
  let diagonal : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (first⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (second⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let vertFactor : ℂ := (vertical (verticalRatio * first) * vertical second : ℝ)
  let scaled := angular ∘ diagonal
  have hfactors : ‖vertFactor‖ ≤ vertBound ^ 2 := hvFactor _ _
  have hscaled : ContDiff ℝ 2 scaled :=
    (hangDiff.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).comp
      diagonal.contDiff
  have hdiag : ‖diagonal‖ ≤ 4 := by
    apply diagonal.opNorm_le_bound (by norm_num)
    intro point
    change ‖(first⁻¹ * point.1, second⁻¹ * point.2)‖ ≤ _
    rw [Prod.norm_def, max_le_iff, norm_mul, norm_mul]
    have hinv (freq : ℝ) (hfreq : 1 / 4 ≤ |freq|) : ‖freq⁻¹‖ ≤ 4 := by
      rw [Real.norm_eq_abs, abs_inv]
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hfreq).trans_eq (by norm_num)
    exact ⟨mul_le_mul (hinv _ hfirst) (norm_fst_le point) (norm_nonneg _) (by norm_num),
      mul_le_mul (hinv _ hsecond) (norm_snd_le point) (norm_nonneg _) (by norm_num)⟩
  refine ⟨contDiff_const.mul hscaled, fun order horder point ↦ ?_⟩
  change ‖iteratedFDeriv ℝ order (fun value ↦ vertFactor * scaled value) point‖ ≤ _
  rw [show (fun value ↦ vertFactor * scaled value) = (vertFactor • scaled) from rfl,
    iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (show ContDiffAt ℝ order scaled point from
      (hscaled.of_le (by exact_mod_cast horder)).contDiffAt), norm_smul]
  change ‖vertFactor‖ * ‖iteratedFDeriv ℝ order (angular ∘ diagonal) point‖ ≤ _
  rw [diagonal.iteratedFDeriv_comp_right (hangDiff.of_le
    (by norm_num : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))) point (by exact_mod_cast horder)]
  calc
    _ ≤ ‖vertFactor‖ * (‖iteratedFDeriv ℝ order angular (diagonal point)‖ *
        ∏ _ : Fin order, ‖diagonal‖) := by
      gcongr
      exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ vertBound ^ 2 * angBound * 16 := by
      rw [mul_assoc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
      · exact hang order horder _
      · exact (pow_le_pow_left₀ (norm_nonneg _) hdiag order).trans
          (by simpa only [show (4 : ℝ) ^ (2 : ℕ) = 16 by norm_num] using
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) horder)

private noncomputable def shearCutoff (angular vertical : ℝ → ℝ) (radius : ℝ)
    (point : ℝ × ℝ) : ℂ :=
  angular (point.1 / point.2) * vertical (point.2 / radius)

private theorem phaseNumerator_mul (phase : Fin 3) (scale first second : ℝ) :
    phaseNumerator phase (scale * first) (scale * second) =
      scale * phaseNumerator phase first second := by
  fin_cases phase
  · change scale * first + scale * second = scale * (first + second)
    ring
  · rfl
  · rfl

private theorem integrable_phasedShearIntegrand (phase : Fin 3)
    {leftCutoff rightCutoff left right : ℝ × ℝ → ℂ} {bound : ℝ}
    (hleftCut : Measurable leftCutoff) (hrightCut : Measurable rightCutoff)
    (hleft : MemLp left 2 volume) (hright : MemLp right 2 volume)
    (hbound : ∀ high low, ‖((low.1 / low.2 - high.1 / high.2 : ℝ) : ℂ)‖ *
      ‖leftCutoff high‖ * ‖rightCutoff low‖ ≤ bound)
    (output : ℝ × ℝ) :
    Integrable (fun low : ℝ × ℝ ↦
      let high := output - low
      let gap := low.1 / low.2 - high.1 / high.2
      (gap : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * phaseNumerator phase high.2 low.2 / gap) *
        leftCutoff high * rightCutoff low * left high * right low) := by
  let high (low : ℝ × ℝ) := output - low
  let gap (low : ℝ × ℝ) := low.1 / low.2 - (high low).1 / (high low).2
  let numerator (low : ℝ × ℝ) := phaseNumerator phase (high low).2 low.2
  have hpres := measurePreserving_plane_sub_left output
  have hhigh : Measurable high := hpres.measurable
  have hgap : Measurable gap := (measurable_fst.div measurable_snd).sub (hhigh.fst.div hhigh.snd)
  have hnum : Measurable numerator := by
    fin_cases phase
    · exact hhigh.snd.add measurable_snd
    · exact hhigh.snd
    · exact measurable_snd
  have hleftHigh := hleft.comp_measurePreserving hpres
  have hint := (hleftHigh.norm.integrable_mul hright.norm).const_mul bound
  refine hint.mono' ?_ (Filter.Eventually.of_forall fun low ↦ ?_)
  · have hgapC := Complex.continuous_ofReal.measurable.comp hgap
    have hphase : Measurable (fun low : ℝ × ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * numerator low / gap low)) :=
      Complex.continuous_exp.measurable.comp ((measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp hnum)).div hgapC)
    exact ((((hgapC.mul hphase).mul (hleftCut.comp hhigh)).mul hrightCut).aestronglyMeasurable.mul
      hleftHigh.aestronglyMeasurable).mul hright.aestronglyMeasurable
  · have hphase := congrArg ENNReal.toReal
      (enorm_exp_horizontalPhase_neg (numerator low) (gap low))
    simp only [toReal_enorm, ENNReal.toReal_one] at hphase
    change ‖(gap low : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * numerator low / gap low) *
      leftCutoff (high low) * rightCutoff low * left (high low) * right low‖ ≤
      bound * (‖left (high low)‖ * ‖right low‖)
    simp only [norm_mul, hphase, mul_one]
    rw [← mul_assoc bound]
    gcongr
    exact hbound _ _

private theorem shearCutoff_envelope {leftAngular rightAngular vertical : ℝ → ℝ}
    {bound : ℝ} (hbound : ∀ first second (point : ℝ × ℝ),
      ‖((vertical first * vertical second : ℝ) : ℂ) *
        angularAmplitude leftAngular rightAngular point‖ ≤ bound)
    (high low : ℝ) (first second : ℝ × ℝ) :
    ‖((second.1 / second.2 - first.1 / first.2 : ℝ) : ℂ)‖ *
      ‖shearCutoff leftAngular vertical high first‖ *
      ‖shearCutoff rightAngular vertical low second‖ ≤ bound := by
  have heq : ((second.1 / second.2 - first.1 / first.2 : ℝ) : ℂ) *
      shearCutoff leftAngular vertical high first * shearCutoff rightAngular vertical low second =
      ((vertical (first.2 / high) * vertical (second.2 / low) : ℝ) : ℂ) *
        angularAmplitude leftAngular rightAngular (first.1 / first.2, second.1 / second.2) := by
    simp only [shearCutoff, angularAmplitude, Complex.ofReal_mul]
    ring
  simpa only [← norm_mul, heq] using
    hbound (first.2 / high) (second.2 / low) (first.1 / first.2, second.1 / second.2)

private theorem phasedShearConvolution_horizontal_sections (phase : Fin 3)
    {leftAngular rightAngular vertical : ℝ → ℝ} {high low scale bound : ℝ}
    (hscale : 0 < scale) (hlow : 0 < low)
    (hleftAng : Measurable leftAngular) (hrightAng : Measurable rightAngular)
    (hvert : Measurable vertical)
    (hbound : ∀ first second (point : ℝ × ℝ),
      ‖((vertical first * vertical second : ℝ) : ℂ) *
        angularAmplitude leftAngular rightAngular point‖ ≤ bound)
    {left right : ℝ × ℝ → ℂ} (hleft : MemLp left 2 volume) (hright : MemLp right 2 volume)
    (output verticalOutput : ℝ) :
    phasedShearConvolution phase (shearCutoff leftAngular vertical high)
      (shearCutoff rightAngular vertical low) left right (scale * output, verticalOutput) =
      (low : ℂ) * ∫ vert : ℝ,
        let first := (verticalOutput - vert) / scale
        let second := vert / low
        horizontalOscillation scale (low / scale)
          (-phaseNumerator phase first ((low / scale) * second)) first⁻¹ second⁻¹
          (sectionAmplitude leftAngular rightAngular vertical (scale / high) first second)
          (fun horiz : ℝ ↦ left (scale * horiz, verticalOutput - vert))
          (fun horiz : ℝ ↦ right (low * horiz, vert)) output := by
  let leftCutoff := shearCutoff leftAngular vertical high
  let rightCutoff := shearCutoff rightAngular vertical low
  have hcutoff (angular : ℝ → ℝ) (hAngular : Measurable angular) (radius : ℝ) :
      Measurable (shearCutoff angular vertical radius) :=
    (Complex.continuous_ofReal.measurable.comp
      (hAngular.comp (measurable_fst.div measurable_snd))).mul
      (Complex.continuous_ofReal.measurable.comp (hvert.comp (measurable_snd.div_const radius)))
  let integrand (point : ℝ × ℝ) :=
    let first := (scale * output, verticalOutput) - point
    let gap := point.1 / point.2 - first.1 / first.2
    (gap : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * phaseNumerator phase first.2 point.2 / gap) *
      leftCutoff first * rightCutoff point * left first * right point
  have hint : Integrable integrand (volume.prod volume) :=
    integrable_phasedShearIntegrand phase (hcutoff _ hleftAng _) (hcutoff _ hrightAng _)
      hleft hright (shearCutoff_envelope hbound high low) _
  change (∫ point, integrand point ∂volume.prod volume) = _
  rw [integral_prod_symm _ hint, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun vert ↦ ?_)
  let first := (verticalOutput - vert) / scale
  let second := vert / low
  let ratio := low / scale
  have hcoord (coord : ℝ) : scale * output - low * coord = scale * (output - ratio * coord) := by
    dsimp only [ratio]
    field_simp
  have hfirst (coord : ℝ) : (scale * output - low * coord) / (verticalOutput - vert) =
      first⁻¹ * (output - ratio * coord) := by
    rw [hcoord]
    simp only [first, inv_div]
    simp only [div_eq_mul_inv]
    ring
  have hsecond (coord : ℝ) : (low * coord) / vert = second⁻¹ * coord := by
    simp only [second, inv_div]
    simp only [div_eq_mul_inv]
    ring
  have hvertical : scale / high * first = (verticalOutput - vert) / high := by
    dsimp only [first]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    field_simp [hscale.ne']
  have hnum : scale * phaseNumerator phase first (ratio * second) =
      phaseNumerator phase (verticalOutput - vert) vert := by
    rw [← phaseNumerator_mul]
    congr 1
    · dsimp only [first]
      exact mul_div_cancel₀ _ hscale.ne'
    · dsimp only [ratio, second]
      field_simp
  have hpoint (coord : ℝ) : integrand (low * coord, vert) =
      let horiz := output - ratio * coord
      let gap := second⁻¹ * coord - first⁻¹ * horiz
      Complex.exp (2 * Real.pi * Complex.I * scale *
        (-phaseNumerator phase first (ratio * second)) / gap) *
      sectionAmplitude leftAngular rightAngular vertical (scale / high) first second
        (horiz, coord) *
      left (scale * horiz, verticalOutput - vert) * right (low * coord, vert) := by
    dsimp only [integrand, leftCutoff, rightCutoff, shearCutoff, sectionAmplitude,
      angularAmplitude, Prod.mk_sub_mk]
    rw [hfirst, hsecond, hcoord, hvertical]
    have hphase (gap : ℝ) :
        -2 * (Real.pi : ℂ) * Complex.I * phaseNumerator phase (verticalOutput - vert) vert / gap =
          2 * (Real.pi : ℂ) * Complex.I * scale *
            (-phaseNumerator phase first (ratio * second)) / gap := by
      rw [← hnum, Complex.ofReal_mul]
      ring
    rw [hphase]
    simp only [Complex.ofReal_mul]
    ring
  have hchange := Measure.integral_comp_mul_left (fun coord ↦ integrand (coord, vert)) low
  rw [abs_of_pos (inv_pos.mpr hlow), Complex.real_smul] at hchange
  have hscaleBack : (∫ coord : ℝ, integrand (coord, vert)) =
      (low : ℂ) * ∫ coord : ℝ, integrand (low * coord, vert) := by
    rw [hchange, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hlow.ne',
      Complex.ofReal_one, one_mul]
  dsimp only
  rw [hscaleBack]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun coord ↦ by
    simpa only [Complex.ofReal_neg] using hpoint coord)

private theorem lintegral_enorm_integral_sq_le {α : Type*} [MeasurableSpace α]
    {outputMeasure : Measure α} [SFinite outputMeasure] {sectionMeasure : Measure ℝ}
    [SFinite sectionMeasure] {slice : α × ℝ → ℂ} (hsection : Measurable slice) :
    (∫⁻ output, ‖∫ coord, slice (output, coord) ∂sectionMeasure‖ₑ ^ (2 : ℕ) ∂outputMeasure) ≤
      sectionMeasure Set.univ *
        ∫⁻ coord, ∫⁻ output, ‖slice (output, coord)‖ₑ ^ (2 : ℕ) ∂outputMeasure ∂sectionMeasure := by
  have hsectionSq : Measurable (fun point ↦ ‖slice point‖ₑ ^ (2 : ℕ)) :=
    hsection.enorm.pow_const 2
  have hpoint (output : α) :
      ‖∫ coord, slice (output, coord) ∂sectionMeasure‖ₑ ^ (2 : ℕ) ≤
        sectionMeasure Set.univ * ∫⁻ coord, ‖slice (output, coord)‖ₑ ^ (2 : ℕ) ∂sectionMeasure := by
    have hmeas : Measurable (fun coord : ℝ ↦ ‖slice (output, coord)‖ₑ) :=
      hsection.enorm.comp measurable_prodMk_left
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq sectionMeasure
      Real.HolderConjugate.two_two (f := fun _ ↦ (1 : ℝ≥0∞))
      (g := fun coord ↦ ‖slice (output, coord)‖ₑ)
      aemeasurable_const hmeas.aemeasurable
    simp only [Pi.mul_apply, one_mul, lintegral_const, ENNReal.rpow_two] at hcs
    have hsquare (value : ℝ≥0∞) : (value ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = value := by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num
    refine (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans ?_
    simpa only [mul_pow, hsquare, one_pow, one_mul] using pow_le_pow_left' hcs 2
  calc
    _ ≤ ∫⁻ output, sectionMeasure Set.univ *
        (∫⁻ coord, ‖slice (output, coord)‖ₑ ^ (2 : ℕ) ∂sectionMeasure) ∂outputMeasure :=
      lintegral_mono hpoint
    _ = _ := by
      rw [lintegral_const_mul _ hsectionSq.lintegral_prod_right',
        lintegral_lintegral_swap hsectionSq.aemeasurable]

private theorem lintegral_scaledSectionSq {scale : ℝ} (hscale : 0 < scale)
    {input : ℝ × ℝ → ℂ} (hinput : Measurable input) :
    (∫⁻ vert : ℝ, ∫⁻ horiz : ℝ, ‖input (scale * horiz, vert)‖ₑ ^ (2 : ℕ)) =
      ENNReal.ofReal scale⁻¹ * eLpNorm input 2 volume ^ (2 : ℕ) := by
  have hmeas : Measurable (fun point : ℝ × ℝ ↦ ‖input point‖ₑ ^ (2 : ℕ)) :=
    hinput.enorm.pow_const 2
  rw [← lintegral_sq_enorm_eq_eLpNorm_sq hinput.aestronglyMeasurable]
  have heq (vert : ℝ) : (∫⁻ horiz, ‖input (scale * horiz, vert)‖ₑ ^ (2 : ℕ)) =
      ENNReal.ofReal scale⁻¹ * ∫⁻ horiz, ‖input (horiz, vert)‖ₑ ^ (2 : ℕ) := by
    rw [lintegral_comp_mul_left (function := fun horiz ↦ ‖input (horiz, vert)‖ₑ ^ (2 : ℕ))
      hscale.ne', abs_of_pos (inv_pos.mpr hscale)]
  simp_rw [heq]
  rw [lintegral_const_mul _ hmeas.lintegral_prod_left',
    ← lintegral_prod_symm _ hmeas.aemeasurable]
  rfl

private theorem ae_memLp_scaledSection {scale : ℝ} (hscale : 0 < scale)
    {input : ℝ × ℝ → ℂ} (hinput : Measurable input) (hlp : MemLp input 2 volume) :
    ∀ᵐ vert : ℝ ∂volume, MemLp (fun horiz : ℝ ↦ input (scale * horiz, vert)) 2 volume := by
  have hmeas : Measurable (fun pair : ℝ × ℝ ↦ ‖input (scale * pair.1, pair.2)‖ₑ ^ (2 : ℕ)) :=
    (hinput.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)).enorm.pow_const 2
  have hfinite : (∫⁻ vert : ℝ, ∫⁻ horiz : ℝ, ‖input (scale * horiz, vert)‖ₑ ^ (2 : ℕ)) ≠ ∞ := by
    rw [lintegral_scaledSectionSq hscale hinput]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_lt_top hlp.eLpNorm_lt_top).ne
  filter_upwards [ae_lt_top hmeas.lintegral_prod_left' hfinite] with vert hvert
  have hslice : Measurable (fun horiz : ℝ ↦ input (scale * horiz, vert)) :=
    hinput.comp ((measurable_const.mul measurable_id).prodMk measurable_const)
  refine ⟨hslice.aestronglyMeasurable, ?_⟩
  by_contra! hinf
  have h := (lintegral_sq_enorm_eq_eLpNorm_sq (μ := volume) hslice.aestronglyMeasurable).symm
  rw [top_unique hinf, ENNReal.top_pow (by decide)] at h
  exact hvert.ne h.symm

private theorem measurable_phaseNumerator (phase : Fin 3) :
    Measurable (fun point : ℝ × ℝ ↦ phaseNumerator phase point.1 point.2) := by
  fin_cases phase
  · exact measurable_fst.add measurable_snd
  · exact measurable_fst
  · exact measurable_snd

private noncomputable def shearSection (phase : Fin 3) (leftAngular rightAngular vertical : ℝ → ℝ)
    (high low scale : ℝ) (left right : ℝ × ℝ → ℂ) (point : (ℝ × ℝ) × ℝ) : ℂ :=
  let first := (point.1.2 - point.2) / scale
  let second := point.2 / low
  let ratio := low / scale
  horizontalOscillation scale ratio (-phaseNumerator phase first (ratio * second))
    first⁻¹ second⁻¹
    (sectionAmplitude leftAngular rightAngular vertical (scale / high) first second)
    (fun horiz ↦ left (scale * horiz, point.1.2 - point.2))
    (fun horiz ↦ right (low * horiz, point.2)) point.1.1

private theorem measurable_shearSection (phase : Fin 3)
    {leftAngular rightAngular vertical : ℝ → ℝ} {high low scale : ℝ} {left right : ℝ × ℝ → ℂ}
    (hleftAng : Measurable leftAngular) (hrightAng : Measurable rightAngular)
    (hvert : Measurable vertical) (hleft : Measurable left) (hright : Measurable right) :
    Measurable (shearSection phase leftAngular rightAngular vertical high low scale
      left right) := by
  let kernel (point : ((ℝ × ℝ) × ℝ) × ℝ) : ℂ :=
    let out := point.1.1
    let vert := point.1.2
    let coord := point.2
    let first := (out.2 - vert) / scale
    let second := vert / low
    let ratio := low / scale
    let horiz := out.1 - ratio * coord
    let gap := second⁻¹ * coord - first⁻¹ * horiz
    Complex.exp (2 * Real.pi * Complex.I * scale *
      ((-phaseNumerator phase first (ratio * second) : ℝ) : ℂ) / gap) *
      sectionAmplitude leftAngular rightAngular vertical (scale / high) first second
        (horiz, coord) *
      left (scale * horiz, out.2 - vert) * right (low * coord, vert)
  have hkernel : Measurable kernel := by
    dsimp only [kernel, sectionAmplitude, angularAmplitude]
    have hnum : Measurable (fun point : ((ℝ × ℝ) × ℝ) × ℝ ↦
        phaseNumerator phase ((point.1.1.2 - point.1.2) / scale)
          (low / scale * (point.1.2 / low))) :=
      (measurable_phaseNumerator phase).comp
        (((measurable_fst.fst.snd.sub measurable_fst.snd).div_const _).prodMk
          (measurable_const.mul (measurable_fst.snd.div_const _)))
    fun_prop (disch := assumption)
  exact (hkernel.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

private theorem sectionAmplitude_support {extent lowerGap upperGap : ℝ}
    {leftAngular rightAngular vertical : ℝ → ℝ} {verticalRatio first second : ℝ}
    (leftSupport : Function.support leftAngular ⊆ Set.Icc (-extent) extent)
    (rightSupport : Function.support rightAngular ⊆ Set.Icc (-extent) extent)
    (hsep : IsSeparated (Function.support leftAngular) (Function.support rightAngular)
      lowerGap upperGap) (hfirst : |first| ≤ 256) (hsecond : |second| ≤ 256)
    (hfirstNe : first ≠ 0) (hsecondNe : second ≠ 0) :
    Function.support (sectionAmplitude leftAngular rightAngular vertical
      verticalRatio first second) ⊆
      {point | |point.1| ≤ 256 * max extent 0 ∧ |point.2| ≤ 256 * max extent 0 ∧
        second⁻¹ * point.2 - first⁻¹ * point.1 ∈ Set.Icc lowerGap upperGap} := by
  intro point hp
  have hl : leftAngular (first⁻¹ * point.1) ≠ 0 := fun hz ↦
    hp (by simp [sectionAmplitude, angularAmplitude, hz])
  have hr : rightAngular (second⁻¹ * point.2) ≠ 0 := fun hz ↦
    hp (by simp [sectionAmplitude, angularAmplitude, hz])
  have hcoord (factor coord : ℝ) (hf : factor ≠ 0) (hfUpper : |factor| ≤ 256)
      (hc : factor⁻¹ * coord ∈ Set.Icc (-extent) extent) : |coord| ≤ 256 * max extent 0 := by
    have heq : factor * (factor⁻¹ * coord) = coord := by field_simp
    rw [← heq, abs_mul]
    exact mul_le_mul hfUpper ((abs_le.mpr hc).trans (le_max_left _ _)) (abs_nonneg _)
      (by norm_num)
  exact ⟨hcoord _ _ hfirstNe hfirst (leftSupport hl),
    hcoord _ _ hsecondNe hsecond (rightSupport hr), hsep hl hr⟩

private theorem inverse_mem_slopeBand {freq : ℝ} (hfreq : |freq| ∈ Set.Icc (1 / 4) 256) :
    |freq⁻¹| ∈ Set.Icc (1 / 256) 4 := by
  rw [abs_inv]
  exact ⟨by simpa only [one_div] using
      inv_anti₀ ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hfreq.1) hfreq.2,
    (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hfreq.1).trans_eq (by norm_num)⟩

private theorem shearSection_eq_zero {phase : Fin 3} {leftAngular rightAngular vertical : ℝ → ℝ}
    {high low scale : ℝ} {left right : ℝ × ℝ → ℂ} {point : (ℝ × ℝ) × ℝ}
    (hzero : vertical (scale / high * ((point.1.2 - point.2) / scale)) = 0 ∨
      vertical (point.2 / low) = 0) :
    shearSection phase leftAngular rightAngular vertical high low scale left right point = 0 := by
  rcases hzero with hz | hz <;> simp [shearSection, horizontalOscillation, sectionAmplitude, hz]

private theorem lintegral_shearSection_sq_le
    {phase : Fin 3} {leftAngular rightAngular vertical : ℝ → ℝ} {high low scale : ℝ}
    {left right : ℝ × ℝ → ℂ} {band : Set ℝ} {constant : ℝ≥0∞} {gain : ℝ}
    (hscale : 0 < scale) (hlow : 0 < low)
    (hleft : Measurable left) (hright : Measurable right)
    (hleftLp : MemLp left 2 volume) (hrightLp : MemLp right 2 volume)
    (hband : MeasurableSet band)
    (hslice : Measurable (shearSection phase leftAngular rightAngular vertical high low scale
      left right))
    (hbound : ∀ outVert ∈ band, ∀ vert : ℝ,
      MemLp (fun horiz : ℝ ↦ left (scale * horiz, outVert - vert)) 2 volume →
      MemLp (fun horiz : ℝ ↦ right (low * horiz, vert)) 2 volume →
      eLpNorm (fun horiz ↦ shearSection phase leftAngular rightAngular vertical high low scale
        left right ((horiz, outVert), vert)) 2 volume ≤
        constant * ENNReal.ofReal gain *
          eLpNorm (fun horiz : ℝ ↦ left (scale * horiz, outVert - vert)) 2 volume *
          eLpNorm (fun horiz : ℝ ↦ right (low * horiz, vert)) 2 volume) :
    (∫⁻ vert : ℝ in Set.Icc (-4 * low) (4 * low),
      ∫⁻ point, ‖shearSection phase leftAngular rightAngular vertical high low scale
        left right (point, vert)‖ₑ ^ (2 : ℕ) ∂(volume.prod (volume.restrict band))) ≤
      (constant * ENNReal.ofReal gain) ^ (2 : ℕ) *
        (ENNReal.ofReal scale⁻¹ * eLpNorm left 2 volume ^ (2 : ℕ)) *
        (ENNReal.ofReal low⁻¹ * eLpNorm right 2 volume ^ (2 : ℕ)) := by
  let window := Set.Icc (-4 * low) (4 * low)
  let slice := shearSection phase leftAngular rightAngular vertical high low scale left right
  let leftSq (vert : ℝ) := ∫⁻ horiz : ℝ, ‖left (scale * horiz, vert)‖ₑ ^ (2 : ℕ)
  let rightSq (vert : ℝ) := ∫⁻ horiz : ℝ, ‖right (low * horiz, vert)‖ₑ ^ (2 : ℕ)
  let coeff := (constant * ENNReal.ofReal gain) ^ (2 : ℕ)
  have hleftSq : Measurable leftSq :=
    ((hleft.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)).enorm.pow_const
      (2 : ℕ)).lintegral_prod_left'
  have hrightSq : Measurable rightSq :=
    ((hright.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)).enorm.pow_const
      (2 : ℕ)).lintegral_prod_left'
  have hrightAE : ∀ᵐ vert : ℝ ∂volume.restrict window,
      MemLp (fun horiz : ℝ ↦ right (low * horiz, vert)) 2 volume :=
    ae_restrict_of_ae (ae_memLp_scaledSection hlow hright hrightLp)
  have hintermediate : (∫⁻ vert in window,
        ∫⁻ point, ‖slice (point, vert)‖ₑ ^ (2 : ℕ) ∂(volume.prod (volume.restrict band))) ≤
      ∫⁻ vert in window, (coeff * ∫⁻ outVert, leftSq outVert) * rightSq vert := by
    apply lintegral_mono_ae
    filter_upwards [hrightAE] with vert hrightVert
    have hleftAE : ∀ᵐ outVert : ℝ ∂volume.restrict band,
        MemLp (fun horiz : ℝ ↦ left (scale * horiz, outVert - vert)) 2 volume :=
      ae_restrict_of_ae (by
        simpa only [sub_eq_add_neg] using
          (measurePreserving_add_right (volume : Measure ℝ) (-vert)).quasiMeasurePreserving.ae
            (ae_memLp_scaledSection hscale hleft hleftLp))
    have hmeas : Measurable (fun point : ℝ × ℝ ↦ ‖slice (point, vert)‖ₑ ^ (2 : ℕ)) :=
      (hslice.comp measurable_prodMk_right).enorm.pow_const 2
    rw [lintegral_prod_symm _ hmeas.aemeasurable]
    calc
      _ ≤ ∫⁻ outVert in band, coeff * leftSq (outVert - vert) * rightSq vert := by
        apply lintegral_mono_ae
        filter_upwards [hleftAE, ae_restrict_mem hband] with outVert hleftVert houtVert
        have hsliceMeas : Measurable (fun horiz : ℝ ↦ slice ((horiz, outVert), vert)) :=
          hslice.comp (measurable_prodMk_right.comp measurable_prodMk_right)
        rw [lintegral_sq_enorm_eq_eLpNorm_sq hsliceMeas.aestronglyMeasurable]
        simpa only [mul_pow, coeff, leftSq, rightSq,
          ← lintegral_sq_enorm_eq_eLpNorm_sq hleftVert.aestronglyMeasurable,
          ← lintegral_sq_enorm_eq_eLpNorm_sq hrightVert.aestronglyMeasurable] using
          pow_le_pow_left' (hbound outVert houtVert vert hleftVert hrightVert) 2
      _ ≤ ∫⁻ outVert : ℝ, coeff * leftSq (outVert - vert) * rightSq vert :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        have hm : Measurable (fun outVert ↦ leftSq (outVert - vert)) :=
          hleftSq.comp (measurable_id.sub_const _)
        have hm' : Measurable (fun outVert ↦ coeff * leftSq (outVert - vert)) :=
          measurable_const.mul hm
        rw [lintegral_mul_const (rightSq vert) hm', lintegral_const_mul coeff hm]
        have hshift := lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) leftSq (-vert)
        simpa only [sub_eq_add_neg] using congrArg (fun value ↦ coeff * value * rightSq vert) hshift
  apply hintermediate.trans
  change (∫⁻ vert in window, (coeff * ∫⁻ outVert, leftSq outVert) * rightSq vert) ≤ _
  rw [lintegral_const_mul _ hrightSq]
  gcongr
  · exact le_of_eq (lintegral_scaledSectionSq hscale hleft)
  · exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq
      (lintegral_scaledSectionSq hlow hright)

private theorem ofReal_mul_inv_cancel {scale : ℝ} (hscale : 0 < scale) :
    ENNReal.ofReal scale * ENNReal.ofReal scale⁻¹ = 1 := by
  rw [← ENNReal.ofReal_mul hscale.le, mul_inv_cancel₀ hscale.ne', ENNReal.ofReal_one]

private theorem lintegral_shearOutput_sq_le
    {phase : Fin 3} {leftAngular rightAngular vertical : ℝ → ℝ} {high low scale : ℝ}
    {left right : ℝ × ℝ → ℂ} {band : Set ℝ} {constant : ℝ≥0∞} {gain : ℝ}
    (hscale : 0 < scale) (hlow : 0 < low)
    (hleft : Measurable left) (hright : Measurable right)
    (hleftLp : MemLp left 2 volume) (hrightLp : MemLp right 2 volume)
    (hband : MeasurableSet band)
    (hslice : Measurable (shearSection phase leftAngular rightAngular vertical high low scale
      left right))
    (houtput : ∀ horiz vert,
      phasedShearConvolution phase (shearCutoff leftAngular vertical high)
        (shearCutoff rightAngular vertical low) left right (scale * horiz, vert) =
        (low : ℂ) * ∫ coord in Set.Icc (-4 * low) (4 * low),
          shearSection phase leftAngular rightAngular vertical high low scale
            left right ((horiz, vert), coord))
    (hbound : ∀ outVert ∈ band, ∀ vert : ℝ,
      MemLp (fun horiz : ℝ ↦ left (scale * horiz, outVert - vert)) 2 volume →
      MemLp (fun horiz : ℝ ↦ right (low * horiz, vert)) 2 volume →
      eLpNorm (fun horiz ↦ shearSection phase leftAngular rightAngular vertical high low scale
        left right ((horiz, outVert), vert)) 2 volume ≤
        constant * ENNReal.ofReal gain *
          eLpNorm (fun horiz : ℝ ↦ left (scale * horiz, outVert - vert)) 2 volume *
          eLpNorm (fun horiz : ℝ ↦ right (low * horiz, vert)) 2 volume) :
    (∫⁻ vert in band, ∫⁻ horiz, ‖phasedShearConvolution phase
      (shearCutoff leftAngular vertical high) (shearCutoff rightAngular vertical low)
        left right (horiz, vert)‖ₑ ^ (2 : ℕ)) ≤
      8 * (constant * ENNReal.ofReal (low * gain) * eLpNorm left 2 volume *
        eLpNorm right 2 volume) ^ (2 : ℕ) := by
  let window := Set.Icc (-4 * low) (4 * low)
  let slice := shearSection phase leftAngular rightAngular vertical high low scale left right
  let output := phasedShearConvolution phase (shearCutoff leftAngular vertical high)
    (shearCutoff rightAngular vertical low) left right
  let normalized (point : ℝ × ℝ) := ∫ coord in window, slice (point, coord)
  have hnorm : Measurable normalized := hslice.stronglyMeasurable.integral_prod_right'.measurable
  have hnormSq : Measurable (fun point ↦ ‖normalized point‖ₑ ^ (2 : ℕ)) := hnorm.enorm.pow_const 2
  have hlowNorm : ‖(low : ℂ)‖ₑ = ENNReal.ofReal low := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlow]
  have hscaleIntegral (vert : ℝ) : (∫⁻ horiz : ℝ, ‖output (horiz, vert)‖ₑ ^ (2 : ℕ)) =
      (ENNReal.ofReal scale * ENNReal.ofReal low ^ (2 : ℕ)) *
        ∫⁻ horiz : ℝ, ‖normalized (horiz, vert)‖ₑ ^ (2 : ℕ) := by
    have heq := lintegral_comp_mul_left
      (function := fun horiz ↦ ‖output (horiz, vert)‖ₑ ^ (2 : ℕ)) hscale.ne'
    rw [abs_of_pos (inv_pos.mpr hscale)] at heq
    have hp (horiz : ℝ) : ‖output (scale * horiz, vert)‖ₑ ^ (2 : ℕ) =
        ENNReal.ofReal low ^ (2 : ℕ) * ‖normalized (horiz, vert)‖ₑ ^ (2 : ℕ) := by
      rw [show output (scale * horiz, vert) = (low : ℂ) * normalized (horiz, vert)
        from houtput horiz vert, enorm_mul, hlowNorm, mul_pow]
    simp_rw [hp] at heq
    have hm : Measurable (fun horiz : ℝ ↦ ‖normalized (horiz, vert)‖ₑ ^ (2 : ℕ)) :=
      hnormSq.comp measurable_prodMk_right
    rw [lintegral_const_mul _ hm] at heq
    have hh := congrArg (ENNReal.ofReal scale * ·) heq
    simpa only [← mul_assoc, ofReal_mul_inv_cancel hscale, one_mul] using hh.symm
  have hwindow : (volume.restrict window) Set.univ = ENNReal.ofReal (8 * low) := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    change volume (Set.Icc (-4 * low) (4 * low)) = _
    rw [Real.volume_Icc]
    congr 1
    ring
  change (∫⁻ vert in band, ∫⁻ horiz, ‖output (horiz, vert)‖ₑ ^ (2 : ℕ)) ≤ _
  simp_rw [hscaleIntegral]
  rw [lintegral_const_mul _ hnormSq.lintegral_prod_left', ← lintegral_prod_symm _
    hnormSq.aemeasurable]
  refine (mul_le_mul_right (lintegral_enorm_integral_sq_le
    (outputMeasure := volume.prod (volume.restrict band))
    (sectionMeasure := volume.restrict window) hslice) _).trans ?_
  rw [hwindow]
  refine (mul_le_mul_right (mul_le_mul_right (lintegral_shearSection_sq_le hscale hlow
    hleft hright hleftLp hrightLp hband hslice hbound) _) _).trans_eq ?_
  rw [ENNReal.ofReal_mul hlow.le, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
  simp only [mul_pow, ENNReal.ofReal_ofNat]
  calc
    _ = (ENNReal.ofReal scale * ENNReal.ofReal scale⁻¹) *
        (ENNReal.ofReal low * ENNReal.ofReal low⁻¹) *
        (8 * (constant ^ (2 : ℕ) * ENNReal.ofReal low ^ (2 : ℕ) *
          ENNReal.ofReal gain ^ (2 : ℕ) * eLpNorm left 2 volume ^ (2 : ℕ) *
          eLpNorm right 2 volume ^ (2 : ℕ))) := by ring
    _ = _ := by
      rw [ofReal_mul_inv_cancel hscale, ofReal_mul_inv_cancel hlow, one_mul, one_mul]
      simp only [mul_assoc]

private theorem shearCutoff_eq_zero_of_abs_fst_gt {angular vertical : ℝ → ℝ} {extent radius : ℝ}
    (hradius : 0 < radius) (hang : Function.support angular ⊆ Set.Icc (-extent) extent)
    (hvert : Function.support vertical ⊆ {freq | |freq| ∈ Set.Icc (1 / 4) 4})
    {point : ℝ × ℝ} (hpoint : 4 * radius * max extent 0 < |point.1|) :
    shearCutoff angular vertical radius point = 0 := by
  by_contra hne
  have ha : angular (point.1 / point.2) ≠ 0 := fun hz ↦ hne (by simp [shearCutoff, hz])
  have hv : vertical (point.2 / radius) ≠ 0 := fun hz ↦ hne (by simp [shearCutoff, hz])
  have haBound : |point.1 / point.2| ≤ max extent 0 :=
    (abs_le.mpr (hang ha)).trans (le_max_left _ _)
  have hvBand : |point.2 / radius| ∈ Set.Icc (1 / 4) 4 := hvert hv
  rw [abs_div, abs_of_pos hradius] at hvBand
  have hsecondNe : point.2 ≠ 0 := by
    intro hz
    have hh := hvBand.1
    rw [hz, abs_zero, zero_div] at hh
    norm_num at hh
  have hvBound := (div_le_iff₀ hradius).mp hvBand.2
  rw [abs_div] at haBound
  have haBound' := (div_le_iff₀ (abs_pos.mpr hsecondNe)).mp haBound
  exact hpoint.not_ge (haBound'.trans (by
    rw [mul_comm (4 * radius)]
    exact mul_le_mul_of_nonneg_left hvBound (le_max_right _ _)))

private theorem lintegral_shearStrip_sq_le
    {phase : Fin 3} {leftAngular rightAngular vertical : ℝ → ℝ} {extent high low bound : ℝ}
    (hlow : 0 < low) (horder : low ≤ high) (hcompar : high ≤ 64 * low)
    (leftSupport : Function.support leftAngular ⊆ Set.Icc (-extent) extent)
    (rightSupport : Function.support rightAngular ⊆ Set.Icc (-extent) extent)
    (verticalSupport : Function.support vertical ⊆ {freq | |freq| ∈ Set.Icc (1 / 4) 4})
    (hbound : ∀ first second (point : ℝ × ℝ),
      ‖((vertical first * vertical second : ℝ) : ℂ) *
        angularAmplitude leftAngular rightAngular point‖ ≤ bound)
    {left right : ℝ × ℝ → ℂ} (hleft : MemLp left 2 volume) (hright : MemLp right 2 volume) :
    (∫⁻ vert in Set.Icc (-(low ^ (4 / 5 : ℝ))) (low ^ (4 / 5 : ℝ)),
      ∫⁻ horiz, ‖phasedShearConvolution phase (shearCutoff leftAngular vertical high)
        (shearCutoff rightAngular vertical low) left right (horiz, vert)‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal (1040 * max extent 0) * (ENNReal.ofReal bound *
        ENNReal.ofReal (low ^ (9 / 10 : ℝ)) * eLpNorm left 2 volume *
        eLpNorm right 2 volume) ^ (2 : ℕ) := by
  let radius := 260 * low * max extent 0
  let delta := low ^ (4 / 5 : ℝ)
  let output := phasedShearConvolution phase (shearCutoff leftAngular vertical high)
    (shearCutoff rightAngular vertical low) left right
  let pointBound := ENNReal.ofReal bound * eLpNorm left 2 volume * eLpNorm right 2 volume
  have hvanish (horiz vert : ℝ) (hout : radius < |horiz|) : output (horiz, vert) = 0 := by
    unfold output phasedShearConvolution
    rw [← integral_zero (ℝ × ℝ) ℂ (μ := (volume : Measure (ℝ × ℝ)))]
    apply integral_congr_ae
    filter_upwards with point
    have hsum := abs_sub_le horiz point.1 0
    simp only [sub_zero] at hsum
    have hrad : 4 * high * max extent 0 + 4 * low * max extent 0 ≤ radius := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (le_max_right _ _)
    by_cases hh : 4 * high * max extent 0 < |horiz - point.1|
    · have hz := shearCutoff_eq_zero_of_abs_fst_gt (hlow.trans_le horder)
        leftSupport verticalSupport (point := (horiz, vert) - point) hh
      simp only [hz, mul_zero, zero_mul]
    · have hh' : 4 * low * max extent 0 < |point.1| := by linarith
      have hz := shearCutoff_eq_zero_of_abs_fst_gt hlow rightSupport verticalSupport
        (point := point) hh'
      simp only [hz, mul_zero, zero_mul]
  have hpoint (horiz vert : ℝ) : ‖output (horiz, vert)‖ₑ ≤ pointBound := by
    apply enorm_phasedShearConvolution_le phase _ hleft.aestronglyMeasurable
      hright.aestronglyMeasurable
    intro hi lo
    rw [← enorm_mul, ← enorm_mul, ← ofReal_norm, norm_mul, norm_mul]
    exact ENNReal.ofReal_le_ofReal (shearCutoff_envelope hbound high low hi lo)
  have hstrip (vert : ℝ) : (∫⁻ horiz, ‖output (horiz, vert)‖ₑ ^ (2 : ℕ)) ≤
      pointBound ^ (2 : ℕ) * ENNReal.ofReal (2 * radius) := by
    rw [← lintegral_add_compl _ (measurableSet_Icc (a := -radius) (b := radius))]
    have hz : (∫⁻ horiz in (Set.Icc (-radius) radius)ᶜ,
        ‖output (horiz, vert)‖ₑ ^ (2 : ℕ)) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with horiz hh
      have hout : radius < |horiz| := lt_of_not_ge (fun h ↦ hh (abs_le.mp h))
      rw [hvanish _ _ hout, enorm_zero, zero_pow (by decide)]
      rfl
    rw [hz, add_zero]
    refine (lintegral_mono fun horiz ↦ pow_le_pow_left' (hpoint horiz vert) 2).trans_eq ?_
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    congr 2
    ring
  change (∫⁻ vert in Set.Icc (-delta) delta, ∫⁻ horiz, ‖output (horiz, vert)‖ₑ ^ (2 : ℕ)) ≤ _
  refine (lintegral_mono hstrip).trans_eq ?_
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  have harea : ENNReal.ofReal (2 * radius) * ENNReal.ofReal (delta - -delta) =
      ENNReal.ofReal (1040 * max extent 0) *
        ENNReal.ofReal (low ^ (9 / 10 : ℝ)) ^ (2 : ℕ) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * radius),
      ← ENNReal.ofReal_pow (Real.rpow_nonneg hlow.le _) 2,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1040 * max extent 0),
      ← Real.rpow_mul_natCast hlow.le]
    apply congrArg ENNReal.ofReal
    dsimp only [radius, delta]
    rw [show ((9 / 10 : ℝ) * (2 : ℕ)) = 1 + 4 / 5 by norm_num,
      Real.rpow_add hlow, Real.rpow_one]
    ring
  rw [mul_assoc, harea]
  simp only [pointBound, mul_pow]
  ring

private theorem phasedShearConvolution_congr {phase : Fin 3} {leftCutoff rightCutoff : ℝ × ℝ → ℂ}
    {left left' right right' : ℝ × ℝ → ℂ} (hl : left =ᵐ[volume] left')
    (hr : right =ᵐ[volume] right') :
    phasedShearConvolution phase leftCutoff rightCutoff left right =
      phasedShearConvolution phase leftCutoff rightCutoff left' right' := by
  funext output
  apply integral_congr_ae
  filter_upwards [(measurePreserving_plane_sub_left output).quasiMeasurePreserving.ae_eq_comp
    hl, hr]
    with point hl hr
  change left (output - point) = left' (output - point) at hl
  dsimp only
  rw [hl, hr]

private theorem phase_decay_le {intensity reference divisor : ℝ}
    (href : 0 < reference) (hdiv : 1 ≤ divisor) (hint : reference / divisor ≤ intensity) :
    (if intensity = 0 then 1 else min 1 (intensity ^ (-1 / 6 : ℝ))) ≤
      divisor ^ (1 / 6 : ℝ) * min 1 (reference ^ (-1 / 6 : ℝ)) := by
  have hdivPos : 0 < divisor := zero_lt_one.trans_le hdiv
  rw [ite_eq_right ((div_pos href hdivPos).trans_le hint).ne', mul_min_of_nonneg _ _
    (Real.rpow_nonneg hdivPos.le _)]
  refine le_min ((min_le_left _ _).trans ?_) ((min_le_right _ _).trans ?_)
  · rw [mul_one]
    exact Real.one_le_rpow hdiv (by norm_num)
  · refine (Real.rpow_le_rpow_of_nonpos (div_pos href hdivPos) hint (by norm_num)).trans_eq ?_
    rw [Real.div_rpow href.le hdivPos.le, show (-1 / 6 : ℝ) = -(1 / 6) by ring,
      Real.rpow_neg hdivPos.le, div_inv_eq_mul, mul_comm]

private theorem mul_rpow_neg_sixth {low : ℝ} (hlow : 0 < low) (exponent : ℝ) :
    low * (low ^ exponent) ^ (-1 / 6 : ℝ) = low ^ (1 - exponent / 6 : ℝ) := by
  calc
    _ = low ^ (1 : ℝ) * low ^ (exponent * (-1 / 6 : ℝ)) := by
      rw [Real.rpow_one, Real.rpow_mul hlow.le]
    _ = _ := by rw [← Real.rpow_add hlow]; congr 1; ring

theorem eLpNorm_phasedShearConvolution_le
    (extent lowerGap upperGap : ℝ) (hgap : 0 < lowerGap)
    (leftAngular rightAngular vertical : ℝ → ℝ)
    (leftSmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) leftAngular)
    (rightSmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) rightAngular)
    (verticalSmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) vertical)
    (leftSupport : Function.support leftAngular ⊆ Icc (-extent) extent)
    (rightSupport : Function.support rightAngular ⊆ Icc (-extent) extent)
    (verticalSupport : Function.support vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4})
    (hsep : IsSeparated (Function.support leftAngular) (Function.support rightAngular)
      lowerGap upperGap) :
    ∃ constant : ℝ≥0∞, constant < ∞ ∧
      ∀ (high low : ℝ), 1 ≤ low → low ≤ high → ∀ (phase : Fin 3),
        ∀ (left right : ℝ × ℝ → ℂ), MemLp left 2 volume → MemLp right 2 volume →
          let cutoff (angular : ℝ → ℝ) (radius : ℝ) (point : ℝ × ℝ) : ℂ :=
            angular (point.1 / point.2) * vertical (point.2 / radius)
          let bound := if high / low ≤ 64 then low ^ (9 / 10 : ℝ) else
            if phase = 2 then low * min 1 ((low / (high / low)) ^ (-1 / 6 : ℝ)) else
              low ^ (5 / 6 : ℝ)
          eLpNorm (phasedShearConvolution phase (cutoff leftAngular high)
            (cutoff rightAngular low) left right) 2 volume ≤
              constant * ENNReal.ofReal bound * eLpNorm left 2 volume * eLpNorm right 2 volume := by
  obtain ⟨bound, _, henvelope, hderiv⟩ :=
    sectionAmplitude_derivative_bound leftSmooth rightSmooth verticalSmooth leftSupport rightSupport
      verticalSupport
  obtain ⟨osc, hosc, hoscBound⟩ := eLpNorm_horizontalOscillation_le (256 * max extent 0)
    (1 / 256) 4 lowerGap upperGap bound (by norm_num) hgap
  let divisor : ℝ := 1024 * 1040
  let factor := divisor ^ (1 / 6 : ℝ)
  have hfactor : 0 ≤ factor := Real.rpow_nonneg (by norm_num [divisor]) _
  let decaySq := 8 * (osc * ENNReal.ofReal factor) ^ (2 : ℕ)
  let stripSq := ENNReal.ofReal (1040 * max extent 0) * ENNReal.ofReal bound ^ (2 : ℕ)
  let constant := (decaySq + stripSq) ^ (1 / 2 : ℝ)
  have hconstantSq : constant ^ (2 : ℕ) = decaySq + stripSq := by
    rw [show constant = (decaySq + stripSq) ^ (1 / 2 : ℝ) from rfl,
      ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hconstant : constant < ∞ := by
    apply lt_top_iff_ne_top.mpr
    intro ht
    rw [ht, ENNReal.top_pow (by decide)] at hconstantSq
    have hd : decaySq < ∞ := ENNReal.mul_lt_top (by norm_num)
      (ENNReal.pow_lt_top (ENNReal.mul_lt_top hosc ENNReal.ofReal_lt_top))
    have hs : stripSq < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    exact (ENNReal.add_lt_top.mpr ⟨hd, hs⟩).ne hconstantSq.symm
  refine ⟨constant, hconstant, ?_⟩
  intro high low hlow horder phase left right hleftLp hrightLp
  dsimp only
  change eLpNorm (phasedShearConvolution phase (shearCutoff leftAngular vertical high)
    (shearCutoff rightAngular vertical low) left right) 2 volume ≤ _
  let left' := hleftLp.aestronglyMeasurable.mk left
  let right' := hrightLp.aestronglyMeasurable.mk right
  have hl : left =ᵐ[volume] left' := hleftLp.aestronglyMeasurable.ae_eq_mk
  have hr : right =ᵐ[volume] right' := hrightLp.aestronglyMeasurable.ae_eq_mk
  rw [phasedShearConvolution_congr hl hr, eLpNorm_congr_ae hl, eLpNorm_congr_ae hr]
  have hleft := hleftLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hright := hrightLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hleftLp' := (memLp_congr_ae hl).mp hleftLp
  have hrightLp' := (memLp_congr_ae hr).mp hrightLp
  have hlowPos : 0 < low := zero_lt_one.trans_le hlow
  have hhighPos : 0 < high := hlowPos.trans_le horder
  let output := phasedShearConvolution phase (shearCutoff leftAngular vertical high)
    (shearCutoff rightAngular vertical low) left' right'
  have hslice (scale : ℝ) : Measurable
      (shearSection phase leftAngular rightAngular vertical high low scale left' right') :=
    measurable_shearSection phase leftSmooth.continuous.measurable rightSmooth.continuous.measurable
      verticalSmooth.continuous.measurable hleft hright
  have houtput (scale : ℝ) (hs : 0 < scale) (horiz vert : ℝ) :
      output (scale * horiz, vert) = (low : ℂ) * ∫ coord in Icc (-4 * low) (4 * low),
        shearSection phase leftAngular rightAngular vertical high low scale left' right'
          ((horiz, vert), coord) := by
    unfold output
    rw [phasedShearConvolution_horizontal_sections phase hs hlowPos
      leftSmooth.continuous.measurable rightSmooth.continuous.measurable
      verticalSmooth.continuous.measurable henvelope hleftLp' hrightLp' horiz vert]
    congr 1
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero (fun coord hcoord ↦ ?_)).symm
    apply shearSection_eq_zero (point := ((horiz, vert), coord))
    right
    by_contra hnonzero
    have hb : |coord / low| ≤ 4 := (verticalSupport hnonzero).2
    rw [abs_div, abs_of_pos hlowPos] at hb
    apply hcoord ∘ mem_Icc.mpr
    simpa only [neg_mul] using abs_le.mp ((div_le_iff₀ hlowPos).mp hb)
  have houtputMeas : Measurable output := by
    have hnormalized : StronglyMeasurable (fun point : ℝ × ℝ ↦
        ∫ coord in Icc (-4 * low) (4 * low),
          shearSection phase leftAngular rightAngular vertical high low 1 left' right'
            (point, coord)) := (hslice 1).stronglyMeasurable.integral_prod_right'
    have hm : Measurable (fun point : ℝ × ℝ ↦ (low : ℂ) * ∫ coord in Icc (-4 * low) (4 * low),
        shearSection phase leftAngular rightAngular vertical high low 1 left' right'
          (point, coord)) := measurable_const.mul hnormalized.measurable
    convert hm using 1
    ext point
    simpa only [one_mul] using houtput 1 one_pos point.1 point.2
  have hsection (scale : ℝ) (hscale : low ≤ scale) (hscaleHigh : scale ≤ high)
      (hcompar : high / scale ≤ 64) (outVert vert gain : ℝ)
      (hdec : let first := (outVert - vert) / scale
        let second := vert / low
        let ratio := low / scale
        let intensity := low * |phaseNumerator phase first (ratio * second) *
          (second⁻¹ + ratio * first⁻¹)|
        |(outVert - vert) / high| ∈ Icc (1 / 4) 4 → |second| ∈ Icc (1 / 4) 4 →
        (if intensity = 0 then 1 else min 1 (intensity ^ (-1 / 6 : ℝ))) ≤ gain)
      (hlp : MemLp (fun horiz : ℝ ↦ left' (scale * horiz, outVert - vert)) 2 volume)
      (hrp : MemLp (fun horiz : ℝ ↦ right' (low * horiz, vert)) 2 volume) :
      eLpNorm (fun horiz ↦ shearSection phase leftAngular rightAngular vertical high low scale
        left' right' ((horiz, outVert), vert)) 2 volume ≤ osc * ENNReal.ofReal gain *
        eLpNorm (fun horiz : ℝ ↦ left' (scale * horiz, outVert - vert)) 2 volume *
        eLpNorm (fun horiz : ℝ ↦ right' (low * horiz, vert)) 2 volume := by
    let first := (outVert - vert) / scale
    let second := vert / low
    let ratio := low / scale
    have hs := hlowPos.trans_le hscale
    have hv : scale / high * first = (outVert - vert) / high := by
      dsimp [first]
      field_simp
    by_cases hz : vertical (scale / high * first) = 0 ∨ vertical second = 0
    · have heq : (fun horiz ↦ shearSection phase leftAngular rightAngular vertical high low scale
          left' right' ((horiz, outVert), vert)) = (0 : ℝ → ℂ) := by
        funext horiz
        exact shearSection_eq_zero (point := ((horiz, outVert), vert)) hz
      rw [heq, eLpNorm_zero]
      exact zero_le
    · push Not at hz
      have hfirst := verticalSupport hz.1
      rw [hv] at hfirst
      have hsecond := verticalSupport hz.2
      change |(outVert - vert) / high| ∈ Icc (1 / 4) 4 at hfirst
      change |second| ∈ Icc (1 / 4) 4 at hsecond
      have hfirstBand : |first| ∈ Icc (1 / 4) 256 := by
        have heq : |first| = high / scale * |(outVert - vert) / high| := by
          rw [← abs_of_pos (div_pos hhighPos hs), ← abs_mul]
          congr 1
          dsimp [first]
          field_simp
        rw [heq]
        exact ⟨hfirst.1.trans (le_mul_of_one_le_left (abs_nonneg _)
          ((one_le_div hs).mpr hscaleHigh)),
          (mul_le_mul hcompar hfirst.2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)⟩
      have hsecondBand : |second| ∈ Icc (1 / 4) 256 :=
        ⟨hsecond.1, hsecond.2.trans (by norm_num)⟩
      have hquarter : (0 : ℝ) < 1 / 4 := by norm_num
      have hfirstNe : first ≠ 0 := abs_pos.mp (hquarter.trans_le hfirstBand.1)
      have hsecondNe : second ≠ 0 := abs_pos.mp (hquarter.trans_le hsecondBand.1)
      obtain ⟨hdiff, hd⟩ := hderiv (scale / high) first second hfirstBand.1 hsecondBand.1
      have ho := hoscBound _ scale ratio (-phaseNumerator phase first (ratio * second))
        first⁻¹ second⁻¹ hs (div_pos hlowPos hs) ((div_le_one hs).mpr hscale)
        (inverse_mem_slopeBand hfirstBand) (inverse_mem_slopeBand hsecondBand)
        (sectionAmplitude_support leftSupport rightSupport hsep hfirstBand.2 hsecondBand.2
          hfirstNe hsecondNe) hdiff hd _ _ hlp hrp
      have heq : scale * ratio = low := mul_div_cancel₀ _ hs.ne'
      dsimp only at ho
      rw [heq, neg_mul, abs_neg] at ho
      apply ho.trans
      exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_right
        (ENNReal.ofReal_le_ofReal (hdec hfirst hsecond)) osc) _) _
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2 : ℕ) ≠ 0)).mp
  rw [← lintegral_sq_enorm_eq_eLpNorm_sq houtputMeas.aestronglyMeasurable]
  change (∫⁻ point, ‖output point‖ₑ ^ (2 : ℕ) ∂(volume.prod volume)) ≤ _
  rw [lintegral_prod_symm _ (houtputMeas.enorm.pow_const (2 : ℕ)).aemeasurable]
  have hregime (scale : ℝ) (hscale : low ≤ scale) (hscaleHigh : scale ≤ high)
      (hcompar : high / scale ≤ 64) (band : Set ℝ) (hband : MeasurableSet band)
      (gain : ℝ)
      (hdec : ∀ outVert ∈ band, ∀ vert : ℝ,
        let first := (outVert - vert) / scale
        let second := vert / low
        let ratio := low / scale
        let intensity := low * |phaseNumerator phase first (ratio * second) *
          (second⁻¹ + ratio * first⁻¹)|
        |(outVert - vert) / high| ∈ Icc (1 / 4) 4 → |second| ∈ Icc (1 / 4) 4 →
        (if intensity = 0 then 1 else min 1 (intensity ^ (-1 / 6 : ℝ))) ≤ factor * gain) :
      (∫⁻ vert in band, ∫⁻ horiz, ‖output (horiz, vert)‖ₑ ^ (2 : ℕ)) ≤
        decaySq * (ENNReal.ofReal (low * gain) * eLpNorm left' 2 volume *
          eLpNorm right' 2 volume) ^ (2 : ℕ) := by
    have hs := hlowPos.trans_le hscale
    refine (lintegral_shearOutput_sq_le hs hlowPos hleft hright
      hleftLp' hrightLp' hband (hslice scale) (houtput scale hs)
      (fun outVert hout vert ↦ hsection scale hscale hscaleHigh hcompar outVert vert
        (factor * gain) (hdec outVert hout vert))).trans_eq ?_
    rw [mul_left_comm low, ENNReal.ofReal_mul hfactor]
    simp only [decaySq, mul_pow]
    ac_rfl
  by_cases hcompar : high / low ≤ 64
  · rw [ite_eq_left hcompar]
    let strip := Icc (-(low ^ (4 / 5 : ℝ))) (low ^ (4 / 5 : ℝ))
    have hstrip : MeasurableSet strip := measurableSet_Icc
    have hnear := lintegral_shearStrip_sq_le (phase := phase) hlowPos horder
      ((div_le_iff₀ hlowPos).mp hcompar) leftSupport rightSupport verticalSupport
      henvelope hleftLp' hrightLp'
    have hfar := hregime low le_rfl horder hcompar stripᶜ hstrip.compl
      ((low ^ (3 / 5 : ℝ)) ^ (-1 / 6 : ℝ)) (by
      intro outVert hout vert
      dsimp only
      intro hfirst hsecond
      rw [div_self hlowPos.ne', one_mul, one_mul]
      have hfirst' : |(outVert - vert) / low| ∈ Icc (1 / 4) 256 := by
        have heq : |(outVert - vert) / low| = high / low * |(outVert - vert) / high| := by
          rw [← abs_of_pos (div_pos hhighPos hlowPos), ← abs_mul]
          congr 1
          field_simp
        rw [heq]
        exact ⟨hfirst.1.trans (le_mul_of_one_le_left (abs_nonneg _)
          ((one_le_div hlowPos).mpr horder)),
          (mul_le_mul hcompar hfirst.2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)⟩
      have hscalar := comparable_phaseIntensity_le phase hfirst' hsecond
      have hradius : low ^ (4 / 5 : ℝ) < |outVert| :=
        lt_of_not_ge (fun h ↦ hout (abs_le.mp h))
      have hsum : (outVert - vert) / low + vert / low = outVert / low := by ring
      have hnormalized : low ^ (-1 / 5 : ℝ) ≤ |outVert / low| := by
        rw [abs_div, abs_of_pos hlowPos, le_div_iff₀ hlowPos]
        calc
          _ = low ^ (-1 / 5 : ℝ) * low ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = low ^ (4 / 5 : ℝ) := by rw [← Real.rpow_add hlowPos]; congr 1; norm_num
          _ ≤ _ := hradius.le
      have href : low ^ (3 / 5 : ℝ) / divisor ≤ low *
          |phaseNumerator phase ((outVert - vert) / low) (vert / low) *
            ((vert / low)⁻¹ + ((outVert - vert) / low)⁻¹)| := by
        rw [hsum] at hscalar
        have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hlowPos.le _) hnormalized 2
        have heq : low * (low ^ (-1 / 5 : ℝ)) ^ (2 : ℕ) = low ^ (3 / 5 : ℝ) := by
          calc
            _ = low ^ (1 : ℝ) * low ^ ((-1 / 5 : ℝ) * (2 : ℕ)) := by
              rw [Real.rpow_one, Real.rpow_mul_natCast hlowPos.le]
            _ = _ := by rw [← Real.rpow_add hlowPos]; congr 1; norm_num
        rw [← heq, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hpow
          (by norm_num [divisor])).trans hscalar) hlowPos.le
      exact (phase_decay_le (by positivity) (by norm_num [divisor]) href).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hfactor))
    rw [mul_rpow_neg_sixth hlowPos] at hfar
    norm_num at hfar
    rw [← lintegral_add_compl _ hstrip]
    refine (add_le_add hnear hfar).trans_eq ?_
    simp only [mul_pow]
    rw [hconstantSq, add_mul]
    dsimp only [stripSq]
    ring
  · rw [ite_eq_right hcompar]
    let reference := if phase = 2 then low / (high / low) else low
    have hrefPos : 0 < reference := by dsimp [reference]; split <;> positivity
    have hout := hregime high horder le_rfl (by rw [div_self hhighPos.ne']; norm_num)
      Set.univ MeasurableSet.univ (min 1 (reference ^ (-1 / 6 : ℝ))) (by
        intro outVert _ vert
        dsimp only
        intro hfirst hsecond
        have hratio : low / high ≤ 1 / 64 := by
          have ht := (lt_div_iff₀ hlowPos).mp (lt_of_not_ge hcompar)
          exact (div_le_iff₀ hhighPos).mpr (by linarith)
        have hscalar := disparate_phaseIntensity_le phase (div_pos hlowPos hhighPos)
          hratio hfirst hsecond
        apply phase_decay_le hrefPos (by norm_num [divisor])
        have heq : reference = low * (if phase = 2 then low / high else 1) := by
          dsimp [reference]
          split <;> simp only [div_div_eq_mul_div, mul_div_assoc, mul_one]
        rw [heq, mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ hlowPos.le
        refine (div_le_div_of_nonneg_left ?_ (by norm_num : (0 : ℝ) < 32)
          (by norm_num [divisor])).trans hscalar
        split <;> positivity)
    rw [Measure.restrict_univ] at hout
    have heq : low * min 1 (reference ^ (-1 / 6 : ℝ)) =
        if phase = 2 then low * min 1 ((low / (high / low)) ^ (-1 / 6 : ℝ)) else
          low ^ (5 / 6 : ℝ) := by
      by_cases hp : phase = 2
      · simp [reference, hp]
      · simp only [reference, hp, ite_false]
        rw [min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos hlow (by norm_num))]
        simpa only [Real.rpow_one, show (1 - 1 / 6 : ℝ) = 5 / 6 by norm_num] using
          mul_rpow_neg_sixth hlowPos 1
    rw [heq] at hout
    refine hout.trans ?_
    simp only [mul_pow]
    rw [hconstantSq]
    have hle : decaySq ≤ decaySq + stripSq := le_self_add
    simpa only [mul_assoc] using mul_le_mul_left hle
      (ENNReal.ofReal (if phase = 2 then low * min 1 ((low / (high / low)) ^ (-1 / 6 : ℝ)) else
        low ^ (5 / 6 : ℝ)) ^ (2 : ℕ) * eLpNorm left' 2 volume ^ (2 : ℕ) *
          eLpNorm right' 2 volume ^ (2 : ℕ))

end Erdos352
