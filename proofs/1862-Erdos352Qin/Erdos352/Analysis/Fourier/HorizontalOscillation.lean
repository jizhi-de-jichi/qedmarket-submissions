/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Erdos352.Analysis.Fourier.NonstationaryPhase
import Erdos352.Analysis.Fourier.ShearProjection.ReciprocalPhase
import Erdos352.Analysis.Integration.AffineChangeOfVariables
import Erdos352.Analysis.Integration.FiberScaling
import Erdos352.Analysis.Integration.LpNorm
import Erdos352.Analysis.Integration.Schur
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open scoped ENNReal Topology
open MeasureTheory Set

namespace Erdos352

@[expose] noncomputable def horizontalOscillation (scale ratio numerator leftSlope rightSlope : ℝ)
    (amplitude : ℝ × ℝ → ℂ) (left right : ℝ → ℂ) (output : ℝ) : ℂ :=
  ∫ coord : ℝ,
    let first := output - ratio * coord
    let gap := rightSlope * coord - leftSlope * first
    Complex.exp (2 * Real.pi * Complex.I * scale * numerator / gap) *
      amplitude (first, coord) * left first * right coord

private theorem horizontalPhase_eq (scale numerator gap : ℝ) :
    2 * (Real.pi : ℂ) * Complex.I * scale * numerator / gap =
      ((2 * Real.pi * scale * numerator / gap : ℝ) : ℂ) * Complex.I := by
  push_cast
  simp only [div_eq_mul_inv]
  ring

private theorem enorm_horizontalPhase (scale numerator gap : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * scale * numerator / gap)‖ₑ = 1 := by
  rw [horizontalPhase_eq, Complex.enorm_exp_ofReal_mul_I]

private theorem eLpNorm_two_eq_lintegral_rpow {input : ℝ → ℂ}
    (hinput : AEStronglyMeasurable input volume) :
    eLpNorm input 2 volume = (∫⁻ coord, ‖input coord‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  simp_rw [ENNReal.rpow_two]
  rw [lintegral_sq_enorm_eq_eLpNorm_sq hinput, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

theorem eLpNorm_horizontalOscillation_le_of_support
    (scale ratio numerator leftSlope rightSlope lower upper : ℝ)
    {amplitude : ℝ × ℝ → ℂ} (hamplitude : Measurable amplitude)
    (hsupport : Function.support amplitude ⊆ Prod.snd ⁻¹' Icc lower upper)
    {bound : ℝ≥0∞} (hbound : ∀ point, ‖amplitude point‖ₑ ≤ bound)
    {left right : ℝ → ℂ} (hleft : AEStronglyMeasurable left volume)
    (hright : AEStronglyMeasurable right volume) :
    eLpNorm (horizontalOscillation scale ratio numerator leftSlope rightSlope amplitude left right)
        2 volume ≤
      bound * ENNReal.ofReal (upper - lower) ^ (1 / 2 : ℝ) *
        eLpNorm left 2 volume * eLpNorm right 2 volume := by
  let window := (volume : Measure ℝ).restrict (Icc lower upper)
  let shifted (point : ℝ × ℝ) := point.1 - ratio * point.2
  let paired (point : ℝ × ℝ) := (shifted point, point.2)
  have hs : Measurable shifted := measurable_fst.sub (measurable_const.mul measurable_snd)
  have hp : Measurable paired := hs.prodMk measurable_snd
  have hshear : MeasurePreserving paired (volume.prod window) (volume.prod window) :=
    measurePreserving_prod_sub_map (ratio * ·) (measurable_const.mul measurable_id) window
  have hleftShift : AEStronglyMeasurable (fun point ↦ left (shifted point)) (volume.prod window) :=
    hleft.comp_fst.comp_quasiMeasurePreserving hshear.quasiMeasurePreserving
  have hrightShift :
      AEStronglyMeasurable (fun point : ℝ × ℝ ↦ right point.2) (volume.prod window) :=
    hright.restrict.comp_snd
  let integrand (point : ℝ × ℝ) :=
    Complex.exp (2 * Real.pi * Complex.I * scale * numerator /
      ((rightSlope * point.2 - leftSlope * shifted point : ℝ) : ℂ)) *
      amplitude (paired point) * left (shifted point) * right point.2
  have hphase : Measurable (fun point : ℝ × ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * scale * numerator /
        ((rightSlope * point.2 - leftSlope * shifted point : ℝ) : ℂ))) := by fun_prop
  have hintegrand : AEStronglyMeasurable integrand (volume.prod window) :=
    (((hphase.mul (hamplitude.comp hp)).aestronglyMeasurable.mul hleftShift).mul hrightShift)
  have hrestrict (output : ℝ) :
      horizontalOscillation scale ratio numerator leftSlope rightSlope amplitude left right output =
      ∫ coord, integrand (output, coord) ∂window := by
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun coord hcoord ↦ by
      change integrand (output, coord) = 0
      have hzero : amplitude (paired (output, coord)) = 0 := by
        by_contra hnonzero
        exact hcoord (hsupport hnonzero)
      unfold integrand
      rw [hzero, mul_zero, zero_mul, zero_mul])).symm
  rw [eLpNorm_two_eq_lintegral_rpow (hintegrand.integral_prod_right'.congr
    (Filter.Eventually.of_forall fun output ↦ (hrestrict output).symm))]
  rw [eLpNorm_two_eq_lintegral_rpow hleft, eLpNorm_two_eq_lintegral_rpow hright]
  let row (output : ℝ) := ∫⁻ coord, ‖left (shifted (output, coord))‖ₑ ^ (2 : ℝ) ∂window
  let rightSquare := ∫⁻ coord, ‖right coord‖ₑ ^ (2 : ℝ)
  have hpoint : ∀ᵐ output ∂(volume : Measure ℝ),
      ‖horizontalOscillation scale ratio numerator leftSlope rightSlope
        amplitude left right output‖ₑ ≤
        bound * row output ^ (1 / 2 : ℝ) * rightSquare ^ (1 / 2 : ℝ) := by
    filter_upwards [hleftShift.prodMk_left] with output hmeas
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq window Real.HolderConjugate.two_two
      hmeas.enorm hright.restrict.enorm
    rw [hrestrict output]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc
      _ ≤ ∫⁻ coord, bound * (‖left (shifted (output, coord))‖ₑ * ‖right coord‖ₑ) ∂window := by
        apply lintegral_mono
        intro coord
        change ‖integrand (output, coord)‖ₑ ≤ _
        dsimp only [integrand]
        rw [enorm_mul, enorm_mul, enorm_mul, enorm_horizontalPhase, one_mul, mul_assoc]
        gcongr
        exact hbound _
      _ = bound * ∫⁻ coord, ‖left (shifted (output, coord))‖ₑ * ‖right coord‖ₑ ∂window :=
        lintegral_const_mul'' _ (hmeas.enorm.mul hright.restrict.enorm)
      _ ≤ _ := by
        rw [mul_assoc]
        gcongr bound * ?_
        refine hholder.trans ?_
        change row output ^ (1 / 2 : ℝ) *
          (∫⁻ coord, ‖right coord‖ₑ ^ (2 : ℝ) ∂window) ^ (1 / 2 : ℝ) ≤ _
        gcongr row output ^ (1 / 2 : ℝ) * ?_ ^ (1 / 2 : ℝ)
        exact setLIntegral_le_lintegral _ _
  have hrowMeas : AEMeasurable row volume :=
    (hleftShift.enorm.pow_const (2 : ℝ)).lintegral_prod_right'
  have hrowIntegral : (∫⁻ output, row output) =
      ENNReal.ofReal (upper - lower) * (∫⁻ coord, ‖left coord‖ₑ ^ (2 : ℝ)) := by
    change (∫⁻ output, ∫⁻ coord, ‖left (shifted (output, coord))‖ₑ ^ (2 : ℝ) ∂window) = _
    rw [lintegral_lintegral_swap (hleftShift.enorm.pow_const (2 : ℝ))]
    have htranslate (coord : ℝ) :
        (∫⁻ output, ‖left (shifted (output, coord))‖ₑ ^ (2 : ℝ)) =
          ∫⁻ output, ‖left output‖ₑ ^ (2 : ℝ) := by
      change (∫⁻ output, ‖left (output - ratio * coord)‖ₑ ^ (2 : ℝ)) = _
      simp_rw [sub_eq_add_neg]
      exact lintegral_add_right_eq_self (fun output ↦ ‖left output‖ₑ ^ (2 : ℝ)) _
    simp_rw [htranslate, lintegral_const, window, Measure.restrict_apply_univ, Real.volume_Icc,
      mul_comm]
  have hhalf (value : ℝ≥0∞) : (value ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = value := by
    rw [← ENNReal.rpow_mul]
    norm_num
  calc
    _ ≤ (∫⁻ output, (bound * row output ^ (1 / 2 : ℝ) *
        rightSquare ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (lintegral_mono_ae (hpoint.mono fun _ hle ↦
        ENNReal.rpow_le_rpow hle (by norm_num))) (by norm_num)
    _ = _ := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (2 : ℝ)), hhalf, mul_assoc,
        lintegral_const_mul'' _ (hrowMeas.mul_const _), lintegral_mul_const'' _ hrowMeas,
        hrowIntegral,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      rw [← ENNReal.rpow_mul]
      norm_num [mul_assoc, rightSquare]

theorem eLpNorm_horizontalOscillation_le_of_intensity_le_one
    (extent : ℝ) {derivativeBound : ℝ} :
    ∃ constant : ℝ≥0∞, constant < ∞ ∧
      ∀ (amplitude : ℝ × ℝ → ℂ) (scale ratio numerator leftSlope rightSlope : ℝ),
        0 ≤ scale → 0 ≤ ratio →
        (Function.support amplitude ⊆ {point | |point.2| ≤ extent}) →
        Measurable amplitude → (∀ point, ‖amplitude point‖ ≤ derivativeBound) →
        ∀ (left right : ℝ → ℂ), MemLp left 2 volume → MemLp right 2 volume →
          let intensity := scale * ratio * |numerator * (rightSlope + ratio * leftSlope)|
          intensity ≤ 1 →
          eLpNorm (horizontalOscillation scale ratio numerator leftSlope rightSlope
            amplitude left right) 2 volume ≤
            constant * ENNReal.ofReal (if intensity = 0 then 1 else
              min 1 (intensity ^ (-1 / 6 : ℝ))) *
                eLpNorm left 2 volume * eLpNorm right 2 volume := by
  refine ⟨ENNReal.ofReal derivativeBound * ENNReal.ofReal (extent - -extent) ^ (1 / 2 : ℝ),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by finiteness), ?_⟩
  intro amplitude scale ratio numerator leftSlope rightSlope hscale hratio hsupport hamplitude
    hderivativeBound left right hleft hright intensity hI
  have hI₀ : 0 ≤ intensity :=
    mul_nonneg (mul_nonneg hscale hratio) (abs_nonneg _)
  have hgain : (if intensity = 0 then 1 else min 1 (intensity ^ (-1 / 6 : ℝ))) = 1 := by
    split_ifs with hzero
    · rfl
    · exact min_eq_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        (lt_of_le_of_ne hI₀ fun heq ↦ hzero heq.symm) hI (by norm_num))
  rw [hgain, ENNReal.ofReal_one, mul_one]
  apply eLpNorm_horizontalOscillation_le_of_support scale ratio numerator leftSlope rightSlope
    (-extent) extent hamplitude _ _ hleft.aestronglyMeasurable hright.aestronglyMeasurable
  · intro point hpoint
    exact abs_le.mp (hsupport hpoint)
  · intro point
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hderivativeBound point)

private noncomputable def reciprocalDifference (order : ℕ)
    (slope firstOffset secondOffset shift coord : ℝ) : ℝ :=
  (slope * coord + secondOffset + shift) ^ (-(order : ℤ)) -
    (slope * coord + secondOffset) ^ (-(order : ℤ)) -
    ((slope * coord + firstOffset + shift) ^ (-(order : ℤ)) -
      (slope * coord + firstOffset) ^ (-(order : ℤ)))

private theorem hasDerivAt_reciprocalDifference (order : ℕ)
    {slope firstOffset secondOffset shift coord : ℝ}
    (hfirst : slope * coord + firstOffset ≠ 0) (hsecond : slope * coord + secondOffset ≠ 0)
    (hfirstShift : slope * coord + firstOffset + shift ≠ 0)
    (hsecondShift : slope * coord + secondOffset + shift ≠ 0) :
    HasDerivAt (reciprocalDifference order slope firstOffset secondOffset shift)
      (-(order : ℝ) * slope *
        reciprocalDifference (order + 1) slope firstOffset secondOffset shift coord) coord := by
  have hpow (offset : ℝ) (hoffset : slope * coord + offset ≠ 0) :=
    (hasDerivAt_zpow (-(order : ℤ)) (slope * coord + offset) (Or.inl hoffset)).comp coord
      (((hasDerivAt_id coord).const_mul slope).add_const offset)
  have hpowShift (offset : ℝ) (hoffset : slope * coord + offset + shift ≠ 0) :=
    (hasDerivAt_zpow (-(order : ℤ)) (slope * coord + offset + shift) (Or.inl hoffset)).comp coord
      ((((hasDerivAt_id coord).const_mul slope).add_const offset).add_const shift)
  have hexponent : -(order : ℤ) - 1 = -((order + 1 : ℕ) : ℤ) := by push_cast; ring
  refine (((hpowShift secondOffset hsecondShift).sub (hpow secondOffset hsecond)).sub
    ((hpowShift firstOffset hfirstShift).sub (hpow firstOffset hfirst))).congr_deriv ?_
  simp only [reciprocalDifference, mul_one, Int.cast_neg, Int.cast_natCast, hexponent]
  ring

private theorem norm_intervalIntegral_reciprocalDifference_le
    {lower upper lowerGap upperGap lowerSlope upperSlope slope : ℝ}
    (hinterval : lower ≤ upper) (hgap : 0 < lowerGap) (hslope : 0 < lowerSlope)
    (hslopeBand : |slope| ∈ Icc lowerSlope upperSlope)
    {firstOffset secondOffset shift parameter : ℝ}
    (hdenom : ∀ coord ∈ Icc lower upper, ∀ offset ∈ ({firstOffset, secondOffset} : Set ℝ),
      slope * coord + offset ∈ Icc lowerGap upperGap ∧
        slope * coord + offset + shift ∈ Icc lowerGap upperGap)
    {amplitude amplitudeDeriv amplitudeSecondDeriv : ℝ → ℂ}
    (hamplitude : ∀ coord ∈ Icc lower upper, HasDerivAt amplitude (amplitudeDeriv coord) coord)
    (hamplitudeDeriv : ∀ coord ∈ Icc lower upper,
      HasDerivAt amplitudeDeriv (amplitudeSecondDeriv coord) coord)
    (hcont : ContinuousOn amplitudeSecondDeriv (Icc lower upper))
    (hlower : amplitude lower = 0) (hupper : amplitude upper = 0)
    (hlowerDeriv : amplitudeDeriv lower = 0) (hupperDeriv : amplitudeDeriv upper = 0)
    {bound : ℝ}
    (hAmp : ∀ coord ∈ Icc lower upper, ‖amplitude coord‖ ≤ bound)
    (hAmpDeriv : ∀ coord ∈ Icc lower upper, ‖amplitudeDeriv coord‖ ≤ bound)
    (hAmpSecond : ∀ coord ∈ Icc lower upper, ‖amplitudeSecondDeriv coord‖ ≤ bound)
    (hIntensity : 0 < |parameter| * |(secondOffset - firstOffset) * shift|) :
    let intensity := |parameter| * |(secondOffset - firstOffset) * shift|
    let speedLower := 6 * lowerSlope / upperGap ^ 4
    let speedDerivBound := 24 * upperSlope ^ 2 / lowerGap ^ 5
    let speedSecondDerivBound := 120 * upperSlope ^ 3 / lowerGap ^ 6
    ‖∫ coord in lower..upper,
        Complex.exp (((parameter *
          reciprocalDifference 1 slope firstOffset secondOffset shift coord : ℝ) : ℂ) *
          Complex.I) * amplitude coord‖ ≤
      bound * (speedLower⁻¹ ^ 2 + 3 * speedDerivBound * speedLower⁻¹ ^ 3 +
        (speedSecondDerivBound * speedLower⁻¹ ^ 3 +
          3 * speedDerivBound ^ 2 * speedLower⁻¹ ^ 4)) * (upper - lower) * intensity⁻¹ ^ 2 := by
  dsimp only
  let intensity := |parameter| * |(secondOffset - firstOffset) * shift|
  let speedLower := 6 * lowerSlope / upperGap ^ 4
  let speedDerivBound := 24 * upperSlope ^ 2 / lowerGap ^ 5
  let speedSecondDerivBound := 120 * upperSlope ^ 3 / lowerGap ^ 6
  let diff (order : ℕ) := reciprocalDifference order slope firstOffset secondOffset shift
  let phase (coord : ℝ) := (((parameter * diff 1 coord : ℝ) : ℂ) * Complex.I)
  let speed (coord : ℝ) := (((-parameter * slope * diff 2 coord : ℝ) : ℂ) * Complex.I)
  let speedDeriv (coord : ℝ) := (((2 * parameter * slope ^ 2 * diff 3 coord : ℝ) : ℂ) * Complex.I)
  let speedSecondDeriv (coord : ℝ) :=
    (((-6 * parameter * slope ^ 3 * diff 4 coord : ℝ) : ℂ) * Complex.I)
  have hfirst coord hcoord := hdenom coord hcoord firstOffset (by simp)
  have hsecond coord hcoord := hdenom coord hcoord secondOffset (by simp)
  have hupperGap : 0 < upperGap :=
    hgap.trans_le ((hfirst lower ⟨le_rfl, hinterval⟩).1.1.trans
      (hfirst lower ⟨le_rfl, hinterval⟩).1.2)
  have hupperSlope : 0 ≤ upperSlope := (abs_nonneg slope).trans hslopeBand.2
  have hdiff (order : ℕ) (coord : ℝ) (hcoord : coord ∈ Icc lower upper) :
      HasDerivAt (diff order) (-(order : ℝ) * slope * diff (order + 1) coord) coord :=
    hasDerivAt_reciprocalDifference order
      (hgap.trans_le (hfirst coord hcoord).1.1).ne'
      (hgap.trans_le (hsecond coord hcoord).1.1).ne'
      (hgap.trans_le (hfirst coord hcoord).2.1).ne'
      (hgap.trans_le (hsecond coord hcoord).2.1).ne'
  have hphase coord (hcoord : coord ∈ Icc lower upper) : HasDerivAt phase (speed coord) coord := by
    refine ((((hdiff 1 coord hcoord).const_mul parameter).ofReal_comp).mul_const
      Complex.I).congr_deriv ?_
    simp only [speed, Nat.cast_one, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  have hspeed coord (hcoord : coord ∈ Icc lower upper) :
      HasDerivAt speed (speedDeriv coord) coord := by
    refine ((((hdiff 2 coord hcoord).const_mul (-parameter * slope)).ofReal_comp).mul_const
      Complex.I).congr_deriv ?_
    simp only [speedDeriv, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  have hspeedDeriv coord (hcoord : coord ∈ Icc lower upper) :
      HasDerivAt speedDeriv (speedSecondDeriv coord) coord := by
    refine ((((hdiff 3 coord hcoord).const_mul (2 * parameter * slope ^ 2)).ofReal_comp).mul_const
      Complex.I).congr_deriv ?_
    simp only [speedSecondDeriv, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  have hspeedCont : ContinuousOn speedSecondDeriv (Icc lower upper) := by
    intro coord hcoord
    exact ((((hdiff 4 coord hcoord).const_mul (-6 * parameter * slope ^ 3)).ofReal_comp).mul_const
      Complex.I).continuousAt.continuousWithinAt
  have hbounds (order : ℕ) (coord : ℝ) (hcoord : coord ∈ Icc lower upper) :
      (order : ℝ) * (order + 1) / upperGap ^ (order + 2) * |(secondOffset - firstOffset) * shift| ≤
        |diff order coord| ∧
      |diff order coord| ≤
        (order : ℝ) * (order + 1) / lowerGap ^ (order + 2) *
          |(secondOffset - firstOffset) * shift| := by
    have heq : slope * coord + secondOffset - (slope * coord + firstOffset) =
        secondOffset - firstOffset := by ring
    simpa only [diff, reciprocalDifference, heq] using
      abs_zpow_sub_zpow_sub_bounds hgap (hfirst coord hcoord).1 (hsecond coord hcoord).1
        (hfirst coord hcoord).2 (hsecond coord hcoord).2 order
  have hlowPos : 0 < speedLower := by dsimp [speedLower]; positivity
  have hlow coord (hcoord : coord ∈ Icc lower upper) : speedLower * intensity ≤ ‖speed coord‖ := by
    dsimp only [speed]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_neg]
    calc
      _ = |parameter| * (lowerSlope * (6 / upperGap ^ 4 *
          |(secondOffset - firstOffset) * shift|)) := by dsimp [speedLower, intensity]; ring
      _ ≤ |parameter| * (|slope| * |diff 2 coord|) := by
        have hdiffBound := (hbounds 2 coord hcoord).1
        norm_num at hdiffBound
        gcongr
        · exact hslopeBand.1
        · simpa only [abs_mul] using hdiffBound
      _ = _ := by ring
  have hspeedDerivBound coord (hcoord : coord ∈ Icc lower upper) :
      ‖speedDeriv coord‖ ≤ speedDerivBound * intensity := by
    dsimp only [speedDeriv]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
    calc
      _ ≤ 2 * |parameter| * upperSlope ^ 2 * (12 / lowerGap ^ 5 *
          |(secondOffset - firstOffset) * shift|) := by
        have hdiffBound := (hbounds 3 coord hcoord).2
        norm_num at hdiffBound
        gcongr
        · exact hslopeBand.2
        · simpa only [abs_mul] using hdiffBound
      _ = _ := by dsimp [speedDerivBound, intensity]; ring
  have hupperSecond coord (hcoord : coord ∈ Icc lower upper) :
      ‖speedSecondDeriv coord‖ ≤ speedSecondDerivBound * intensity := by
    dsimp only [speedSecondDeriv]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_pow]
    calc
      _ ≤ 6 * |parameter| * upperSlope ^ 3 * (20 / lowerGap ^ 6 *
          |(secondOffset - firstOffset) * shift|) := by
        have hdiffBound := (hbounds 4 coord hcoord).2
        norm_num at hdiffBound
        gcongr
        · exact hslopeBand.2
        · simpa only [abs_mul] using hdiffBound
      _ = _ := by dsimp [speedSecondDerivBound, intensity]; ring
  have hestimate := norm_intervalIntegral_cexp_mul_le_of_speed_lower_bound hinterval hphase
    hspeed hspeedDeriv hamplitude hamplitudeDeriv hspeedCont hcont
    (fun coord _ ↦ (Complex.norm_exp_ofReal_mul_I (parameter * diff 1 coord)).le)
    hlower hupper hlowerDeriv hupperDeriv (mul_pos hlowPos hIntensity) hlow hspeedDerivBound
    hupperSecond hAmp hAmpDeriv hAmpSecond
  refine hestimate.trans_eq ?_
  change (bound * (speedLower * intensity)⁻¹ ^ 2 +
    3 * bound * (speedDerivBound * intensity) * (speedLower * intensity)⁻¹ ^ 3 +
    bound * (speedSecondDerivBound * intensity * (speedLower * intensity)⁻¹ ^ 3 +
      3 * (speedDerivBound * intensity) ^ 2 * (speedLower * intensity)⁻¹ ^ 4)) * (upper - lower) =
    bound * (speedLower⁻¹ ^ 2 + 3 * speedDerivBound * speedLower⁻¹ ^ 3 +
    (speedSecondDerivBound * speedLower⁻¹ ^ 3 + 3 * speedDerivBound ^ 2 * speedLower⁻¹ ^ 4)) *
      (upper - lower) * intensity⁻¹ ^ 2
  change 0 < intensity at hIntensity
  generalize intensity = value at hIntensity ⊢
  rw [mul_inv]
  field_simp [hIntensity.ne']

private def affineGapBand (radius lower upper slope : ℝ) (offsets : Set ℝ) : Set ℝ :=
  Icc (-radius) radius ∩
    ⋂ offset ∈ offsets, (fun coord ↦ slope * coord + offset) ⁻¹' Icc lower upper

private theorem isClosed_affineGapBand (radius lower upper slope : ℝ) (offsets : Set ℝ) :
    IsClosed (affineGapBand radius lower upper slope offsets) :=
  isClosed_Icc.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_Icc.preimage ((continuous_const.mul continuous_id).add continuous_const))

private theorem convex_affineGapBand (radius lower upper slope : ℝ) (offsets : Set ℝ) :
    Convex ℝ (affineGapBand radius lower upper slope offsets) := by
  refine (convex_Icc _ _).inter (convex_iInter fun offset ↦ convex_iInter fun _ ↦ ?_)
  intro first hfirst second hsecond leftWeight rightWeight hleft hright hsum
  have heq : slope * (leftWeight • first + rightWeight • second) + offset =
      leftWeight • (slope * first + offset) + rightWeight • (slope * second + offset) := by
    simp only [smul_eq_mul]
    linear_combination -offset * hsum
  change slope * (leftWeight • first + rightWeight • second) + offset ∈ Icc lower upper
  rw [heq]
  exact convex_Icc _ _ hfirst hsecond hleft hright hsum

private theorem affineGapBand_subset_interior {radius outerRadius lower outerLower upper
    outerUpper slope : ℝ} {offsets : Set ℝ} (hfinite : offsets.Finite)
    (hradius : radius < outerRadius) (hlower : outerLower < lower)
    (hupper : upper < outerUpper) :
    affineGapBand radius lower upper slope offsets ⊆
      interior (affineGapBand outerRadius outerLower outerUpper slope offsets) := by
  let openBand : Set ℝ := Ioo (-outerRadius) outerRadius ∩
    ⋂ offset ∈ offsets, (fun coord ↦ slope * coord + offset) ⁻¹' Ioo outerLower outerUpper
  have hopen : IsOpen openBand := isOpen_Ioo.inter (hfinite.isOpen_biInter fun offset _ ↦
    isOpen_Ioo.preimage ((continuous_const.mul continuous_id).add continuous_const))
  have hsubset : openBand ⊆ affineGapBand outerRadius outerLower outerUpper slope offsets := by
    intro coord hcoord
    refine ⟨Ioo_subset_Icc_self hcoord.1, ?_⟩
    have hcoord' := hcoord.2
    simp only [mem_iInter] at hcoord' ⊢
    exact fun offset hoffset ↦ Ioo_subset_Icc_self (hcoord' offset hoffset)
  intro coord hcoord
  apply interior_mono hsubset
  rw [hopen.interior_eq]
  refine ⟨⟨(neg_lt_neg hradius).trans_le hcoord.1.1, hcoord.1.2.trans_lt hradius⟩, ?_⟩
  simp only [affineGapBand, mem_inter_iff, mem_iInter, mem_preimage, mem_Icc] at hcoord
  simp only [mem_iInter, mem_preimage, mem_Ioo]
  intro offset hoffset
  exact ⟨hlower.trans_le (hcoord.2 offset hoffset).1, (hcoord.2 offset hoffset).2.trans_lt hupper⟩

private theorem norm_integral_reciprocalDifference_le
    (radius lowerGap upperGap lowerSlope upperSlope bound : ℝ)
    (hradius : 0 ≤ radius) (hgap : 0 < lowerGap) (hgapOrder : lowerGap ≤ upperGap)
    (hslope : 0 < lowerSlope) (hslopeOrder : lowerSlope ≤ upperSlope) (hbound : 0 ≤ bound) :
    ∃ constant : ℝ, 0 ≤ constant ∧ ∀ (slope firstOffset secondOffset shift parameter : ℝ)
      (amplitude : ℝ → ℂ), |slope| ∈ Icc lowerSlope upperSlope →
      Function.support amplitude ⊆ affineGapBand radius lowerGap upperGap slope
        {firstOffset, secondOffset, firstOffset + shift, secondOffset + shift} →
      ContDiff ℝ 2 amplitude →
      (∀ order : ℕ, order ≤ 2 → ∀ coord, ‖iteratedDeriv order amplitude coord‖ ≤ bound) →
      ‖∫ coord, Complex.exp (((parameter *
          reciprocalDifference 1 slope firstOffset secondOffset shift coord : ℝ) : ℂ) *
          Complex.I) * amplitude coord‖ ≤
        constant / (1 + |parameter| * |(secondOffset - firstOffset) * shift|) ^ 2 := by
  let lengthBound := 2 * (radius + 1)
  let outerLower := lowerGap / 2
  let outerUpper := upperGap + 1
  let speedLower := 6 * lowerSlope / outerUpper ^ 4
  let speedDerivBound := 24 * upperSlope ^ 2 / outerLower ^ 5
  let speedSecondDerivBound := 120 * upperSlope ^ 3 / outerLower ^ 6
  let ibpBound := bound * (speedLower⁻¹ ^ 2 + 3 * speedDerivBound * speedLower⁻¹ ^ 3 +
    (speedSecondDerivBound * speedLower⁻¹ ^ 3 + 3 * speedDerivBound ^ 2 * speedLower⁻¹ ^ 4))
  have houterLower : 0 < outerLower := by dsimp [outerLower]; positivity
  have houterUpper : 0 < outerUpper := by dsimp [outerUpper]; linarith
  have hupperSlope : 0 < upperSlope := hslope.trans_le hslopeOrder
  have hlength : 0 ≤ lengthBound := by dsimp [lengthBound]; positivity
  have hibpBound : 0 ≤ ibpBound := by
    dsimp [ibpBound, speedLower, speedDerivBound, speedSecondDerivBound]
    positivity
  refine ⟨4 * (bound + ibpBound) * lengthBound, by positivity, ?_⟩
  intro slope firstOffset secondOffset shift parameter amplitude hslopeBand hsupp hdiff hAmp
  let offsets : Set ℝ := {firstOffset, secondOffset, firstOffset + shift, secondOffset + shift}
  let inner := affineGapBand radius lowerGap upperGap slope offsets
  let outer := affineGapBand (radius + 1) outerLower outerUpper slope offsets
  let intensity := |parameter| * |(secondOffset - firstOffset) * shift|
  let integrand (coord : ℝ) := Complex.exp (((parameter *
    reciprocalDifference 1 slope firstOffset secondOffset shift coord : ℝ) : ℂ) *
      Complex.I) * amplitude coord
  change ‖∫ coord, integrand coord‖ ≤ 4 * (bound + ibpBound) * lengthBound / (1 + intensity) ^ 2
  have hIntensity : 0 ≤ intensity := by dsimp [intensity]; positivity
  have hdenPos : 0 < (1 + intensity) ^ 2 := by positivity
  by_cases hne : outer.Nonempty
  swap
  · have hinner : inner ⊆ outer :=
      (affineGapBand_subset_interior (by simp [offsets]) (by linarith)
        (by dsimp [outerLower]; linarith)
        (by dsimp [outerUpper]; linarith)).trans interior_subset
    have hzero coord : amplitude coord = 0 := by
      by_contra hnz
      exact hne ⟨coord, hinner (hsupp hnz)⟩
    simp only [integrand, hzero, mul_zero, integral_zero, norm_zero]
    positivity
  have hclosed : IsClosed outer := isClosed_affineGapBand ..
  have hconvex : Convex ℝ outer := convex_affineGapBand ..
  have hcompact : IsCompact outer := isCompact_Icc.of_isClosed_subset hclosed fun _ hp ↦ hp.1
  let lower := sInf outer
  let upper := sSup outer
  have hintervalEq : outer = Icc lower upper :=
    eq_Icc_of_connected_compact ⟨hne, hconvex.isPreconnected⟩ hcompact
  have hlower : lower ∈ outer := hcompact.sInf_mem hne
  have hupper : upper ∈ outer := hcompact.sSup_mem hne
  have hinterval : lower ≤ upper := (hintervalEq ▸ hlower).2
  have hlengthBound : upper - lower ≤ lengthBound := by
    have hlo : -(radius + 1) ≤ lower := hlower.1.1
    have hup : upper ≤ radius + 1 := hupper.1.2
    dsimp [lengthBound]
    linarith
  have hinner : inner ⊆ interior outer :=
    affineGapBand_subset_interior (by simp [offsets]) (by linarith)
      (by dsimp [outerLower]; linarith)
      (by dsimp [outerUpper]; linarith)
  have hendpoints (coord : ℝ) (hcoord : coord = lower ∨ coord = upper) :
      amplitude =ᶠ[𝓝 coord] 0 := by
    have hnmem : coord ∉ inner := by
      intro hmem
      have hmem' := hinner hmem
      rw [hintervalEq, interior_Icc] at hmem'
      rcases hcoord with rfl | rfl
      · exact lt_irrefl _ hmem'.1
      · exact lt_irrefl _ hmem'.2
    have hopen := (isClosed_affineGapBand radius lowerGap upperGap slope offsets).isOpen_compl
    filter_upwards [hopen.mem_nhds hnmem] with point hpoint
    exact Function.notMem_support.mp (fun h ↦ hpoint (hsupp h))
  have hIntegral : (∫ coord, integrand coord) = ∫ coord in lower..upper, integrand coord := by
    rw [intervalIntegral.integral_of_le hinterval]
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro coord hcoord
    have hnmem : coord ∉ Function.support amplitude := by
      intro hmem
      have hmem' := hinner (hsupp hmem)
      rw [hintervalEq, interior_Icc] at hmem'
      exact hcoord (Ioo_subset_Ioc_self hmem')
    simp [integrand, Function.notMem_support.mp hnmem]
  have hexp coord : ‖integrand coord‖ = ‖amplitude coord‖ := by
    dsimp only [integrand]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hIntegral, le_div_iff₀ hdenPos]
  by_cases hsmall : intensity ≤ 1
  · have hbase : ‖∫ coord in lower..upper, integrand coord‖ ≤ bound * (upper - lower) := by
      rw [← abs_of_nonneg (sub_nonneg.mpr hinterval)]
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro coord _
      rw [hexp]
      simpa only [iteratedDeriv_zero] using hAmp 0 (by norm_num) coord
    calc
      _ ≤ (bound * (upper - lower)) * 2 ^ 2 := by gcongr; linarith
      _ ≤ (bound + ibpBound) * lengthBound * 2 ^ 2 := by gcongr; linarith
      _ = _ := by ring
  · have hlarge : 0 < intensity := lt_trans zero_lt_one (lt_of_not_ge hsmall)
    have hderiv : Differentiable ℝ amplitude := hdiff.differentiable (by norm_num)
    have hderivDeriv : Differentiable ℝ (deriv amplitude) :=
      (hdiff.of_le (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).deriv'.differentiable one_ne_zero
    have hsecond : Continuous (deriv (deriv amplitude)) := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
        hdiff.continuous_iteratedDeriv' 2
    have hdenom coord (hcoord : coord ∈ Icc lower upper) offset
        (hoffset : offset ∈ ({firstOffset, secondOffset} : Set ℝ)) :
        slope * coord + offset ∈ Icc outerLower outerUpper ∧
          slope * coord + offset + shift ∈ Icc outerLower outerUpper := by
      have hmem : coord ∈ outer := hintervalEq.symm ▸ hcoord
      have hall : ∀ offset ∈ offsets, slope * coord + offset ∈ Icc outerLower outerUpper := by
        simpa only [mem_iInter, mem_preimage] using hmem.2
      rw [add_assoc]
      rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hoffset :
        offset = firstOffset ∨ offset = secondOffset) with rfl | rfl
      · exact ⟨hall _ (by simp [offsets]), hall _ (by simp [offsets])⟩
      · exact ⟨hall _ (by simp [offsets]), hall _ (by simp [offsets])⟩
    have hIBP : ‖∫ coord in lower..upper, integrand coord‖ ≤
        ibpBound * (upper - lower) * intensity⁻¹ ^ 2 := by
      refine norm_intervalIntegral_reciprocalDifference_le hinterval houterLower hslope
        hslopeBand hdenom (fun coord _ ↦ (hderiv coord).hasDerivAt)
        (fun coord _ ↦ (hderivDeriv coord).hasDerivAt) hsecond.continuousOn
        ((hendpoints lower (Or.inl rfl)).eq_of_nhds) ((hendpoints upper (Or.inr rfl)).eq_of_nhds)
        ?_ ?_ ?_ ?_ ?_ hlarge
      · rw [(hendpoints lower (Or.inl rfl)).deriv_eq, deriv_zero, Pi.zero_apply]
      · rw [(hendpoints upper (Or.inr rfl)).deriv_eq, deriv_zero, Pi.zero_apply]
      · exact fun coord _ ↦ by simpa only [iteratedDeriv_zero] using hAmp 0 (by norm_num) coord
      · exact fun coord _ ↦ by simpa only [iteratedDeriv_one] using hAmp 1 (by norm_num) coord
      · exact fun coord _ ↦ by
          simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hAmp 2 (by norm_num) coord
    calc
      _ ≤ (ibpBound * (upper - lower) * intensity⁻¹ ^ 2) * (2 * intensity) ^ 2 := by
        gcongr
        linarith
      _ = 4 * ibpBound * (upper - lower) := by field_simp [hlarge.ne']; ring
      _ ≤ _ := by gcongr; linarith

private theorem norm_iteratedFDeriv_verticalSlice_le {amplitude : ℝ × ℝ → ℂ}
    (hdiff : ContDiff ℝ 2 amplitude) {bound : ℝ}
    (hbound : ∀ order : ℕ, order ≤ 2 → ∀ point,
      ‖iteratedFDeriv ℝ order amplitude point‖ ≤ bound)
    (first shift coord : ℝ) (order : ℕ) (horder : order ≤ 2) :
    ‖iteratedFDeriv ℝ order (fun value : ℝ ↦ amplitude (first, value + shift)) coord‖ ≤ bound := by
  let vertical := ContinuousLinearMap.inr ℝ ℝ ℝ
  let translated := fun point : ℝ × ℝ ↦ amplitude (point + (first, shift))
  have htranslate : ContDiff ℝ 2 translated :=
    hdiff.comp (contDiff_id.add contDiff_const)
  have hnorm : ‖vertical‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℝ
  have heq : (fun value : ℝ ↦ amplitude (first, value + shift)) = translated ∘ vertical := by
    funext value
    change amplitude (first, value + shift) = amplitude (0 + first, value + shift)
    rw [zero_add]
  rw [heq]
  rw [vertical.iteratedFDeriv_comp_right htranslate coord (by exact_mod_cast horder)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc
    _ ≤ ‖iteratedFDeriv ℝ order translated (vertical coord)‖ * ∏ _ : Fin order, (1 : ℝ) := by
      gcongr with index
    _ ≤ bound := by
      rw [Finset.prod_const_one, mul_one]
      rw [show translated = (fun point ↦ amplitude (point + (first, shift))) from rfl,
        iteratedFDeriv_comp_add_right]
      exact hbound order horder (vertical coord + (first, shift))

private theorem norm_iteratedFDeriv_mul_le_of_uniform_bounds {first second : ℝ → ℂ}
    (hfirst : ContDiff ℝ 2 first) (hsecond : ContDiff ℝ 2 second)
    {firstBound secondBound : ℝ} (hfirstBound : 0 ≤ firstBound) (hsecondBound : 0 ≤ secondBound)
    (hfirstNorm : ∀ order : ℕ, order ≤ 2 → ∀ coord,
      ‖iteratedFDeriv ℝ order first coord‖ ≤ firstBound)
    (hsecondNorm : ∀ order : ℕ, order ≤ 2 → ∀ coord,
      ‖iteratedFDeriv ℝ order second coord‖ ≤ secondBound)
    (order : ℕ) (horder : order ≤ 2) (coord : ℝ) :
    ‖iteratedFDeriv ℝ order (fun value ↦ first value * second value) coord‖ ≤
      4 * firstBound * secondBound := by
  apply (norm_iteratedFDeriv_mul_le hfirst hsecond coord (by exact_mod_cast horder)).trans
  calc
    _ ≤ ∑ index ∈ Finset.range (order + 1), (order.choose index : ℝ) *
        (firstBound * secondBound) := by
      refine Finset.sum_le_sum fun index hindex ↦ ?_
      rw [← mul_assoc]
      have hindexLe : index ≤ order := Nat.lt_succ_iff.mp (Finset.mem_range.mp hindex)
      have hleft := hfirstNorm index (hindexLe.trans horder) coord
      have hright := hsecondNorm (order - index) ((Nat.sub_le _ _).trans horder) coord
      gcongr
    _ = (2 : ℝ) ^ order * (firstBound * secondBound) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      simpa only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) horder

private noncomputable def autocorrelationKernel (scale ratio numerator leftSlope rightSlope : ℝ)
    (amplitude : ℝ × ℝ → ℂ) (shift : ℝ) (point : ℝ × ℝ) : ℂ :=
  let gap := rightSlope * point.2 - leftSlope * point.1
  let nextGap := rightSlope * (point.2 + shift) - leftSlope * (point.1 - ratio * shift)
  Complex.exp (((2 * Real.pi * scale * numerator * (gap⁻¹ - nextGap⁻¹) : ℝ) : ℂ) * Complex.I) *
    (amplitude point * star (amplitude (point.1 - ratio * shift, point.2 + shift)))

private theorem norm_integral_autocorrelationKernel_mul_star_le
    (extent lowerSlope upperSlope lowerGap upperGap derivativeBound : ℝ)
    (hextent : 0 ≤ extent) (hslope : 0 < lowerSlope) (hslopeOrder : lowerSlope ≤ upperSlope)
    (hgap : 0 < lowerGap) (hgapOrder : lowerGap ≤ upperGap) (hbound : 0 ≤ derivativeBound) :
    ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ (amplitude : ℝ × ℝ → ℂ) (scale ratio numerator leftSlope rightSlope : ℝ),
        0 < scale → |leftSlope| ∈ Icc lowerSlope upperSlope →
        |rightSlope| ∈ Icc lowerSlope upperSlope →
        Function.support amplitude ⊆ {point | |point.1| ≤ extent ∧ |point.2| ≤ extent ∧
          rightSlope * point.2 - leftSlope * point.1 ∈ Icc lowerGap upperGap} →
        ContDiff ℝ 2 amplitude →
        (∀ order : ℕ, order ≤ 2 → ∀ point,
          ‖iteratedFDeriv ℝ order amplitude point‖ ≤ derivativeBound) →
        ∀ first second shift : ℝ,
          let kernel := autocorrelationKernel scale ratio numerator leftSlope rightSlope
            amplitude shift
          ‖∫ coord, kernel (first, coord) * star (kernel (second, coord))‖ ≤
            constant / (1 + scale * |first - second| *
              |numerator * (rightSlope + ratio * leftSlope) * shift|) ^ 2 := by
  obtain ⟨constant, hconstant, hkernel⟩ := norm_integral_reciprocalDifference_le extent lowerGap
    upperGap lowerSlope upperSlope (64 * derivativeBound ^ 4) hextent hgap hgapOrder hslope
    hslopeOrder (by positivity)
  refine ⟨constant / min 1 (2 * Real.pi * lowerSlope) ^ 2, by positivity [Real.pi_pos], ?_⟩
  intro amplitude scale ratio numerator leftSlope rightSlope hscale hleftSlope hrightSlope
    hsupp hdiff hAmp first second shift
  let parameter := 2 * Real.pi * scale * numerator
  let gapShift := (rightSlope + ratio * leftSlope) * shift
  let firstOffset := -leftSlope * first
  let secondOffset := -leftSlope * second
  let cutoff (value time : ℝ) := amplitude (value, time) *
    star (amplitude (value - ratio * shift, time + shift))
  let product (time : ℝ) := cutoff first time * star (cutoff second time)
  have hslice (value timeShift : ℝ) :
      ContDiff ℝ 2 (fun time : ℝ ↦ amplitude (value, time + timeShift)) :=
    hdiff.comp (contDiff_const.prodMk (contDiff_id.add contDiff_const))
  have hcutDiff (value : ℝ) : ContDiff ℝ 2 (cutoff value) :=
    (hdiff.comp (contDiff_const.prodMk contDiff_id)).mul
      (Complex.conjCLE.contDiff.comp (hslice (value - ratio * shift) shift))
  have hcutBound (value : ℝ) (order : ℕ) (horder : order ≤ 2) (time : ℝ) :
      ‖iteratedFDeriv ℝ order (cutoff value) time‖ ≤ 4 * derivativeBound * derivativeBound := by
    have hsliceZero : ContDiff ℝ 2 (fun time ↦ amplitude (value, time)) :=
      hdiff.comp (contDiff_const.prodMk contDiff_id)
    have hsliceStar : ContDiff ℝ 2 (fun time ↦ star
        (amplitude (value - ratio * shift, time + shift))) :=
      Complex.conjCLE.contDiff.comp (hslice (value - ratio * shift) shift)
    refine norm_iteratedFDeriv_mul_le_of_uniform_bounds hsliceZero hsliceStar hbound hbound
      (fun n hn coord ↦ ?_) (fun n hn coord ↦ ?_) order horder time
    · simpa only [add_zero] using norm_iteratedFDeriv_verticalSlice_le hdiff hAmp value 0 coord n hn
    · change ‖iteratedFDeriv ℝ n (Complex.conjLIE ∘ _) coord‖ ≤ derivativeBound
      rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
      exact norm_iteratedFDeriv_verticalSlice_le hdiff hAmp (value - ratio * shift) shift coord n hn
  have hprodDiff : ContDiff ℝ 2 product := (hcutDiff first).mul
    (Complex.conjCLE.contDiff.comp (hcutDiff second))
  have hprodBound (order : ℕ) (horder : order ≤ 2) (time : ℝ) :
      ‖iteratedDeriv order product time‖ ≤ 64 * derivativeBound ^ 4 := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [norm_one, Finset.prod_const_one, mul_one]
    have hstar : ContDiff ℝ 2 (Complex.conjLIE ∘ cutoff second) :=
      Complex.conjCLE.contDiff.comp (hcutDiff second)
    have hstarBound (n : ℕ) (hn : n ≤ 2) (coord : ℝ) :
        ‖iteratedFDeriv ℝ n (Complex.conjLIE ∘ cutoff second) coord‖ ≤
          4 * derivativeBound * derivativeBound := by
      rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
      exact hcutBound second n hn coord
    calc
      ‖iteratedFDeriv ℝ order product time‖ ≤
          4 * (4 * derivativeBound * derivativeBound) * (4 * derivativeBound * derivativeBound) :=
        norm_iteratedFDeriv_mul_le_of_uniform_bounds (hcutDiff first) hstar
          (by positivity) (by positivity) (hcutBound first) hstarBound order horder time
      _ = 64 * derivativeBound ^ 4 := by ring
  have hprodSupp : Function.support product ⊆ affineGapBand extent lowerGap upperGap rightSlope
      {firstOffset, secondOffset, firstOffset + gapShift, secondOffset + gapShift} := by
    intro coord hcoord
    have hcutFirst : cutoff first coord ≠ 0 := left_ne_zero_of_mul hcoord
    have hcutSecond : cutoff second coord ≠ 0 := fun h ↦ hcoord (by simp [product, h])
    have hsuppAt value (hv : cutoff value coord ≠ 0) :
        (|value| ≤ extent ∧ |coord| ≤ extent ∧
          rightSlope * coord - leftSlope * value ∈ Icc lowerGap upperGap) ∧
        rightSlope * (coord + shift) - leftSlope * (value - ratio * shift) ∈
          Icc lowerGap upperGap := by
      have hshifted : amplitude (value - ratio * shift, coord + shift) ≠ 0 :=
        fun h ↦ hv (by simp [cutoff, h])
      exact ⟨hsupp (left_ne_zero_of_mul hv), (hsupp hshifted).2.2⟩
    have hfirst := hsuppAt first hcutFirst
    have hsecond := hsuppAt second hcutSecond
    refine ⟨abs_le.mp hfirst.1.2.1, ?_⟩
    simp only [mem_iInter, mem_preimage, mem_insert_iff, mem_singleton_iff]
    intro offset hoffset
    rcases hoffset with rfl | rfl | rfl | rfl
    · convert hfirst.1.2.2 using 1
      dsimp [firstOffset]
      ring
    · convert hsecond.1.2.2 using 1
      dsimp [secondOffset]
      ring
    · convert hfirst.2 using 1
      dsimp [firstOffset, gapShift]
      ring
    · convert hsecond.2 using 1
      dsimp [secondOffset, gapShift]
      ring
  have hformula (coord : ℝ) :
      autocorrelationKernel scale ratio numerator leftSlope rightSlope amplitude shift
          (first, coord) *
        star (autocorrelationKernel scale ratio numerator leftSlope rightSlope amplitude shift
          (second, coord)) =
        Complex.exp (((parameter * reciprocalDifference 1 rightSlope firstOffset secondOffset
          gapShift coord : ℝ) : ℂ) * Complex.I) * product coord := by
    have hgapFirst : rightSlope * coord - leftSlope * first =
        rightSlope * coord + firstOffset := by dsimp [firstOffset]; ring
    have hgapSecond : rightSlope * coord - leftSlope * second =
        rightSlope * coord + secondOffset := by dsimp [secondOffset]; ring
    have hshiftFirst : rightSlope * (coord + shift) - leftSlope * (first - ratio * shift) =
        rightSlope * coord + firstOffset + gapShift := by dsimp [firstOffset, gapShift]; ring
    have hshiftSecond : rightSlope * (coord + shift) - leftSlope * (second - ratio * shift) =
        rightSlope * coord + secondOffset + gapShift := by dsimp [secondOffset, gapShift]; ring
    dsimp only [autocorrelationKernel]
    rw [hgapFirst, hgapSecond, hshiftFirst, hshiftSecond]
    simp only [Complex.star_def, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    · simp only [parameter, reciprocalDifference, zpow_neg, zpow_natCast, pow_one,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv]
      ring
    · simp only [cutoff, Complex.star_def, map_mul]
  let intensity := scale * |first - second| * |numerator * (rightSlope + ratio * leftSlope) * shift|
  let minimum := min 1 (2 * Real.pi * lowerSlope)
  have hminimum : 0 < minimum := by dsimp [minimum]; positivity [Real.pi_pos]
  have hIntensity : 0 ≤ intensity := by dsimp [intensity]; positivity
  have hcompare : minimum * (1 + intensity) ≤
      1 + |parameter| * |(secondOffset - firstOffset) * gapShift| := by
    have hoffset : secondOffset - firstOffset = leftSlope * (first - second) := by
      dsimp [secondOffset, firstOffset]
      ring
    have hParameter : |parameter| * |(secondOffset - firstOffset) * gapShift| =
        (2 * Real.pi * |leftSlope|) * intensity := by
      rw [hoffset]
      simp only [parameter, gapShift, intensity, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_pos hscale, show |(2 : ℝ)| = 2 by norm_num]
      ring
    rw [hParameter, mul_add, mul_one]
    gcongr
    · exact min_le_left ..
    · exact (min_le_right ..).trans (by gcongr; exact hleftSlope.1)
  dsimp only
  simp_rw [hformula]
  apply (hkernel rightSlope firstOffset secondOffset gapShift parameter product hrightSlope
    hprodSupp hprodDiff hprodBound).trans
  change _ ≤ constant / minimum ^ 2 / (1 + intensity) ^ 2
  rw [div_div, ← mul_pow]
  exact div_le_div_of_nonneg_left hconstant (by positivity) (by gcongr)

private theorem integrable_of_bounded_in_compact {α β : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] [T2Space α]
    [NormedAddCommGroup β] {measure : Measure α} [IsFiniteMeasureOnCompacts measure]
    {function : α → β} (hmeas : AEStronglyMeasurable function measure)
    {domain : Set α} (hcompact : IsCompact domain) (hsupport : Function.support function ⊆ domain)
    {bound : ℝ} (hbound : ∀ point, ‖function point‖ ≤ bound) : Integrable function measure := by
  have hint : Integrable (domain.indicator (fun _ ↦ bound)) measure :=
    (integrableOn_const (C := bound) hcompact.measure_lt_top.ne).integrable_indicator
      hcompact.isClosed.measurableSet
  refine hint.mono' hmeas (Filter.Eventually.of_forall fun point ↦ ?_)
  by_cases hpoint : point ∈ domain
  · rw [indicator_of_mem hpoint]
    exact hbound point
  · rw [indicator_of_notMem hpoint, Function.notMem_support.mp (fun h ↦ hpoint (hsupport h)),
      norm_zero]

private theorem enorm_integral_mul_star_self
    {input : ℝ → ℂ} (hint : Integrable (fun coord ↦ ‖input coord‖ ^ 2)) :
    ‖∫ coord, input coord * star (input coord)‖ₑ = ∫⁻ coord, ‖input coord‖ₑ ^ (2 : ℕ) := by
  simp_rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [show (∫ coord : ℝ, ((‖input coord‖ ^ 2 : ℝ) : ℂ)) =
    ((∫ coord : ℝ, ‖input coord‖ ^ 2 : ℝ) : ℂ) from integral_ofReal (𝕜 := ℂ),
    ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem lintegral_sq_enorm_adjoint_le {extent bound inputBound : ℝ}
    (hbound : 0 ≤ bound) (hinputBound : 0 ≤ inputBound)
    {kernel : ℝ × ℝ → ℂ} (hkernel : Measurable kernel)
    (hksupport : Function.support kernel ⊆ Icc (-extent) extent ×ˢ Icc (-extent) extent)
    (hknorm : ∀ point, ‖kernel point‖ ≤ bound)
    {input : ℝ → ℂ} (hinput : Measurable input) (hinorm : ∀ coord, ‖input coord‖ ≤ inputBound)
    {majorant : ℝ × ℝ → ℝ≥0∞} (hmaj : Measurable majorant) {mass : ℝ≥0∞}
    (hrow : ∀ row, ∫⁻ col, majorant (row, col) ≤ mass)
    (hcol : ∀ col, ∫⁻ row, majorant (row, col) ≤ mass)
    (hmajorant : ∀ first second,
      ‖∫ vert : ℝ, kernel (first, vert) * star (kernel (second, vert))‖ₑ ≤
        majorant (first, second)) :
    (∫⁻ vert, ‖∫ horiz, star (kernel (horiz, vert)) * input horiz‖ₑ ^ (2 : ℕ)) ≤
      mass * ∫⁻ horiz, ‖input horiz‖ₑ ^ (2 : ℕ) := by
  let window := Icc (-extent) extent
  let factor (vert horiz : ℝ) := star (kernel (horiz, vert)) * input horiz
  let adjoint (vert : ℝ) := ∫ horiz, factor vert horiz
  let product (vert : ℝ) (pair : ℝ × ℝ) := factor vert pair.1 * star (factor vert pair.2)
  have hstar : Measurable (star : ℂ → ℂ) := Complex.conjCLE.continuous.measurable
  have hfactor : Measurable (fun point : ℝ × ℝ ↦ factor point.1 point.2) :=
    (hstar.comp (hkernel.comp (measurable_snd.prodMk measurable_fst))).mul
      (hinput.comp measurable_snd)
  have hfactorBound (vert horiz : ℝ) : ‖factor vert horiz‖ ≤ bound * inputBound := by
    simpa only [factor, norm_mul, norm_star] using
      mul_le_mul (hknorm (horiz, vert)) (hinorm horiz) (norm_nonneg _) hbound
  have hfactorSupport : Function.support (fun point : ℝ × ℝ ↦ factor point.1 point.2) ⊆
      window ×ˢ window := by
    intro point hp
    obtain ⟨horiz, vert⟩ := hksupport (a := (point.2, point.1)) (by
      intro hz
      change kernel (point.2, point.1) = 0 at hz
      exact hp (by simp [factor, hz]))
    exact ⟨vert, horiz⟩
  have hprod : Measurable (Function.uncurry product) :=
    (hfactor.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (hstar.comp (hfactor.comp (measurable_fst.prodMk measurable_snd.snd)))
  have hprodInt : Integrable (Function.uncurry product) (volume.prod (volume.prod volume)) := by
    refine integrable_of_bounded_in_compact hprod.aestronglyMeasurable
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      (domain := window ×ˢ (window ×ˢ window)) ?_ (bound := (bound * inputBound) ^ 2) ?_
    · intro point hp
      change factor point.1 point.2.1 * star (factor point.1 point.2.2) ≠ 0 at hp
      have hleft : factor point.1 point.2.1 ≠ 0 := left_ne_zero_of_mul hp
      have hright : factor point.1 point.2.2 ≠ 0 := fun h ↦ hp (by rw [h, star_zero, mul_zero])
      have hleftWindow := hfactorSupport (a := (point.1, point.2.1)) hleft
      have hrightWindow := hfactorSupport (a := (point.1, point.2.2)) hright
      exact ⟨hleftWindow.1, hleftWindow.2, hrightWindow.2⟩
    · intro point
      dsimp only [Function.uncurry, product]
      rw [norm_mul, norm_star, pow_two]
      exact mul_le_mul (hfactorBound ..) (hfactorBound ..) (norm_nonneg _) (by positivity)
  have hexpand (vert : ℝ) : adjoint vert * star (adjoint vert) = ∫ pair, product vert pair := by
    change _ = ∫ pair, factor vert pair.1 * star (factor vert pair.2) ∂volume.prod volume
    rw [integral_prod_mul (factor vert) (fun horiz ↦ star (factor vert horiz))]
    congr 1
    exact integral_conj.symm
  have hnormInt : Integrable (fun vert ↦ ‖adjoint vert‖ ^ (2 : ℕ)) := by
    have hintegral := hprodInt.integral_prod_left
    refine hintegral.norm.congr (Filter.Eventually.of_forall fun vert ↦ ?_)
    change ‖∫ pair, product vert pair‖ = ‖adjoint vert‖ ^ (2 : ℕ)
    rw [← hexpand, norm_mul, norm_star, pow_two]
  have hmajInt (pair : ℝ × ℝ) : ‖∫ vert, product vert pair‖ₑ ≤
      ‖input pair.1‖ₑ * (majorant pair * ‖input pair.2‖ₑ) := by
    have heq (vert : ℝ) : product vert pair =
        input pair.1 * (star (kernel (pair.1, vert) * star (kernel (pair.2, vert))) *
          star (input pair.2)) := by
      simp only [product, factor, star_mul, star_star]
      ring
    simp_rw [heq, integral_const_mul, integral_mul_const]
    rw [show (∫ vert, star (kernel (pair.1, vert) * star (kernel (pair.2, vert)))) =
      star (∫ vert, kernel (pair.1, vert) * star (kernel (pair.2, vert))) from integral_conj]
    simp only [enorm_mul]
    simp only [← ofReal_norm, norm_star]
    gcongr
    simpa only [ofReal_norm] using hmajorant pair.1 pair.2
  let weighted (first : ℝ) := ∫⁻ second, majorant (first, second) * ‖input second‖ₑ
  have hweighted : Measurable weighted :=
    (hmaj.mul (hinput.enorm.comp measurable_snd)).lintegral_prod_right'
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hinput.enorm.aemeasurable hweighted.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hCS
  have hSchur := lintegral_sq_lintegral_mul_le hmaj hinput.enorm hrow hcol
  have hsquare (value : ℝ≥0∞) : (value ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = value := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  calc
    _ = ‖∫ vert, adjoint vert * star (adjoint vert)‖ₑ :=
      (enorm_integral_mul_star_self hnormInt).symm
    _ = ‖∫ pair, ∫ vert, product vert pair‖ₑ := by
      simp only [hexpand]
      congr 1
      exact integral_integral_swap hprodInt
    _ ≤ ∫⁻ pair, ‖input pair.1‖ₑ * (majorant pair * ‖input pair.2‖ₑ) :=
      (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono hmajInt)
    _ = ∫⁻ first, ‖input first‖ₑ * weighted first := by
      have hmeas : Measurable (fun pair : ℝ × ℝ ↦ ‖input pair.1‖ₑ *
          (majorant pair * ‖input pair.2‖ₑ)) :=
        (hinput.enorm.comp measurable_fst).mul (hmaj.mul (hinput.enorm.comp measurable_snd))
      change (∫⁻ pair : ℝ × ℝ, ‖input pair.1‖ₑ * (majorant pair * ‖input pair.2‖ₑ)
        ∂volume.prod volume) = _
      rw [lintegral_prod _ hmeas.aemeasurable]
      refine lintegral_congr fun first ↦ ?_
      have hsection : Measurable (fun second ↦ majorant (first, second) * ‖input second‖ₑ) :=
        (hmaj.comp measurable_prodMk_left).mul hinput.enorm
      change (∫⁻ second, ‖input first‖ₑ * (majorant (first, second) * ‖input second‖ₑ)) =
        ‖input first‖ₑ * ∫⁻ second, majorant (first, second) * ‖input second‖ₑ
      exact lintegral_const_mul ‖input first‖ₑ hsection
    _ ≤ (∫⁻ coord, ‖input coord‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) *
        (mass * mass * ∫⁻ coord, ‖input coord‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
      exact hCS.trans (mul_le_mul_right
        (ENNReal.rpow_le_rpow hSchur (by norm_num : (0 : ℝ) ≤ 1 / 2)) _)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg (mass * mass) _ (by norm_num), ← pow_two, hsquare]
      let square := ∫⁻ coord, ‖input coord‖ₑ ^ (2 : ℕ)
      change square ^ (1 / 2 : ℝ) * (mass * square ^ (1 / 2 : ℝ)) = mass * square
      rw [← mul_assoc, mul_comm (square ^ (1 / 2 : ℝ)) mass, mul_assoc, ← pow_two,
        ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num

private theorem lintegral_le_of_autocorrelation_split
    {ratio scaleParam radius : ℝ} (hratio : 0 < ratio) (hscaleParam : 0 < scaleParam)
    (hradius : 0 < radius) (hbalance : scaleParam * ratio * radius ^ 3 = 1)
    {left right slice : ℝ → ℝ≥0∞} (hleft : Measurable left) (hright : Measurable right)
    {nearBound farBound : ℝ≥0∞}
    (hnear : ∀ shift ∈ Icc (-radius) radius,
      slice shift ≤ nearBound * (∫⁻ coord, left coord) * (∫⁻ coord, right coord))
    (hfar : ∀ shift ∉ Icc (-radius) radius,
      slice shift ≤ farBound * ENNReal.ofReal (scaleParam * |shift|)⁻¹ ^ (1 / 2 : ℝ) *
        (∫⁻ coord, left coord * left (coord - ratio * shift)) ^ (1 / 2 : ℝ) *
        (∫⁻ coord, right coord * right (coord + shift)) ^ (1 / 2 : ℝ)) :
    (∫⁻ shift, slice shift) ≤ (2 * nearBound + farBound) * ENNReal.ofReal radius *
      (∫⁻ coord, left coord) * (∫⁻ coord, right coord) := by
  let near := Icc (-radius) radius
  let leftSquare := ∫⁻ coord, left coord
  let rightSquare := ∫⁻ coord, right coord
  let leftAuto (shift : ℝ) := ∫⁻ coord, left coord * left (coord - ratio * shift)
  let rightAuto (shift : ℝ) := ∫⁻ coord, right coord * right (coord + shift)
  let root (value : ℝ≥0∞) := value ^ (1 / 2 : ℝ)
  have hrootNonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hrootMul (first second : ℝ≥0∞) : root (first * second) = root first * root second :=
    ENNReal.mul_rpow_of_nonneg _ _ hrootNonneg
  have hrootSquare (value : ℝ≥0∞) : root (value * value) = value := by
    dsimp only [root]
    rw [← pow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hleftAuto : Measurable leftAuto := by
    have hmeas : Measurable (fun point : ℝ × ℝ ↦ left point.2 *
        left (point.2 - ratio * point.1)) := (hleft.comp measurable_snd).mul
      (hleft.comp (measurable_snd.sub (measurable_const.mul measurable_fst)))
    exact hmeas.lintegral_prod_right'
  have hrightAuto : Measurable rightAuto := by
    have hmeas : Measurable (fun point : ℝ × ℝ ↦ right point.2 * right (point.2 + point.1)) :=
      (hright.comp measurable_snd).mul (hright.comp (measurable_snd.add measurable_fst))
    exact hmeas.lintegral_prod_right'
  have hleftMass : (∫⁻ shift, leftAuto shift) =
      ENNReal.ofReal ratio⁻¹ * leftSquare * leftSquare := by
    simpa only [leftAuto, leftSquare, abs_of_pos (inv_pos.mpr hratio)] using
      lintegral_lintegral_mul_sub_mul left left hleft.aemeasurable hleft.aemeasurable hratio.ne'
  have hrightMass : (∫⁻ shift, rightAuto shift) = rightSquare * rightSquare := by
    simpa [rightAuto, rightSquare, sub_eq_add_neg] using
      lintegral_lintegral_mul_sub_mul right right hright.aemeasurable hright.aemeasurable
        (show (-1 : ℝ) ≠ 0 by norm_num)
  have hCS : (∫⁻ shift, root (leftAuto shift) * root (rightAuto shift)) ≤
      root (ENNReal.ofReal ratio⁻¹) * leftSquare * rightSquare := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      (hleftAuto.pow_const (1 / 2 : ℝ)).aemeasurable
      (hrightAuto.pow_const (1 / 2 : ℝ)).aemeasurable
    have hsq (value : ℝ≥0∞) : (root value) ^ (2 : ℝ) = value := by
      dsimp only [root]
      rw [← ENNReal.rpow_mul]
      norm_num
    simp only [Pi.mul_apply] at h
    change _ ≤ root (∫⁻ shift, root (leftAuto shift) ^ (2 : ℝ)) *
      root (∫⁻ shift, root (rightAuto shift) ^ (2 : ℝ)) at h
    simpa only [hsq, hleftMass, hrightMass, mul_assoc, hrootMul (ENNReal.ofReal ratio⁻¹),
      hrootSquare] using h
  have hnearIntegral : (∫⁻ shift in near, slice shift) ≤
      (2 * nearBound) * ENNReal.ofReal radius * leftSquare * rightSquare := by
    calc
      _ ≤ ∫⁻ _ in near, nearBound * leftSquare * rightSquare :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr
          (Filter.Eventually.of_forall hnear))
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        change (nearBound * leftSquare * rightSquare) * volume (Icc (-radius) radius) = _
        rw [Real.volume_Icc,
          show radius - -radius = 2 * radius by ring, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]
        ac_rfl
  have hscale (shift : ℝ) (hshift : shift ∉ near) : radius ≤ |shift| := by
    by_contra! hlt
    exact hshift (abs_le.mp hlt.le)
  have hfarIntegral : (∫⁻ shift in nearᶜ, slice shift) ≤
      farBound * ENNReal.ofReal radius * leftSquare * rightSquare := by
    let coeff := ENNReal.ofReal (scaleParam * radius)⁻¹
    calc
      _ ≤ ∫⁻ shift in nearᶜ, (farBound * root coeff) *
          (root (leftAuto shift) * root (rightAuto shift)) := by
        apply lintegral_mono_ae
        rw [ae_restrict_iff' measurableSet_Icc.compl]
        refine Filter.Eventually.of_forall fun shift hshift ↦ (hfar shift hshift).trans ?_
        change farBound * root (ENNReal.ofReal (scaleParam * |shift|)⁻¹) *
          root (leftAuto shift) * root (rightAuto shift) ≤ _
        rw [mul_assoc (_ * _)]
        gcongr
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
          (inv_anti₀ (mul_pos hscaleParam hradius) (mul_le_mul_of_nonneg_left
            (hscale shift hshift) hscaleParam.le))) hrootNonneg
      _ ≤ ∫⁻ shift, (farBound * root coeff) *
          (root (leftAuto shift) * root (rightAuto shift)) := setLIntegral_le_lintegral _ _
      _ ≤ (farBound * root coeff) * (root (ENNReal.ofReal ratio⁻¹) * leftSquare * rightSquare) := by
        have hmeas : Measurable (fun shift ↦ root (leftAuto shift) * root (rightAuto shift)) :=
          (hleftAuto.pow_const _).mul (hrightAuto.pow_const _)
        rw [lintegral_const_mul _ hmeas]
        gcongr
      _ = _ := by
        have heq : (scaleParam * radius)⁻¹ * ratio⁻¹ = radius ^ 2 := by
          field_simp
          linear_combination -hbalance
        have hcoeff : root coeff * root (ENNReal.ofReal ratio⁻¹) = ENNReal.ofReal radius := by
          rw [← hrootMul, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (scaleParam * radius)⁻¹)]
          rw [heq, pow_two, ENNReal.ofReal_mul hradius.le, hrootSquare]
        calc
          _ = farBound * (root coeff * root (ENNReal.ofReal ratio⁻¹)) *
              leftSquare * rightSquare := by ac_rfl
          _ = _ := by rw [hcoeff]
  rw [← lintegral_add_compl slice measurableSet_Icc]
  refine (add_le_add hnearIntegral hfarIntegral).trans_eq ?_
  rw [add_mul, add_mul, add_mul]

private theorem integrable_inverseSquareWeight : Integrable (fun coord : ℝ ↦
    (1 + |coord|)⁻¹ ^ (2 : ℕ)) := by
  let weight (coord : ℝ) := (1 + |coord|)⁻¹ ^ (2 : ℕ)
  have hpos : IntegrableOn weight (Ioi 0) := by
    let translate := Homeomorph.addRight (1 : ℝ)
    have hpres := measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)
    have hint := (hpres.integrableOn_comp_preimage translate.measurableEmbedding).mpr
        (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) (c := 1) zero_lt_one)
    have hpre : (fun coord : ℝ ↦ coord + 1) ⁻¹' Ioi 1 = Ioi 0 := by
      ext coord
      change (1 < coord + 1) ↔ 0 < coord
      constructor <;> intro h <;> linarith
    rw [hpre] at hint
    refine hint.congr_fun (fun coord hcoord ↦ ?_) measurableSet_Ioi
    have hcoordPos : 0 < coord := hcoord
    change (coord + 1) ^ (-2 : ℝ) = (1 + |coord|)⁻¹ ^ (2 : ℕ)
    rw [abs_of_pos hcoordPos, add_comm (1 : ℝ),
      show (-2 : ℝ) = -(2 : ℝ) by rfl, Real.rpow_neg (by positivity), inv_pow]
    norm_num
  have hneg : IntegrableOn weight (Iio 0) := by
    let reflect := Homeomorph.neg ℝ
    have hpres : MeasurePreserving (fun coord : ℝ ↦ -coord) volume volume :=
      ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
    have hint := (hpres.integrableOn_comp_preimage reflect.measurableEmbedding).mpr hpos
    have hpre : (fun coord : ℝ ↦ -coord) ⁻¹' Ioi 0 = Iio 0 := by
      ext coord
      change 0 < -coord ↔ coord < 0
      exact neg_pos
    rw [hpre] at hint
    refine hint.congr_fun (fun coord _ ↦ ?_) measurableSet_Iio
    change weight (-coord) = weight coord
    rw [show weight (-coord) = (1 + |-coord|)⁻¹ ^ (2 : ℕ) from rfl, abs_neg]
  rw [← integrableOn_univ, ← Iic_union_Ioi, integrableOn_union]
  exact ⟨(integrableOn_Iic_iff_integrableOn_Iio).mpr hneg, hpos⟩

private theorem lintegral_inverseSquareWeight_sub_mul {scale : ℝ} (hscale : 0 < scale)
    (shift : ℝ) :
    (∫⁻ coord : ℝ, ENNReal.ofReal ((1 + scale * |shift - coord|)⁻¹ ^ (2 : ℕ))) =
      ENNReal.ofReal scale⁻¹ * (∫⁻ coord : ℝ, ENNReal.ofReal ((1 + |coord|)⁻¹ ^ (2 : ℕ))) := by
  let weight (coord : ℝ) := ENNReal.ofReal ((1 + |coord|)⁻¹ ^ (2 : ℕ))
  have hweight (coord : ℝ) : ENNReal.ofReal ((1 + scale * |shift - coord|)⁻¹ ^ (2 : ℕ)) =
      weight (scale * (shift - coord)) := by
    change _ = ENNReal.ofReal ((1 + |scale * (shift - coord)|)⁻¹ ^ (2 : ℕ))
    rw [abs_mul, abs_of_pos hscale]
  simp_rw [hweight]
  rw [lintegral_sub_left_eq_self (fun coord ↦ weight (scale * coord)) shift,
    lintegral_comp_mul_left hscale.ne', abs_of_pos (inv_pos.mpr hscale)]

private theorem enorm_horizontalOscillation_sq_lintegral_le
    {extent bound leftBound rightBound : ℝ}
    (hbound : 0 ≤ bound) (hleftBound : 0 ≤ leftBound) (hrightBound : 0 ≤ rightBound)
    {amplitude : ℝ × ℝ → ℂ} (hAmp : Measurable amplitude)
    (hsupport : Function.support amplitude ⊆ Icc (-extent) extent ×ˢ Icc (-extent) extent)
    (hAmpNorm : ∀ point, ‖amplitude point‖ ≤ bound)
    {left right : ℝ → ℂ} (hleft : Measurable left) (hright : Measurable right)
    (hleftNorm : ∀ coord, ‖left coord‖ ≤ leftBound)
    (hrightNorm : ∀ coord, ‖right coord‖ ≤ rightBound)
    (scale ratio numerator leftSlope rightSlope : ℝ) :
    let leftAuto (shift coord : ℝ) := left coord * star (left (coord - ratio * shift))
    let rightAuto (shift coord : ℝ) := right coord * star (right (coord + shift))
    let kernel := autocorrelationKernel scale ratio numerator leftSlope rightSlope amplitude
    (∫⁻ output, ‖horizontalOscillation scale ratio numerator leftSlope rightSlope amplitude
      left right output‖ₑ ^ (2 : ℕ)) ≤
      ∫⁻ shift, ‖∫ coord, rightAuto shift coord *
        ∫ first, kernel shift (first, coord) * leftAuto shift first‖ₑ := by
  dsimp only
  let window := Icc (-extent) extent
  let radius := (1 + |ratio|) * extent
  let first (output coord : ℝ) := output - ratio * coord
  let gap (output coord : ℝ) := rightSlope * coord - leftSlope * first output coord
  let term (output coord : ℝ) := Complex.exp (2 * Real.pi * Complex.I * scale * numerator /
    gap output coord) * amplitude (first output coord, coord) * left (first output coord) *
      right coord
  let expanded (point : ℝ × ℝ × ℝ) := term point.1 point.2.1 * star (term point.1 point.2.2)
  have hterm : Measurable (Function.uncurry term) := by
    have hfirst : Measurable (fun point : ℝ × ℝ ↦ first point.1 point.2) :=
      measurable_fst.sub (measurable_const.mul measurable_snd)
    have hgap : Measurable (fun point : ℝ × ℝ ↦ gap point.1 point.2) :=
      (measurable_const.mul measurable_snd).sub (measurable_const.mul hfirst)
    exact ((Complex.continuous_exp.measurable.comp (measurable_const.div
      (Complex.continuous_ofReal.measurable.comp hgap))).mul
        (hAmp.comp (hfirst.prodMk measurable_snd))).mul (hleft.comp hfirst) |>.mul
          (hright.comp measurable_snd)
  have htermNorm output coord : ‖term output coord‖ ≤ bound * leftBound * rightBound := by
    have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * scale * numerator / gap output coord)‖ =
        1 := by
      have he := enorm_horizontalPhase scale numerator (gap output coord)
      simpa only [toReal_enorm, ENNReal.toReal_one] using congrArg ENNReal.toReal he
    dsimp only [term]
    simp only [norm_mul, hexp, one_mul]
    gcongr <;> first | exact hAmpNorm _ | exact hleftNorm _ | exact hrightNorm _
  have htermSupport output coord (hnz : term output coord ≠ 0) :
      output ∈ Icc (-radius) radius ∧ coord ∈ window := by
    have hamp : amplitude (first output coord, coord) ≠ 0 := fun hz ↦ hnz (by simp [term, hz])
    obtain ⟨hfirst, hcoord⟩ := hsupport hamp
    have hfirstAbs : |first output coord| ≤ extent := abs_le.mpr hfirst
    have hcoordAbs : |coord| ≤ extent := abs_le.mpr hcoord
    refine ⟨abs_le.mp ?_, hcoord⟩
    have heq : output = first output coord + ratio * coord := by dsimp [first]; ring
    calc
      |output| = |first output coord + ratio * coord| := congrArg abs heq
      _ ≤ |first output coord| + |ratio * coord| := abs_add_le ..
      _ ≤ extent + |ratio| * extent := by rw [abs_mul]; gcongr
      _ = radius := by dsimp [radius]; ring
  have hexpanded : Measurable expanded :=
    (hterm.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (Complex.conjCLE.continuous.measurable.comp
        (hterm.comp (measurable_fst.prodMk measurable_snd.snd)))
  have hint : Integrable expanded (volume.prod (volume.prod volume)) := by
    refine integrable_of_bounded_in_compact hexpanded.aestronglyMeasurable
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      (domain := Icc (-radius) radius ×ˢ (window ×ˢ window)) ?_
      (bound := (bound * leftBound * rightBound) ^ 2) ?_
    · intro point hp
      change term point.1 point.2.1 * star (term point.1 point.2.2) ≠ 0 at hp
      exact ⟨(htermSupport _ _ (left_ne_zero_of_mul hp)).1,
        (htermSupport _ _ (left_ne_zero_of_mul hp)).2,
        (htermSupport _ _ fun hz ↦ hp (by rw [hz, star_zero, mul_zero])).2⟩
    · intro point
      simp only [expanded, norm_mul, norm_star, pow_two]
      gcongr <;> exact htermNorm ..
  let output :=
    horizontalOscillation scale ratio numerator leftSlope rightSlope amplitude left right
  have hexpand (value : ℝ) : output value * star (output value) =
      ∫ pair : ℝ × ℝ, expanded (value, pair) ∂volume.prod volume := by
    change _ = ∫ pair, term value pair.1 * star (term value pair.2) ∂volume.prod volume
    rw [integral_prod_mul (term value) (fun coord ↦ star (term value coord))]
    congr 1
    exact integral_conj.symm
  have hnormInt : Integrable (fun value ↦ ‖output value‖ ^ (2 : ℕ)) := by
    refine hint.integral_prod_left.norm.congr (Filter.Eventually.of_forall fun value ↦ ?_)
    change ‖∫ pair : ℝ × ℝ, expanded (value, pair) ∂volume.prod volume‖ = ‖output value‖ ^ 2
    rw [← hexpand, norm_mul, norm_star, pow_two]
  have hshift := (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun coord shift : ℝ ↦ coord + shift) (measurable_fst.add measurable_snd)
    (Filter.Eventually.of_forall fun coord ↦
      (measurePreserving_add_left (volume : Measure ℝ) coord).map_eq)
  have hinputShift := (MeasurePreserving.id (volume : Measure ℝ)).prod hshift
  have hskew := (MeasurePreserving.id (volume.prod volume : Measure (ℝ × ℝ))).skew_product
    (g := fun (pair : ℝ × ℝ) (first : ℝ) ↦ first + ratio * pair.1)
    (measurable_snd.add (measurable_const.mul measurable_fst.fst))
    (Filter.Eventually.of_forall fun pair ↦
      (measurePreserving_add_right (volume : Measure ℝ) (ratio * pair.1)).map_eq)
  have houtputShift := Measure.measurePreserving_swap.comp
    (hskew.comp Measure.measurePreserving_swap)
  let uncurried (point : ℝ × ℝ × ℝ) :=
    expanded (point.2.2 + ratio * point.2.1, point.2.1, point.2.1 + point.1)
  have hflip : MeasurePreserving (fun point : ℝ × ℝ × ℝ ↦ (point.2.2, point.2.1, point.1))
      (volume.prod (volume.prod volume)) (volume.prod (volume.prod volume)) := by
    exact ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp
      (Measure.measurePreserving_swap.comp
        ((measurePreserving_prodAssoc volume volume volume).symm MeasurableEquiv.prodAssoc))
  have htransform := hinputShift.comp (houtputShift.comp hflip)
  have huncurried : Integrable uncurried (volume.prod (volume.prod volume)) :=
    htransform.integrable_comp_of_integrable hint
  have hformula (shift coord firstCoord : ℝ) : uncurried (shift, coord, firstCoord) =
      (right coord * star (right (coord + shift))) *
        (autocorrelationKernel scale ratio numerator leftSlope rightSlope amplitude shift
          (firstCoord, coord) * (left firstCoord * star (left (firstCoord - ratio * shift)))) := by
    have hfirst : first (firstCoord + ratio * coord) coord = firstCoord := by dsimp [first]; ring
    have hnext : first (firstCoord + ratio * coord) (coord + shift) =
        firstCoord - ratio * shift := by dsimp [first]; ring
    dsimp only [uncurried, expanded, term, gap, autocorrelationKernel]
    rw [hfirst, hnext]
    simp only [horizontalPhase_eq, Complex.star_def, map_mul, ← Complex.exp_conj,
      Complex.conj_ofReal, Complex.conj_I]
    have hphase (firstGap nextGap : ℝ) :
        ((2 * Real.pi * scale * numerator * (firstGap⁻¹ - nextGap⁻¹) : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * scale * numerator / firstGap : ℝ) : ℂ) * Complex.I +
            ((2 * Real.pi * scale * numerator / nextGap : ℝ) : ℂ) * (-Complex.I) := by
      simp only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_inv]
      ring
    rw [hphase, Complex.exp_add]
    ring
  calc
    _ = ‖∫ value, output value * star (output value)‖ₑ :=
      (enorm_integral_mul_star_self hnormInt).symm
    _ = ‖∫ point, expanded point ∂volume.prod (volume.prod volume)‖ₑ := by
      simp only [hexpand]
      congr 1
      exact integral_integral hint
    _ = ‖∫ point, uncurried point ∂volume.prod (volume.prod volume)‖ₑ := by
      congr 1
      have hmap := integral_map (μ := volume.prod (volume.prod volume)) (f := expanded)
        htransform.measurable.aemeasurable hexpanded.aestronglyMeasurable
      rw [htransform.map_eq] at hmap
      exact hmap
    _ = ‖∫ shift, ∫ coord, ∫ firstCoord, uncurried (shift, coord, firstCoord)‖ₑ := by
      rw [integral_prod _ huncurried]
      congr 1
      refine integral_congr_ae (huncurried.prod_right_ae.mono fun shift hshift ↦ ?_)
      exact integral_prod _ hshift
    _ ≤ _ := by
      simp_rw [hformula, integral_const_mul]
      exact enorm_integral_le_lintegral_enorm _

private theorem le_slice_bounds {extent bound leftBound kernelBound : ℝ}
    (hbound : 0 ≤ bound) (hleftBound : 0 ≤ leftBound)
    (hkernelBound : 0 ≤ kernelBound)
    {kernel : ℝ × ℝ → ℂ} (hkernel : Measurable kernel)
    (hksupport : Function.support kernel ⊆ Icc (-extent) extent ×ˢ Icc (-extent) extent)
    (hknorm : ∀ point, ‖kernel point‖ ≤ bound)
    {left right : ℝ → ℂ} (hleft : Measurable left) (hright : Measurable right)
    (hleftNorm : ∀ coord, ‖left coord‖ ≤ leftBound) (ratio shift : ℝ) {scaleParam : ℝ}
    (hmajorant : ∀ first second : ℝ,
      ‖∫ coord, kernel (first, coord) * star (kernel (second, coord))‖ ≤
        kernelBound / (1 + scaleParam * |first - second|) ^ 2) :
    let leftAuto (coord : ℝ) := left coord * star (left (coord - ratio * shift))
    let rightAuto (coord : ℝ) := right coord * star (right (coord + shift))
    let slice := ‖∫ coord, rightAuto coord * ∫ first, kernel (first, coord) * leftAuto first‖ₑ
    let weightMass := ∫⁻ coord : ℝ, ENNReal.ofReal ((1 + |coord|)⁻¹ ^ (2 : ℕ))
    (slice ≤ ENNReal.ofReal bound * (∫⁻ coord, ‖left coord‖ₑ ^ (2 : ℕ)) *
      (∫⁻ coord, ‖right coord‖ₑ ^ (2 : ℕ))) ∧
    (0 < scaleParam → slice ≤ (ENNReal.ofReal kernelBound * weightMass) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal scaleParam⁻¹ ^ (1 / 2 : ℝ) *
        (∫⁻ coord, ‖left coord‖ₑ ^ (2 : ℕ) * ‖left (coord - ratio * shift)‖ₑ ^ (2 : ℕ)) ^
          (1 / 2 : ℝ) *
        (∫⁻ coord, ‖right coord‖ₑ ^ (2 : ℕ) * ‖right (coord + shift)‖ₑ ^ (2 : ℕ)) ^
          (1 / 2 : ℝ)) := by
  dsimp only
  let leftAuto (coord : ℝ) := left coord * star (left (coord - ratio * shift))
  let rightAuto (coord : ℝ) := right coord * star (right (coord + shift))
  let applyKernel (coord : ℝ) := ∫ first, kernel (first, coord) * leftAuto first
  have hstar : Measurable (star : ℂ → ℂ) := Complex.conjCLE.continuous.measurable
  have hnstar (value : ℂ) : ‖star value‖ₑ = ‖value‖ₑ := by
    rw [← ofReal_norm, norm_star, ofReal_norm]
  have hleftShift : Measurable (fun coord ↦ left (coord - ratio * shift)) :=
    hleft.comp (measurable_id.sub measurable_const)
  have hrightShift : Measurable (fun coord ↦ right (coord + shift)) :=
    hright.comp (measurable_id.add measurable_const)
  have hleftAuto : Measurable leftAuto := hleft.mul (hstar.comp hleftShift)
  have hrightAuto : Measurable rightAuto := hright.mul (hstar.comp hrightShift)
  constructor
  · have hleftIntegral : (∫⁻ coord, ‖leftAuto coord‖ₑ) ≤ ∫⁻ coord, ‖left coord‖ₑ ^ (2 : ℕ) := by
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        hleft.enorm.aemeasurable hleftShift.enorm.aemeasurable
      have heq : (∫⁻ coord, ‖left (coord - ratio * shift)‖ₑ ^ (2 : ℝ)) =
          ∫⁻ coord, ‖left coord‖ₑ ^ (2 : ℝ) := by
        simpa only [sub_eq_add_neg] using
          lintegral_add_right_eq_self (fun coord ↦ ‖left coord‖ₑ ^ (2 : ℝ)) (-(ratio * shift))
      simp only [Pi.mul_apply, heq, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1/2 : ℝ)),
        ← pow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul] at hcs
      norm_num at hcs
      simpa only [leftAuto, enorm_mul, hnstar] using hcs
    have hrightIntegral : (∫⁻ coord, ‖rightAuto coord‖ₑ) ≤ ∫⁻ coord, ‖right coord‖ₑ ^ (2 : ℕ) := by
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        hright.enorm.aemeasurable hrightShift.enorm.aemeasurable
      have heq := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun coord ↦ ‖right coord‖ₑ ^ (2 : ℝ)) shift
      simp only [Pi.mul_apply, heq, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1/2 : ℝ)),
        ← pow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul] at hcs
      norm_num at hcs
      simpa only [rightAuto, enorm_mul, hnstar] using hcs
    have hpoint (coord : ℝ) : ‖applyKernel coord‖ₑ ≤
        ENNReal.ofReal bound * ∫⁻ first, ‖left first‖ₑ ^ (2 : ℕ) := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      calc
        _ ≤ ∫⁻ first, ENNReal.ofReal bound * ‖leftAuto first‖ₑ := by
          refine lintegral_mono fun first ↦ ?_
          rw [enorm_mul]
          exact mul_le_mul_left (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hknorm _)) _
        _ ≤ _ := by rw [lintegral_const_mul _ hleftAuto.enorm]; gcongr
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc
      _ ≤ ∫⁻ coord, (ENNReal.ofReal bound * ∫⁻ first, ‖left first‖ₑ ^ (2 : ℕ)) *
          ‖rightAuto coord‖ₑ := by
        apply lintegral_mono
        intro coord
        change ‖rightAuto coord * applyKernel coord‖ₑ ≤ _
        rw [enorm_mul, mul_comm]
        exact mul_le_mul_left (hpoint coord) _
      _ ≤ _ := by rw [lintegral_const_mul _ hrightAuto.enorm]; gcongr
  · intro hscaleParam
    let majorant (point : ℝ × ℝ) := ENNReal.ofReal kernelBound *
      ENNReal.ofReal ((1 + scaleParam * |point.1 - point.2|)⁻¹ ^ (2 : ℕ))
    let weightMass := ∫⁻ coord : ℝ, ENNReal.ofReal ((1 + |coord|)⁻¹ ^ (2 : ℕ))
    let mass := ENNReal.ofReal kernelBound * weightMass * ENNReal.ofReal scaleParam⁻¹
    have hweight (coord : ℝ) : Measurable (fun other : ℝ ↦
        ENNReal.ofReal ((1 + scaleParam * |coord - other|)⁻¹ ^ (2 : ℕ))) := by
      have habs : Measurable (fun other : ℝ ↦ |coord - other|) :=
        continuous_abs.measurable.comp (measurable_const.sub measurable_id)
      exact ((measurable_const.add (measurable_const.mul habs)).inv.pow_const 2).ennreal_ofReal
    have hrow (coord : ℝ) : (∫⁻ other, majorant (coord, other)) ≤ mass := by
      change (∫⁻ other, ENNReal.ofReal kernelBound *
        ENNReal.ofReal ((1 + scaleParam * |coord - other|)⁻¹ ^ (2 : ℕ))) ≤ _
      rw [lintegral_const_mul _ (hweight coord), lintegral_inverseSquareWeight_sub_mul hscaleParam]
      exact le_of_eq (by dsimp [mass, weightMass]; ac_rfl)
    have hcol (coord : ℝ) : (∫⁻ other, majorant (other, coord)) ≤ mass := by
      simpa only [majorant, abs_sub_comm] using hrow coord
    have hmajMeas : Measurable majorant := by
      have habs : Measurable (fun point : ℝ × ℝ ↦ |point.1 - point.2|) :=
        continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)
      exact measurable_const.mul
        ((measurable_const.add (measurable_const.mul habs)).inv.pow_const 2).ennreal_ofReal
    have hmaj (first second : ℝ) :
        ‖∫ coord, kernel (first, coord) * star (kernel (second, coord))‖ₑ ≤
          majorant (first, second) := by
      change _ ≤ ENNReal.ofReal kernelBound *
        ENNReal.ofReal ((1 + scaleParam * |first - second|)⁻¹ ^ (2 : ℕ))
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hkernelBound, inv_pow, ← div_eq_mul_inv]
      exact ENNReal.ofReal_le_ofReal (hmajorant first second)
    have hnodeBound (coord : ℝ) : ‖star (leftAuto coord)‖ ≤ leftBound ^ 2 := by
      simp only [leftAuto, norm_star, norm_mul, pow_two]
      gcongr <;> exact hleftNorm _
    have hschur := lintegral_sq_enorm_adjoint_le hbound (sq_nonneg leftBound) hkernel hksupport
      hknorm (hstar.comp hleftAuto) hnodeBound hmajMeas hrow hcol hmaj
    have hcomp (coord : ℝ) : (∫ first, star (kernel (first, coord)) * star (leftAuto first)) =
        star (applyKernel coord) := by
      simp_rw [← star_mul, mul_comm (leftAuto _)]
      exact integral_conj
    have hschur' : (∫⁻ coord, ‖applyKernel coord‖ₑ ^ (2 : ℕ)) ≤
        mass * ∫⁻ coord, ‖leftAuto coord‖ₑ ^ (2 : ℕ) := by
      change (∫⁻ coord, ‖∫ first, star (kernel (first, coord)) * star (leftAuto first)‖ₑ ^
        (2 : ℕ)) ≤ mass * ∫⁻ coord, ‖star (leftAuto coord)‖ₑ ^ (2 : ℕ) at hschur
      simpa only [hcomp, hnstar] using hschur
    have hmeas : AEStronglyMeasurable applyKernel volume :=
      ((hkernel.comp (measurable_snd.prodMk measurable_fst)).mul
        (hleftAuto.comp measurable_snd)).aestronglyMeasurable.integral_prod_right'
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      hrightAuto.enorm.aemeasurable hmeas.enorm
    simp only [Pi.mul_apply, ENNReal.rpow_two] at hcs
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    change (∫⁻ coord, ‖rightAuto coord * applyKernel coord‖ₑ) ≤ _
    simp only [enorm_mul]
    refine hcs.trans ?_
    calc
      _ ≤ (∫⁻ coord, ‖rightAuto coord‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) *
          (mass * ∫⁻ coord, ‖leftAuto coord‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
        gcongr
      _ = _ := by
        simp only [mass, weightMass, leftAuto, rightAuto, enorm_mul, hnstar, mul_pow,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        ac_rfl

private theorem aestronglyMeasurable_horizontalOscillation
    (scale ratio numerator leftSlope rightSlope : ℝ)
    {amplitude : ℝ × ℝ → ℂ} {left right : ℝ → ℂ}
    (hamplitude : Measurable amplitude) (hleft : Measurable left) (hright : Measurable right) :
    AEStronglyMeasurable
      (horizontalOscillation scale ratio numerator leftSlope rightSlope amplitude left right)
      volume := by
  let first (point : ℝ × ℝ) := point.1 - ratio * point.2
  have hfirst : Measurable first := measurable_fst.sub (measurable_const.mul measurable_snd)
  have hgapMeas : Measurable (fun point : ℝ × ℝ ↦
      rightSlope * point.2 - leftSlope * first point) :=
    (measurable_const.mul measurable_snd).sub (measurable_const.mul hfirst)
  have hnumerator : Measurable (fun _ : ℝ × ℝ ↦
      2 * (Real.pi : ℂ) * Complex.I * scale * numerator) := measurable_const
  have hmeas := (((Complex.continuous_exp.measurable.comp (hnumerator.div
    (Complex.continuous_ofReal.measurable.comp hgapMeas))).mul
      (hamplitude.comp (hfirst.prodMk measurable_snd))).mul
      (hleft.comp hfirst)).mul (hright.comp measurable_snd)
  exact hmeas.aestronglyMeasurable.integral_prod_right'

private theorem eLpNorm_horizontalOscillation_le_of_bounded
    (extent lowerSlope upperSlope lowerGap upperGap derivativeBound : ℝ)
    (hextent : 0 ≤ extent) (hslope : 0 < lowerSlope) (hslopeOrder : lowerSlope ≤ upperSlope)
    (hgap : 0 < lowerGap) (hgapOrder : lowerGap ≤ upperGap) (hbound : 0 ≤ derivativeBound) :
    ∃ constant : ℝ≥0∞, constant < ∞ ∧
      ∀ (amplitude : ℝ × ℝ → ℂ) (scale ratio numerator leftSlope rightSlope : ℝ),
        0 < scale → 0 < ratio →
        |leftSlope| ∈ Icc lowerSlope upperSlope → |rightSlope| ∈ Icc lowerSlope upperSlope →
        Function.support amplitude ⊆ {point | |point.1| ≤ extent ∧ |point.2| ≤ extent ∧
          rightSlope * point.2 - leftSlope * point.1 ∈ Icc lowerGap upperGap} →
        ContDiff ℝ 2 amplitude →
        (∀ order : ℕ, order ≤ 2 → ∀ point,
          ‖iteratedFDeriv ℝ order amplitude point‖ ≤ derivativeBound) →
        ∀ (left right : ℝ → ℂ), Measurable left → Measurable right →
          ∀ (leftBound rightBound : ℝ), 0 ≤ leftBound → 0 ≤ rightBound →
          (∀ coord, ‖left coord‖ ≤ leftBound) → (∀ coord, ‖right coord‖ ≤ rightBound) →
          let intensity := scale * ratio * |numerator * (rightSlope + ratio * leftSlope)|
          0 < intensity →
          eLpNorm (horizontalOscillation scale ratio numerator leftSlope rightSlope
            amplitude left right) 2 volume ≤ constant * ENNReal.ofReal (intensity ^ (-1 / 6 : ℝ)) *
              eLpNorm left 2 volume * eLpNorm right 2 volume := by
  obtain ⟨kernelBound, hkernelBound, hkernel⟩ := norm_integral_autocorrelationKernel_mul_star_le
    extent lowerSlope upperSlope lowerGap upperGap derivativeBound hextent hslope hslopeOrder hgap
    hgapOrder hbound
  let nearBound := ENNReal.ofReal (derivativeBound ^ (2 : ℕ))
  let weightMass := ∫⁻ coord : ℝ, ENNReal.ofReal ((1 + |coord|)⁻¹ ^ (2 : ℕ))
  let farBound := (ENNReal.ofReal kernelBound * weightMass) ^ (1 / 2 : ℝ)
  let factor := 2 * nearBound + farBound
  have hweightMass : weightMass < ∞ := by
    have h := integrable_inverseSquareWeight.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at h
    refine (lt_of_le_of_lt (lintegral_mono fun coord ↦ ?_) h)
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hfactor : factor < ∞ := by
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top,
        ENNReal.rpow_lt_top_of_nonneg (by norm_num)
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hweightMass).ne⟩
  refine ⟨factor ^ (1 / 2 : ℝ), ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfactor.ne, ?_⟩
  intro amplitude scale ratio numerator leftSlope rightSlope hscale hratio hleftSlope
    hrightSlope hsupport hdiff hAmp left right hleft hright leftBound rightBound hleftBound
    hrightBound hleftNorm hrightNorm intensity hIntensity
  let scaleParam := scale * |numerator * (rightSlope + ratio * leftSlope)|
  have hscaleParam : 0 < scaleParam := by
    have heq : scaleParam * ratio = intensity := by dsimp [scaleParam, intensity]; ring
    exact pos_of_mul_pos_left (heq.symm ▸ hIntensity) hratio.le
  have hparamEq : scaleParam * ratio = intensity := by dsimp [scaleParam, intensity]; ring
  let radius := intensity ^ (-1 / 3 : ℝ)
  have hradius : 0 < radius := Real.rpow_pos_of_pos hIntensity _
  have hbalance : scaleParam * ratio * radius ^ 3 = 1 := by
    rw [hparamEq]
    dsimp only [radius]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hIntensity.le,
      show (-1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num]
    rw [Real.rpow_neg_one, mul_inv_cancel₀ hIntensity.ne']
  have hAmpNorm (point : ℝ × ℝ) : ‖amplitude point‖ ≤ derivativeBound := by
    simpa only [norm_iteratedFDeriv_zero] using hAmp 0 (by norm_num) point
  have hbox : Function.support amplitude ⊆ Icc (-extent) extent ×ˢ Icc (-extent) extent :=
    fun _ hp ↦ ⟨abs_le.mp (hsupport hp).1, abs_le.mp (hsupport hp).2.1⟩
  let kernel := autocorrelationKernel scale ratio numerator leftSlope rightSlope amplitude
  let leftAuto (shift coord : ℝ) := left coord * star (left (coord - ratio * shift))
  let rightAuto (shift coord : ℝ) := right coord * star (right (coord + shift))
  let slice (shift : ℝ) := ‖∫ coord, rightAuto shift coord *
    ∫ first, kernel shift (first, coord) * leftAuto shift first‖ₑ
  have hkernelMeas (shift : ℝ) : Measurable (kernel shift) := by
    have hgapMeas : Measurable (fun point : ℝ × ℝ ↦ rightSlope * point.2 - leftSlope * point.1) :=
      (measurable_const.mul measurable_snd).sub (measurable_const.mul measurable_fst)
    have hshiftMeas : Measurable (fun point : ℝ × ℝ ↦
        (point.1 - ratio * shift, point.2 + shift)) :=
      (measurable_fst.sub measurable_const).prodMk (measurable_snd.add measurable_const)
    have hphase : Measurable (fun point : ℝ × ℝ ↦
        (2 * Real.pi * scale * numerator) * ((rightSlope * point.2 - leftSlope * point.1)⁻¹ -
          ((rightSlope * (point.2 + shift) - leftSlope * (point.1 - ratio * shift)))⁻¹)) :=
      measurable_const.mul (hgapMeas.inv.sub (hgapMeas.comp hshiftMeas).inv)
    exact (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hphase).mul_const _)).mul
        (hdiff.continuous.measurable.mul (Complex.conjCLE.continuous.measurable.comp
          (hdiff.continuous.measurable.comp hshiftMeas)))
  have hkernelBox (shift : ℝ) :
      Function.support (kernel shift) ⊆ Icc (-extent) extent ×ˢ Icc (-extent) extent := by
    intro point hp
    apply hbox
    intro hz
    exact hp (by simp [kernel, autocorrelationKernel, hz])
  have hkernelNorm (shift : ℝ) (point : ℝ × ℝ) : ‖kernel shift point‖ ≤ derivativeBound ^ 2 := by
    simp only [kernel, autocorrelationKernel, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_star, pow_two]
    exact mul_le_mul (hAmpNorm _) (hAmpNorm _) (norm_nonneg _) hbound
  have hslice (shift : ℝ) := le_slice_bounds (sq_nonneg derivativeBound) hleftBound
    hkernelBound (hkernelMeas shift) (hkernelBox shift) (hkernelNorm shift) hleft hright
    hleftNorm ratio shift (scaleParam := scaleParam * |shift|) (fun first second ↦ by
      have heq : scaleParam * |shift| * |first - second| =
          scale * |first - second| * |numerator * (rightSlope + ratio * leftSlope) * shift| := by
        dsimp only [scaleParam]
        simp only [abs_mul]
        ring
      rw [heq]
      exact hkernel amplitude scale ratio numerator leftSlope rightSlope hscale hleftSlope
        hrightSlope hsupport hdiff hAmp first second shift)
  have hsliceIntegral : (∫⁻ shift, slice shift) ≤ factor * ENNReal.ofReal radius *
      (∫⁻ coord, ‖left coord‖ₑ ^ (2 : ℕ)) * (∫⁻ coord, ‖right coord‖ₑ ^ (2 : ℕ)) := by
    apply lintegral_le_of_autocorrelation_split hratio hscaleParam hradius hbalance
      (hleft.enorm.pow_const 2) (hright.enorm.pow_const 2) (nearBound := nearBound)
      (farBound := farBound)
    · exact fun shift _ ↦ (hslice shift).1
    · intro shift hshift
      have hp : 0 < |shift| := by
        by_contra! hn
        exact hshift (abs_le.mp (hn.trans hradius.le))
      exact (hslice shift).2 (mul_pos hscaleParam hp)
  let output :=
    horizontalOscillation scale ratio numerator leftSlope rightSlope amplitude left right
  have houtputMeas : AEStronglyMeasurable output volume :=
    aestronglyMeasurable_horizontalOscillation scale ratio numerator leftSlope rightSlope
      hdiff.continuous.measurable hleft hright
  rw [eLpNorm_two_eq_lintegral_rpow houtputMeas,
    eLpNorm_two_eq_lintegral_rpow hleft.aestronglyMeasurable,
    eLpNorm_two_eq_lintegral_rpow hright.aestronglyMeasurable]
  simp only [ENNReal.rpow_two]
  refine (ENNReal.rpow_le_rpow ((enorm_horizontalOscillation_sq_lintegral_le hbound
    hleftBound hrightBound hdiff.continuous.measurable hbox hAmpNorm hleft hright hleftNorm
    hrightNorm scale ratio numerator leftSlope rightSlope).trans hsliceIntegral)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [ENNReal.ofReal_rpow_of_nonneg hradius.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  dsimp only [radius]
  rw [← Real.rpow_mul hIntensity.le]
  norm_num

private noncomputable def truncateInput (input : ℝ → ℂ) (index : ℕ) (coord : ℝ) : ℂ :=
  if max |coord| ‖input coord‖ ≤ index then input coord else 0

private theorem measurable_truncateInput {input : ℝ → ℂ} (hinput : Measurable input) (index : ℕ) :
    Measurable (truncateInput input index) :=
  hinput.ite (measurableSet_le (continuous_abs.measurable.max hinput.norm) measurable_const)
    measurable_const

private theorem norm_truncateInput_le (input : ℝ → ℂ) (index : ℕ) (coord : ℝ) :
    ‖truncateInput input index coord‖ ≤ index := by
  unfold truncateInput
  split_ifs with hcoord
  · exact (le_max_right _ _).trans hcoord
  · simpa only [norm_zero] using (Nat.cast_nonneg index : (0 : ℝ) ≤ index)

private theorem norm_truncateInput_le_norm (input : ℝ → ℂ) (index : ℕ) (coord : ℝ) :
    ‖truncateInput input index coord‖ ≤ ‖input coord‖ := by
  unfold truncateInput
  split_ifs <;> simp

private theorem eventually_truncateInput_eq (input : ℝ → ℂ) (coord : ℝ) :
    ∀ᶠ index : ℕ in Filter.atTop, truncateInput input index coord = input coord := by
  obtain ⟨threshold, hthreshold⟩ := exists_nat_ge (max |coord| ‖input coord‖)
  filter_upwards [Filter.eventually_ge_atTop threshold] with index hindex
  exact ite_eq_left (hthreshold.trans (by exact_mod_cast hindex))

private theorem map_volume_sub_mul {ratio : ℝ} (hratio : ratio ≠ 0) (output : ℝ) :
    Measure.map (fun coord : ℝ ↦ output - ratio * coord) volume =
      ENNReal.ofReal |ratio⁻¹| • volume := by
  have hsub := Measure.measurePreserving_sub_left (volume : Measure ℝ) output
  change Measure.map ((output - ·) ∘ (ratio • ·)) volume = _
  have hmul : Measurable (ratio • · : ℝ → ℝ) := measurable_const.mul measurable_id
  rw [← Measure.map_map hsub.measurable hmul, Measure.map_addHaar_smul volume hratio,
    Module.finrank_self, pow_one,
    Measure.map_smul, hsub.map_eq]

private theorem horizontalOscillation_congr {left right left' right' : ℝ → ℂ}
    (hleft : left =ᵐ[volume] left') (hright : right =ᵐ[volume] right')
    {scale ratio numerator leftSlope rightSlope : ℝ} (hratio : ratio ≠ 0)
    (amplitude : ℝ × ℝ → ℂ) :
    horizontalOscillation scale ratio numerator leftSlope rightSlope amplitude left right =
      horizontalOscillation scale ratio numerator leftSlope rightSlope amplitude left' right' := by
  funext output
  have hpres : Measure.QuasiMeasurePreserving (fun coord : ℝ ↦ output - ratio * coord)
      volume volume :=
    ((Measure.measurePreserving_sub_left (volume : Measure ℝ) output).quasiMeasurePreserving).comp
      (Measure.quasiMeasurePreserving_smul volume hratio)
  apply integral_congr_ae
  filter_upwards [hpres.ae_eq_comp hleft, hright] with coord hl hr
  change left (output - ratio * coord) = left' (output - ratio * coord) at hl
  dsimp only
  rw [hl, hr]

private theorem tendsto_horizontalOscillation_truncateInput
    {amplitude : ℝ × ℝ → ℂ} (hAmp : Measurable amplitude) {bound : ℝ}
    (hbound : ∀ point, ‖amplitude point‖ ≤ bound)
    {left right : ℝ → ℂ} (hleft : Measurable left) (hright : Measurable right)
    (hleftLp : MemLp left 2 volume) (hrightLp : MemLp right 2 volume)
    {scale ratio numerator leftSlope rightSlope : ℝ} (hratio : ratio ≠ 0) (output : ℝ) :
    Filter.Tendsto (fun index : ℕ ↦ horizontalOscillation scale ratio numerator leftSlope rightSlope
      amplitude (truncateInput left index) (truncateInput right index) output) Filter.atTop
      (𝓝 (horizontalOscillation scale ratio numerator leftSlope rightSlope amplitude
        left right output)) := by
  let first (coord : ℝ) := output - ratio * coord
  let symbol (coord : ℝ) := Complex.exp (2 * Real.pi * Complex.I * scale * numerator /
    ((rightSlope * coord - leftSlope * first coord : ℝ) : ℂ)) * amplitude (first coord, coord)
  have hfirst : Measurable first := measurable_const.sub (measurable_const.mul measurable_id)
  have hsymbol : Measurable symbol := by
    have hgap : Measurable (fun coord : ℝ ↦ rightSlope * coord - leftSlope * first coord) :=
      (measurable_const.mul measurable_id).sub (measurable_const.mul hfirst)
    exact (Complex.continuous_exp.measurable.comp (measurable_const.div
      (Complex.continuous_ofReal.measurable.comp hgap))).mul
        (hAmp.comp (hfirst.prodMk measurable_id))
  have hmap : MemLp left 2 (Measure.map first volume) := by
    rw [map_volume_sub_mul hratio output]
    exact hleftLp.smul_measure ENNReal.ofReal_ne_top
  have hfirstLp : MemLp (left ∘ first) 2 volume := hmap.comp_of_map hfirst.aemeasurable
  let majorant (coord : ℝ) := bound * (‖left (first coord)‖ * ‖right coord‖)
  have hmajorant : Integrable majorant :=
    (hfirstLp.norm.integrable_mul hrightLp.norm).const_mul bound
  have hboundNonneg : 0 ≤ bound := (norm_nonneg (amplitude (0, 0))).trans (hbound _)
  refine tendsto_integral_of_dominated_convergence majorant (fun index ↦ ?_)
    hmajorant (fun index ↦ Filter.Eventually.of_forall fun coord ↦ ?_)
    (Filter.Eventually.of_forall fun coord ↦ ?_)
  · exact ((hsymbol.mul ((measurable_truncateInput hleft index).comp hfirst)).mul
      (measurable_truncateInput hright index)).aestronglyMeasurable
  · have hphase := enorm_horizontalPhase scale numerator
      (rightSlope * coord - leftSlope * first coord)
    have hphaseNorm := congrArg ENNReal.toReal hphase
    simp only [toReal_enorm, ENNReal.toReal_one] at hphaseNorm
    change ‖symbol coord * truncateInput left index (first coord) *
      truncateInput right index coord‖ ≤ majorant coord
    simp only [symbol, majorant, norm_mul, hphaseNorm, one_mul, ← mul_assoc]
    gcongr
    · exact hbound _
    · exact norm_truncateInput_le_norm left index _
    · exact norm_truncateInput_le_norm right index _
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_truncateInput_eq left (first coord),
      eventually_truncateInput_eq right coord] with index hl hr
    change symbol coord * left (first coord) * right coord =
      symbol coord * truncateInput left index (first coord) * truncateInput right index coord
    rw [hl, hr]

theorem eLpNorm_horizontalOscillation_le
    (extent lowerSlope upperSlope lowerGap upperGap derivativeBound : ℝ)
    (hslope : 0 < lowerSlope) (hgap : 0 < lowerGap) :
    ∃ constant : ℝ≥0∞, constant < ∞ ∧
      ∀ (amplitude : ℝ × ℝ → ℂ) (scale ratio numerator leftSlope rightSlope : ℝ),
        0 < scale → 0 < ratio → ratio ≤ 1 →
        |leftSlope| ∈ Icc lowerSlope upperSlope → |rightSlope| ∈ Icc lowerSlope upperSlope →
        Function.support amplitude ⊆ {point | |point.1| ≤ extent ∧ |point.2| ≤ extent ∧
          rightSlope * point.2 - leftSlope * point.1 ∈ Icc lowerGap upperGap} →
        ContDiff ℝ 2 amplitude →
        (∀ order : ℕ, order ≤ 2 → ∀ point,
          ‖iteratedFDeriv ℝ order amplitude point‖ ≤ derivativeBound) →
        ∀ (left right : ℝ → ℂ), MemLp left 2 volume → MemLp right 2 volume →
          let intensity := scale * ratio * |numerator * (rightSlope + ratio * leftSlope)|
          eLpNorm (horizontalOscillation scale ratio numerator leftSlope rightSlope
            amplitude left right) 2 volume ≤
            constant * ENNReal.ofReal (if intensity = 0 then 1 else
              min 1 (intensity ^ (-1 / 6 : ℝ))) *
                eLpNorm left 2 volume * eLpNorm right 2 volume := by
  obtain ⟨base, hbase, hsmall⟩ :=
    eLpNorm_horizontalOscillation_le_of_intensity_le_one extent (derivativeBound := derivativeBound)
  obtain ⟨decay, hdecay, hlarge⟩ := eLpNorm_horizontalOscillation_le_of_bounded
    (max extent 0) lowerSlope (max lowerSlope upperSlope) lowerGap (max lowerGap upperGap)
    (max derivativeBound 0) (le_max_right _ _) hslope (le_max_left _ _) hgap (le_max_left _ _)
    (le_max_right _ _)
  refine ⟨max base decay, max_lt hbase hdecay, ?_⟩
  intro amplitude scale ratio numerator leftSlope rightSlope hscale hratio _ hleftSlope
    hrightSlope hsupp hdiff hAmp left right hleft hright intensity
  have hAmpNorm (point : ℝ × ℝ) : ‖amplitude point‖ ≤ derivativeBound := by
    simpa only [norm_iteratedFDeriv_zero] using hAmp 0 (by norm_num) point
  have hsupport : Function.support amplitude ⊆ {point | |point.2| ≤ extent} :=
    fun _ hp ↦ (hsupp hp).2.1
  by_cases hIntensity : intensity ≤ 1
  · refine (hsmall amplitude scale ratio numerator leftSlope rightSlope hscale.le hratio.le
      hsupport hdiff.continuous.measurable hAmpNorm left right hleft hright hIntensity).trans ?_
    gcongr
    exact le_max_left _ _
  · have hpos : 0 < intensity := lt_trans zero_lt_one (lt_of_not_ge hIntensity)
    have hgain : min 1 (intensity ^ (-1 / 6 : ℝ)) = intensity ^ (-1 / 6 : ℝ) :=
      min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt (lt_of_not_ge hIntensity))
        (by norm_num))
    rw [ite_eq_right hpos.ne', hgain]
    let left' := hleft.aestronglyMeasurable.mk left
    let right' := hright.aestronglyMeasurable.mk right
    have hleftEq : left =ᵐ[volume] left' := hleft.aestronglyMeasurable.ae_eq_mk
    have hrightEq : right =ᵐ[volume] right' := hright.aestronglyMeasurable.ae_eq_mk
    have hleftMeas : Measurable left' := hleft.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hrightMeas : Measurable right' :=
      hright.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    rw [horizontalOscillation_congr hleftEq hrightEq hratio.ne' amplitude,
      eLpNorm_congr_ae hleftEq, eLpNorm_congr_ae hrightEq]
    have hleftLp : MemLp left' 2 volume := (memLp_congr_ae hleftEq).mp hleft
    have hrightLp : MemLp right' 2 volume := (memLp_congr_ae hrightEq).mp hright
    let output := horizontalOscillation scale ratio numerator leftSlope rightSlope amplitude
      left' right'
    let approx (index : ℕ) := horizontalOscillation scale ratio numerator leftSlope rightSlope
      amplitude (truncateInput left' index) (truncateInput right' index)
    let target := max base decay * ENNReal.ofReal (intensity ^ (-1 / 6 : ℝ)) *
      eLpNorm left' 2 volume * eLpNorm right' 2 volume
    have happrox (index : ℕ) : eLpNorm (approx index) 2 volume ≤ target := by
      refine (hlarge amplitude scale ratio numerator leftSlope rightSlope hscale hratio
        ⟨hleftSlope.1, hleftSlope.2.trans (le_max_right _ _)⟩
        ⟨hrightSlope.1, hrightSlope.2.trans (le_max_right _ _)⟩
        (fun _ hp ↦ ⟨(hsupp hp).1.trans (le_max_left _ _),
          (hsupp hp).2.1.trans (le_max_left _ _), (hsupp hp).2.2.1,
          (hsupp hp).2.2.2.trans (le_max_right _ _)⟩)
        hdiff (fun order ho point ↦ (hAmp order ho point).trans (le_max_left _ _))
        _ _ (measurable_truncateInput hleftMeas _) (measurable_truncateInput hrightMeas _)
        index index (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (norm_truncateInput_le _ _) (norm_truncateInput_le _ _) hpos).trans ?_
      dsimp only [target]
      gcongr
      · exact le_max_right _ _
      · exact eLpNorm_mono (norm_truncateInput_le_norm _ _)
      · exact eLpNorm_mono (norm_truncateInput_le_norm _ _)
    exact Lp.eLpNorm_le_of_ae_tendsto (g := output) (Filter.Eventually.of_forall happrox)
      (fun index ↦ aestronglyMeasurable_horizontalOscillation scale ratio numerator
        leftSlope rightSlope hdiff.continuous.measurable
        (measurable_truncateInput hleftMeas index) (measurable_truncateInput hrightMeas index))
      (Filter.Eventually.of_forall fun outputCoord ↦
        tendsto_horizontalOscillation_truncateInput hdiff.continuous.measurable hAmpNorm
          hleftMeas hrightMeas hleftLp hrightLp hratio.ne' outputCoord)

end Erdos352
