/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

public section

open Set

namespace Erdos352

theorem integral_cexp_mul_eq_neg_integral_cexp_mul_of_hasDerivAt {lower upper : ℝ}
    (hinterval : lower ≤ upper) {phase speed inverse inverseDeriv amplitude amplitudeDeriv : ℝ → ℂ}
    (hphase : ∀ point ∈ Icc lower upper, HasDerivAt phase (speed point) point)
    (hinverse : ∀ point ∈ Icc lower upper, HasDerivAt inverse (inverseDeriv point) point)
    (hamplitude : ∀ point ∈ Icc lower upper, HasDerivAt amplitude (amplitudeDeriv point) point)
    (hspeed : ContinuousOn speed (Icc lower upper))
    (hinverseDeriv : ContinuousOn inverseDeriv (Icc lower upper))
    (hamplitudeDeriv : ContinuousOn amplitudeDeriv (Icc lower upper))
    (hproduct : ∀ point ∈ Icc lower upper, inverse point * speed point = 1)
    (hlower : amplitude lower = 0) (hupper : amplitude upper = 0) :
    (∫ point in lower..upper, Complex.exp (phase point) * amplitude point) =
      -(∫ point in lower..upper, Complex.exp (phase point) *
        (amplitudeDeriv point * inverse point + amplitude point * inverseDeriv point)) := by
  have hExp point (hpoint : point ∈ Icc lower upper) := (hphase point hpoint).cexp
  have hcontExp : ContinuousOn (fun point ↦ Complex.exp (phase point)) (Icc lower upper) :=
    fun point hpoint ↦ (hExp point hpoint).continuousAt.continuousWithinAt
  have hcontAmplitude : ContinuousOn amplitude (Icc lower upper) :=
    fun point hpoint ↦ (hamplitude point hpoint).continuousAt.continuousWithinAt
  have hcontInverse : ContinuousOn inverse (Icc lower upper) :=
    fun point hpoint ↦ (hinverse point hpoint).continuousAt.continuousWithinAt
  have hcontDeriv := (hamplitudeDeriv.mul hcontInverse).add (hcontAmplitude.mul hinverseDeriv)
  have hcontExpDeriv := hcontExp.mul hspeed
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivWithinAt
    (u := fun point ↦ amplitude point * inverse point)
    (u' := fun point ↦ amplitudeDeriv point * inverse point + amplitude point * inverseDeriv point)
    (v := fun point ↦ Complex.exp (phase point))
    (v' := fun point ↦ Complex.exp (phase point) * speed point)
    (a := lower) (b := upper)
    (by
      rw [uIcc_of_le hinterval]
      exact fun point hpoint ↦
        ((hamplitude point hpoint).mul (hinverse point hpoint)).hasDerivWithinAt)
    (by
      rw [uIcc_of_le hinterval]
      exact fun point hpoint ↦ (hExp point hpoint).hasDerivWithinAt)
    (hcontDeriv.intervalIntegrable_of_Icc hinterval)
    (hcontExpDeriv.intervalIntegrable_of_Icc hinterval)
  have hsplit := intervalIntegral.integral_add
      (μ := MeasureTheory.volume)
      (f := fun point ↦ (amplitudeDeriv point * inverse point +
        amplitude point * inverseDeriv point) * Complex.exp (phase point))
      (g := fun point ↦ amplitude point * inverse point * (Complex.exp (phase point) * speed point))
      ((hcontDeriv.mul hcontExp).intervalIntegrable_of_Icc hinterval)
      (((hcontAmplitude.mul hcontInverse).mul hcontExpDeriv).intervalIntegrable_of_Icc hinterval)
  rw [hlower, hupper, zero_mul, zero_mul, zero_mul, zero_mul, sub_zero, hsplit] at hparts
  have hreorder :
      (∫ point in lower..upper, amplitude point * inverse point *
        (Complex.exp (phase point) * speed point)) =
        ∫ point in lower..upper, Complex.exp (phase point) * amplitude point := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hinterval]
    intro point hpoint
    calc
      _ = Complex.exp (phase point) * amplitude point * (inverse point * speed point) := by ring
      _ = _ := by rw [hproduct point hpoint, mul_one]
  simp_rw [mul_comm (_ + _) (Complex.exp _)] at hparts
  rw [hreorder] at hparts
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

theorem norm_intervalIntegral_cexp_mul_le_of_deriv_inv {lower upper : ℝ}
    (hinterval : lower ≤ upper)
    {phase speed inverse inverseDeriv inverseSecondDeriv amplitude amplitudeDeriv
      amplitudeSecondDeriv : ℝ → ℂ}
    (hphase : ∀ point ∈ Icc lower upper, HasDerivAt phase (speed point) point)
    (hspeed : ContinuousOn speed (Icc lower upper))
    (hinverse : ∀ point ∈ Icc lower upper, HasDerivAt inverse (inverseDeriv point) point)
    (hinverseDeriv : ∀ point ∈ Icc lower upper,
      HasDerivAt inverseDeriv (inverseSecondDeriv point) point)
    (hamplitude : ∀ point ∈ Icc lower upper, HasDerivAt amplitude (amplitudeDeriv point) point)
    (hamplitudeDeriv : ∀ point ∈ Icc lower upper,
      HasDerivAt amplitudeDeriv (amplitudeSecondDeriv point) point)
    (hinverseSecondDeriv : ContinuousOn inverseSecondDeriv (Icc lower upper))
    (hamplitudeSecondDeriv : ContinuousOn amplitudeSecondDeriv (Icc lower upper))
    (hproduct : ∀ point ∈ Icc lower upper, inverse point * speed point = 1)
    (hphaseBound : ∀ point ∈ Icc lower upper, ‖Complex.exp (phase point)‖ ≤ 1)
    (hlower : amplitude lower = 0) (hupper : amplitude upper = 0)
    (hlowerDeriv : amplitudeDeriv lower = 0) (hupperDeriv : amplitudeDeriv upper = 0)
    {inverseBound inverseDerivBound inverseSecondDerivBound amplitudeBound amplitudeDerivBound
      amplitudeSecondDerivBound : ℝ}
    (hinverseBound : ∀ point ∈ Icc lower upper, ‖inverse point‖ ≤ inverseBound)
    (hinverseDerivBound : ∀ point ∈ Icc lower upper, ‖inverseDeriv point‖ ≤ inverseDerivBound)
    (hinverseSecondDerivBound : ∀ point ∈ Icc lower upper,
      ‖inverseSecondDeriv point‖ ≤ inverseSecondDerivBound)
    (hamplitudeBound : ∀ point ∈ Icc lower upper, ‖amplitude point‖ ≤ amplitudeBound)
    (hamplitudeDerivBound : ∀ point ∈ Icc lower upper, ‖amplitudeDeriv point‖ ≤ amplitudeDerivBound)
    (hamplitudeSecondDerivBound : ∀ point ∈ Icc lower upper,
      ‖amplitudeSecondDeriv point‖ ≤ amplitudeSecondDerivBound) :
    ‖∫ point in lower..upper, Complex.exp (phase point) * amplitude point‖ ≤
      (amplitudeSecondDerivBound * inverseBound ^ 2 +
        3 * amplitudeDerivBound * inverseBound * inverseDerivBound +
        amplitudeBound * (inverseBound * inverseSecondDerivBound + inverseDerivBound ^ 2)) *
        (upper - lower) := by
  let transformed point :=
    amplitudeDeriv point * inverse point + amplitude point * inverseDeriv point
  let transformedDeriv point :=
    amplitudeSecondDeriv point * inverse point + 2 * amplitudeDeriv point * inverseDeriv point +
      amplitude point * inverseSecondDeriv point
  have htransformed point (hpoint : point ∈ Icc lower upper) :
      HasDerivAt transformed (transformedDeriv point) point := by
    refine (((hamplitudeDeriv point hpoint).mul (hinverse point hpoint)).add
      ((hamplitude point hpoint).mul (hinverseDeriv point hpoint))).congr_deriv ?_
    simp [transformedDeriv] <;> ring
  have hcontAmplitude : ContinuousOn amplitude (Icc lower upper) :=
    fun point hpoint ↦ (hamplitude point hpoint).continuousAt.continuousWithinAt
  have hcontAmplitudeDeriv : ContinuousOn amplitudeDeriv (Icc lower upper) :=
    fun point hpoint ↦ (hamplitudeDeriv point hpoint).continuousAt.continuousWithinAt
  have hcontInverse : ContinuousOn inverse (Icc lower upper) :=
    fun point hpoint ↦ (hinverse point hpoint).continuousAt.continuousWithinAt
  have hcontInverseDeriv : ContinuousOn inverseDeriv (Icc lower upper) :=
    fun point hpoint ↦ (hinverseDeriv point hpoint).continuousAt.continuousWithinAt
  have hcontTransformedDeriv : ContinuousOn transformedDeriv (Icc lower upper) :=
    ((hamplitudeSecondDeriv.mul hcontInverse).add
      ((continuousOn_const.mul hcontAmplitudeDeriv).mul hcontInverseDeriv)).add
      (hcontAmplitude.mul hinverseSecondDeriv)
  have htransformedLower : transformed lower = 0 := by
    simp [transformed, hlower, hlowerDeriv]
  have htransformedUpper : transformed upper = 0 := by
    simp [transformed, hupper, hupperDeriv]
  rw [integral_cexp_mul_eq_neg_integral_cexp_mul_of_hasDerivAt hinterval hphase hinverse hamplitude
    hspeed hcontInverseDeriv hcontAmplitudeDeriv hproduct hlower hupper]
  change ‖-(∫ point in lower..upper, Complex.exp (phase point) * transformed point)‖ ≤ _
  rw [norm_neg, integral_cexp_mul_eq_neg_integral_cexp_mul_of_hasDerivAt hinterval hphase hinverse
    htransformed hspeed hcontInverseDeriv hcontTransformedDeriv hproduct htransformedLower
    htransformedUpper, norm_neg, ← abs_of_nonneg (sub_nonneg.mpr hinterval)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro point hpoint
  have hpoint' : point ∈ Icc lower upper := by
    rw [uIoc_of_le hinterval] at hpoint
    exact Ioc_subset_Icc_self hpoint
  calc
    _ ≤ ‖transformedDeriv point * inverse point + transformed point * inverseDeriv point‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hphaseBound point hpoint')
    _ = ‖amplitudeSecondDeriv point * inverse point ^ 2 +
        3 * amplitudeDeriv point * inverse point * inverseDeriv point +
        amplitude point * (inverse point * inverseSecondDeriv point + inverseDeriv point ^ 2)‖ := by
      congr 1
      dsimp only [transformed, transformedDeriv]
      ring
    _ ≤ ‖amplitudeSecondDeriv point‖ * ‖inverse point‖ ^ 2 +
        3 * ‖amplitudeDeriv point‖ * ‖inverse point‖ * ‖inverseDeriv point‖ +
        ‖amplitude point‖ *
          (‖inverse point‖ * ‖inverseSecondDeriv point‖ + ‖inverseDeriv point‖ ^ 2) := by
      let first := amplitudeSecondDeriv point * inverse point ^ (2 : ℕ)
      let second := 3 * amplitudeDeriv point * inverse point * inverseDeriv point
      let third := inverse point * inverseSecondDeriv point + inverseDeriv point ^ (2 : ℕ)
      have hthird : ‖third‖ ≤
          ‖inverse point‖ * ‖inverseSecondDeriv point‖ + ‖inverseDeriv point‖ ^ 2 := by
        simpa only [third, norm_mul, Complex.norm_pow] using
          norm_add_le (inverse point * inverseSecondDeriv point) (inverseDeriv point ^ (2 : ℕ))
      have hbound := (norm_add_le (first + second) (amplitude point * third)).trans
        (add_le_add (norm_add_le first second)
          (by
            simpa only [norm_mul] using
              mul_le_mul_of_nonneg_left hthird (norm_nonneg (amplitude point))))
      simpa only [first, second, third, norm_mul, Complex.norm_pow, Complex.norm_ofNat] using hbound
    _ ≤ _ := by
      have hInv := hinverseBound point hpoint'
      have hInvDeriv := hinverseDerivBound point hpoint'
      have hInvSecondDeriv := hinverseSecondDerivBound point hpoint'
      have hAmp := hamplitudeBound point hpoint'
      have hAmpDeriv := hamplitudeDerivBound point hpoint'
      have hAmpSecondDeriv := hamplitudeSecondDerivBound point hpoint'
      have hInvNonneg := (norm_nonneg _).trans hInv
      have hInvDerivNonneg := (norm_nonneg _).trans hInvDeriv
      have hInvSecondDerivNonneg := (norm_nonneg _).trans hInvSecondDeriv
      have hAmpNonneg := (norm_nonneg _).trans hAmp
      have hAmpDerivNonneg := (norm_nonneg _).trans hAmpDeriv
      have hAmpSecondDerivNonneg := (norm_nonneg _).trans hAmpSecondDeriv
      gcongr

theorem norm_intervalIntegral_cexp_mul_le_of_speed_lower_bound {lower upper : ℝ}
    (hinterval : lower ≤ upper)
    {phase speed speedDeriv speedSecondDeriv amplitude amplitudeDeriv
      amplitudeSecondDeriv : ℝ → ℂ}
    (hphase : ∀ point ∈ Icc lower upper, HasDerivAt phase (speed point) point)
    (hspeed : ∀ point ∈ Icc lower upper, HasDerivAt speed (speedDeriv point) point)
    (hspeedDeriv : ∀ point ∈ Icc lower upper,
      HasDerivAt speedDeriv (speedSecondDeriv point) point)
    (hamplitude : ∀ point ∈ Icc lower upper, HasDerivAt amplitude (amplitudeDeriv point) point)
    (hamplitudeDeriv : ∀ point ∈ Icc lower upper,
      HasDerivAt amplitudeDeriv (amplitudeSecondDeriv point) point)
    (hspeedSecondDeriv : ContinuousOn speedSecondDeriv (Icc lower upper))
    (hamplitudeSecondDeriv : ContinuousOn amplitudeSecondDeriv (Icc lower upper))
    (hphaseBound : ∀ point ∈ Icc lower upper, ‖Complex.exp (phase point)‖ ≤ 1)
    (hlower : amplitude lower = 0) (hupper : amplitude upper = 0)
    (hlowerDeriv : amplitudeDeriv lower = 0) (hupperDeriv : amplitudeDeriv upper = 0)
    {speedLower speedDerivBound speedSecondDerivBound amplitudeBound amplitudeDerivBound
      amplitudeSecondDerivBound : ℝ}
    (hspeedLowerPos : 0 < speedLower)
    (hspeedLower : ∀ point ∈ Icc lower upper, speedLower ≤ ‖speed point‖)
    (hspeedDerivBound : ∀ point ∈ Icc lower upper, ‖speedDeriv point‖ ≤ speedDerivBound)
    (hspeedSecondDerivBound : ∀ point ∈ Icc lower upper,
      ‖speedSecondDeriv point‖ ≤ speedSecondDerivBound)
    (hamplitudeBound : ∀ point ∈ Icc lower upper, ‖amplitude point‖ ≤ amplitudeBound)
    (hamplitudeDerivBound : ∀ point ∈ Icc lower upper, ‖amplitudeDeriv point‖ ≤ amplitudeDerivBound)
    (hamplitudeSecondDerivBound : ∀ point ∈ Icc lower upper,
      ‖amplitudeSecondDeriv point‖ ≤ amplitudeSecondDerivBound) :
    ‖∫ point in lower..upper, Complex.exp (phase point) * amplitude point‖ ≤
      (amplitudeSecondDerivBound * speedLower⁻¹ ^ 2 +
        3 * amplitudeDerivBound * speedDerivBound * speedLower⁻¹ ^ 3 +
        amplitudeBound * (speedSecondDerivBound * speedLower⁻¹ ^ 3 +
          3 * speedDerivBound ^ 2 * speedLower⁻¹ ^ 4)) * (upper - lower) := by
  let inverse point := (speed point)⁻¹
  let inverseDeriv point := -(speedDeriv point) * inverse point ^ (2 : ℕ)
  let inverseSecondDeriv point := -(speedSecondDeriv point) * inverse point ^ (2 : ℕ) +
    2 * speedDeriv point ^ (2 : ℕ) * inverse point ^ (3 : ℕ)
  have hspeedNz point (hpoint : point ∈ Icc lower upper) : speed point ≠ 0 :=
    norm_pos_iff.mp (hspeedLowerPos.trans_le (hspeedLower point hpoint))
  have hinverse point (hpoint : point ∈ Icc lower upper) :
      HasDerivAt inverse (inverseDeriv point) point := by
    simpa only [inverse, inverseDeriv, div_eq_mul_inv, inv_pow] using
      (hspeed point hpoint).fun_inv (hspeedNz point hpoint)
  have hinverseDeriv point (hpoint : point ∈ Icc lower upper) :
      HasDerivAt inverseDeriv (inverseSecondDeriv point) point := by
    refine ((hspeedDeriv point hpoint).fun_neg.mul
      ((hinverse point hpoint).fun_pow 2)).congr_deriv ?_
    simp [inverseDeriv, inverseSecondDeriv] <;> ring
  have hcontInverse : ContinuousOn inverse (Icc lower upper) :=
    fun point hpoint ↦ (hinverse point hpoint).continuousAt.continuousWithinAt
  have hcontSpeed : ContinuousOn speed (Icc lower upper) :=
    fun point hpoint ↦ (hspeed point hpoint).continuousAt.continuousWithinAt
  have hcontSpeedDeriv : ContinuousOn speedDeriv (Icc lower upper) :=
    fun point hpoint ↦ (hspeedDeriv point hpoint).continuousAt.continuousWithinAt
  have hcontInverseSecondDeriv : ContinuousOn inverseSecondDeriv (Icc lower upper) :=
    (hspeedSecondDeriv.neg.mul (hcontInverse.pow 2)).add
      ((continuousOn_const.mul (hcontSpeedDeriv.pow 2)).mul (hcontInverse.pow 3))
  have hproduct point (hpoint : point ∈ Icc lower upper) : inverse point * speed point = 1 :=
    inv_mul_cancel₀ (hspeedNz point hpoint)
  have hInvBound point (hpoint : point ∈ Icc lower upper) :
      ‖inverse point‖ ≤ speedLower⁻¹ := by
    rw [show inverse point = (speed point)⁻¹ from rfl, norm_inv]
    exact inv_anti₀ hspeedLowerPos (hspeedLower point hpoint)
  have hInvDerivBound point (hpoint : point ∈ Icc lower upper) :
      ‖inverseDeriv point‖ ≤ speedDerivBound * speedLower⁻¹ ^ 2 := by
    have hSpeedBound := hspeedDerivBound point hpoint
    have hSpeedNonneg := (norm_nonneg _).trans hSpeedBound
    have hInvBoundAt := hInvBound point hpoint
    dsimp only [inverseDeriv]
    rw [norm_mul, norm_neg, Complex.norm_pow]
    gcongr
  have hInvSecondDerivBound point (hpoint : point ∈ Icc lower upper) :
      ‖inverseSecondDeriv point‖ ≤ speedSecondDerivBound * speedLower⁻¹ ^ 2 +
        2 * speedDerivBound ^ 2 * speedLower⁻¹ ^ 3 := by
    have hSpeedBound := hspeedDerivBound point hpoint
    have hSpeedNonneg := (norm_nonneg _).trans hSpeedBound
    have hSpeedSecondBound := hspeedSecondDerivBound point hpoint
    have hSpeedSecondNonneg := (norm_nonneg _).trans hSpeedSecondBound
    have hInvBoundAt := hInvBound point hpoint
    dsimp only [inverseSecondDeriv]
    apply (norm_add_le _ _).trans
    simp only [norm_mul, norm_neg, Complex.norm_pow, Complex.norm_ofNat]
    gcongr
  convert norm_intervalIntegral_cexp_mul_le_of_deriv_inv hinterval hphase hcontSpeed hinverse
    hinverseDeriv hamplitude hamplitudeDeriv hcontInverseSecondDeriv hamplitudeSecondDeriv
    hproduct hphaseBound hlower hupper hlowerDeriv hupperDeriv hInvBound hInvDerivBound
    hInvSecondDerivBound hamplitudeBound hamplitudeDerivBound hamplitudeSecondDerivBound using 1
  ring

end Erdos352
