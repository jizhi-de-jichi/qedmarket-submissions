/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Erdos352.Analysis.Fourier.NonstationaryPhaseIterated
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

public section

open Set

namespace Erdos352

theorem norm_intervalIntegral_cexp_mul_le_of_speed_lower_bound_third {lower upper : ℝ}
    (hinterval : lower ≤ upper)
    {phase speed speedDeriv speedSecondDeriv speedThirdDeriv amplitude amplitudeDeriv
      amplitudeSecondDeriv amplitudeThirdDeriv : ℝ → ℂ}
    (hphase : ∀ point ∈ Icc lower upper, HasDerivAt phase (speed point) point)
    (hspeed : ∀ point ∈ Icc lower upper, HasDerivAt speed (speedDeriv point) point)
    (hspeedDeriv : ∀ point ∈ Icc lower upper,
      HasDerivAt speedDeriv (speedSecondDeriv point) point)
    (hspeedSecondDeriv : ∀ point ∈ Icc lower upper,
      HasDerivAt speedSecondDeriv (speedThirdDeriv point) point)
    (hspeedThirdDeriv : ContinuousOn speedThirdDeriv (Icc lower upper))
    (hamplitude : ∀ point ∈ Icc lower upper, HasDerivAt amplitude (amplitudeDeriv point) point)
    (hamplitudeDeriv : ∀ point ∈ Icc lower upper,
      HasDerivAt amplitudeDeriv (amplitudeSecondDeriv point) point)
    (hamplitudeSecondDeriv : ∀ point ∈ Icc lower upper,
      HasDerivAt amplitudeSecondDeriv (amplitudeThirdDeriv point) point)
    (hamplitudeThirdDeriv : ContinuousOn amplitudeThirdDeriv (Icc lower upper))
    (hphaseBound : ∀ point ∈ Icc lower upper, ‖Complex.exp (phase point)‖ ≤ 1)
    (hlower : amplitude lower = 0) (hupper : amplitude upper = 0)
    (hlowerDeriv : amplitudeDeriv lower = 0) (hupperDeriv : amplitudeDeriv upper = 0)
    (hlowerSecond : amplitudeSecondDeriv lower = 0) (hupperSecond : amplitudeSecondDeriv upper = 0)
    {speedLower speedBound amplitudeBound : ℝ} (hspeedLowerPos : 0 < speedLower)
    (hspeedLower : ∀ point ∈ Icc lower upper, speedLower ≤ ‖speed point‖)
    (hspeedBound : ∀ point ∈ Icc lower upper,
      ‖speedDeriv point‖ ≤ speedBound * speedLower ∧
      ‖speedSecondDeriv point‖ ≤ speedBound * speedLower ∧
      ‖speedThirdDeriv point‖ ≤ speedBound * speedLower)
    (hamplitudeBound : ∀ point ∈ Icc lower upper, ‖amplitude point‖ ≤ amplitudeBound ∧
      ‖amplitudeDeriv point‖ ≤ amplitudeBound ∧ ‖amplitudeSecondDeriv point‖ ≤ amplitudeBound ∧
      ‖amplitudeThirdDeriv point‖ ≤ amplitudeBound) :
    ‖∫ point in lower..upper, Complex.exp (phase point) * amplitude point‖ ≤
      24 * amplitudeBound * (6 * (1 + speedBound) ^ 3 / speedLower) ^ 3 * (upper - lower) := by
  let scale : ℂ := ((speedLower⁻¹ : ℝ) : ℂ)
  let normalized := fun point ↦ scale * speed point
  let normalizedDeriv := fun point ↦ scale * speedDeriv point
  let normalizedSecondDeriv := fun point ↦ scale * speedSecondDeriv point
  let normalizedThirdDeriv := fun point ↦ scale * speedThirdDeriv point
  have hscaleNorm : ‖scale‖ = speedLower⁻¹ :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (by positivity))
  have hnormalized point (hp : point ∈ Icc lower upper) : 1 ≤ ‖normalized point‖ := by
    dsimp only [normalized]
    rw [norm_mul, hscaleNorm, ← div_eq_inv_mul, le_div_iff₀ hspeedLowerPos, one_mul]
    exact hspeedLower point hp
  have hne point (hp : point ∈ Icc lower upper) : normalized point ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1).trans_le (hnormalized point hp))
  let inverse := fun point ↦ (normalized point)⁻¹
  let inverseDeriv := fun point ↦ -(normalizedDeriv point) * inverse point ^ 2
  let inverseSecondDeriv := fun point ↦ -(normalizedSecondDeriv point) * inverse point ^ 2 +
    2 * normalizedDeriv point ^ 2 * inverse point ^ 3
  let inverseThirdDeriv := fun point ↦ -(normalizedThirdDeriv point) * inverse point ^ 2 +
    6 * normalizedDeriv point * normalizedSecondDeriv point * inverse point ^ 3 -
    6 * normalizedDeriv point ^ 3 * inverse point ^ 4
  have hinverse point (hp : point ∈ Icc lower upper) :
      HasDerivAt inverse (inverseDeriv point) point := by
    simpa only [inverse, inverseDeriv, div_eq_mul_inv, inv_pow] using
      ((hspeed point hp).const_mul scale).fun_inv (hne point hp)
  have hinverseDeriv point (hp : point ∈ Icc lower upper) :
      HasDerivAt inverseDeriv (inverseSecondDeriv point) point := by
    have hderiv : HasDerivAt normalizedDeriv (normalizedSecondDeriv point) point :=
      (hspeedDeriv point hp).const_mul scale
    refine (HasDerivAt.mul (HasDerivAt.neg hderiv) ((hinverse point hp).fun_pow 2)).congr_deriv ?_
    simp [inverseSecondDeriv, inverseDeriv, Pi.neg_apply] <;> ring
  have hinverseSecondDeriv point (hp : point ∈ Icc lower upper) :
      HasDerivAt inverseSecondDeriv (inverseThirdDeriv point) point := by
    have hderiv : HasDerivAt normalizedDeriv (normalizedSecondDeriv point) point :=
      (hspeedDeriv point hp).const_mul scale
    have hsecond : HasDerivAt normalizedSecondDeriv (normalizedThirdDeriv point) point :=
      (hspeedSecondDeriv point hp).const_mul scale
    refine ((HasDerivAt.mul (HasDerivAt.neg hsecond) ((hinverse point hp).fun_pow 2)).add
      (((hderiv.fun_pow 2).const_mul 2).mul ((hinverse point hp).fun_pow 3))).congr_deriv ?_
    simp [inverseThirdDeriv, inverseDeriv, Pi.neg_apply] <;> ring
  have hcontInverse : ContinuousOn inverse (Icc lower upper) :=
    fun point hp ↦ (hinverse point hp).continuousAt.continuousWithinAt
  have hcSpeed : ContinuousOn speed (Icc lower upper) :=
    fun point hp ↦ (hspeed point hp).continuousAt.continuousWithinAt
  have hcFirst : ContinuousOn normalizedDeriv (Icc lower upper) :=
    fun point hp ↦ ((hspeedDeriv point hp).const_mul scale).continuousAt.continuousWithinAt
  have hcSecond : ContinuousOn normalizedSecondDeriv (Icc lower upper) :=
    fun point hp ↦ ((hspeedSecondDeriv point hp).const_mul scale).continuousAt.continuousWithinAt
  have hcThird : ContinuousOn normalizedThirdDeriv (Icc lower upper) :=
    continuousOn_const.mul hspeedThirdDeriv
  have hcInverseThird : ContinuousOn inverseThirdDeriv (Icc lower upper) :=
    ((hcThird.neg.mul (hcontInverse.pow 2)).add
      (((continuousOn_const.mul hcFirst).mul hcSecond).mul (hcontInverse.pow 3))).sub
      ((continuousOn_const.mul (hcFirst.pow 3)).mul (hcontInverse.pow 4))
  have hnormalizeBound (value : ℂ) (hv : ‖value‖ ≤ speedBound * speedLower) :
      ‖scale * value‖ ≤ speedBound := by
    rw [norm_mul, hscaleNorm, ← div_eq_inv_mul, div_le_iff₀ hspeedLowerPos]
    exact hv
  have hcommon point (hp : point ∈ Icc lower upper) :
      ‖inverse point‖ ≤ 6 * (1 + speedBound) ^ 3 ∧
      ‖inverseDeriv point‖ ≤ 6 * (1 + speedBound) ^ 3 ∧
      ‖inverseSecondDeriv point‖ ≤ 6 * (1 + speedBound) ^ 3 ∧
      ‖inverseThirdDeriv point‖ ≤ 6 * (1 + speedBound) ^ 3 := by
    have hInv : ‖inverse point‖ ≤ 1 := by
      dsimp only [inverse]
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (hnormalized point hp)
    obtain ⟨hfirst, hsecond, hthird⟩ := hspeedBound point hp
    have hnd := hnormalizeBound _ hfirst
    have hndd := hnormalizeBound _ hsecond
    have hnddd := hnormalizeBound _ hthird
    have hM : 0 ≤ speedBound := (norm_nonneg _).trans hnd
    have h1 : ‖inverse point‖ ≤ (1 : ℝ) := hInv
    have h2 : ‖inverseDeriv point‖ ≤ speedBound := by
      dsimp only [inverseDeriv, normalizedDeriv]
      rw [norm_mul, norm_neg, Complex.norm_pow]
      calc
        _ ≤ speedBound * 1 ^ (2 : ℕ) := by gcongr
        _ = speedBound := by ring
    have h3 : ‖inverseSecondDeriv point‖ ≤ speedBound + 2 * speedBound ^ 2 := by
      rw [norm_mul] at hnd hndd
      apply (norm_add_le _ _).trans
      dsimp only [inverseSecondDeriv, normalizedDeriv, normalizedSecondDeriv]
      simp only [norm_mul, norm_neg, Complex.norm_pow, Complex.norm_ofNat]
      calc
        _ ≤ speedBound * 1 ^ (2 : ℕ) + 2 * speedBound ^ 2 * 1 ^ (3 : ℕ) := by gcongr
        _ = _ := by ring
    have h4 : ‖inverseThirdDeriv point‖ ≤ speedBound + 6 * speedBound ^ 2 + 6 * speedBound ^ 3 := by
      rw [norm_mul] at hnd hndd hnddd
      apply (norm_sub_le _ _).trans
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      dsimp only [inverseThirdDeriv, normalizedDeriv, normalizedSecondDeriv, normalizedThirdDeriv]
      simp only [norm_mul, norm_neg, Complex.norm_pow, Complex.norm_ofNat]
      calc
        _ ≤ speedBound * 1 ^ (2 : ℕ) + 6 * speedBound * speedBound * 1 ^ (3 : ℕ) +
          6 * speedBound ^ 3 * 1 ^ (4 : ℕ) := by gcongr
        _ = _ := by ring
    have hsquare := sq_nonneg speedBound
    have hcube : 0 ≤ speedBound ^ (3 : ℕ) := by positivity
    exact ⟨h1.trans (by nlinarith), h2.trans (by nlinarith), h3.trans (by nlinarith),
      h4.trans (by nlinarith)⟩
  have hproduct point (hp : point ∈ Icc lower upper) :
      (scale * inverse point) * speed point = 1 := by
    rw [mul_right_comm, ← show normalized point = scale * speed point from rfl]
    exact mul_inv_cancel₀ (hne point hp)
  have hbound {value : ℂ} (hv : ‖value‖ ≤ 6 * (1 + speedBound) ^ 3) :
      ‖scale * value‖ ≤ 6 * (1 + speedBound) ^ 3 / speedLower := by
    rw [norm_mul, hscaleNorm, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hv hspeedLowerPos.le
  exact norm_intervalIntegral_cexp_mul_le_of_deriv_inv_third hinterval hphase hcSpeed
    (fun point hp ↦ (hinverse point hp).const_mul scale)
    (fun point hp ↦ (hinverseDeriv point hp).const_mul scale)
    (fun point hp ↦ (hinverseSecondDeriv point hp).const_mul scale)
    hamplitude hamplitudeDeriv hamplitudeSecondDeriv (continuousOn_const.mul hcInverseThird)
    hamplitudeThirdDeriv hproduct hphaseBound hlower hupper hlowerDeriv hupperDeriv
    hlowerSecond hupperSecond (fun point hp ↦
      ⟨hbound (hcommon point hp).1, hbound (hcommon point hp).2.1,
        hbound (hcommon point hp).2.2.1, hbound (hcommon point hp).2.2.2⟩) hamplitudeBound

end Erdos352
