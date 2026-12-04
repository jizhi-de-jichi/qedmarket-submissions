/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Erdos352.Analysis.Fourier.NonstationaryPhase
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

public section

open Set

namespace Erdos352

theorem norm_intervalIntegral_cexp_mul_le_of_deriv_inv_third {lower upper : ℝ}
    (hinterval : lower ≤ upper)
    {phase speed inverse inverseDeriv inverseSecondDeriv inverseThirdDeriv amplitude amplitudeDeriv
      amplitudeSecondDeriv amplitudeThirdDeriv : ℝ → ℂ}
    (hphase : ∀ point ∈ Icc lower upper, HasDerivAt phase (speed point) point)
    (hspeed : ContinuousOn speed (Icc lower upper))
    (hinverse : ∀ point ∈ Icc lower upper, HasDerivAt inverse (inverseDeriv point) point)
    (hinverseDeriv : ∀ point ∈ Icc lower upper,
      HasDerivAt inverseDeriv (inverseSecondDeriv point) point)
    (hinverseSecondDeriv : ∀ point ∈ Icc lower upper,
      HasDerivAt inverseSecondDeriv (inverseThirdDeriv point) point)
    (hamplitude : ∀ point ∈ Icc lower upper, HasDerivAt amplitude (amplitudeDeriv point) point)
    (hamplitudeDeriv : ∀ point ∈ Icc lower upper,
      HasDerivAt amplitudeDeriv (amplitudeSecondDeriv point) point)
    (hamplitudeSecondDeriv : ∀ point ∈ Icc lower upper,
      HasDerivAt amplitudeSecondDeriv (amplitudeThirdDeriv point) point)
    (hinverseThirdDeriv : ContinuousOn inverseThirdDeriv (Icc lower upper))
    (hamplitudeThirdDeriv : ContinuousOn amplitudeThirdDeriv (Icc lower upper))
    (hproduct : ∀ point ∈ Icc lower upper, inverse point * speed point = 1)
    (hphaseBound : ∀ point ∈ Icc lower upper, ‖Complex.exp (phase point)‖ ≤ 1)
    (hlower : amplitude lower = 0) (hupper : amplitude upper = 0)
    (hlowerDeriv : amplitudeDeriv lower = 0) (hupperDeriv : amplitudeDeriv upper = 0)
    (hlowerSecond : amplitudeSecondDeriv lower = 0) (hupperSecond : amplitudeSecondDeriv upper = 0)
    {inverseBound amplitudeBound : ℝ}
    (hinverseBound : ∀ point ∈ Icc lower upper, ‖inverse point‖ ≤ inverseBound ∧
      ‖inverseDeriv point‖ ≤ inverseBound ∧ ‖inverseSecondDeriv point‖ ≤ inverseBound ∧
      ‖inverseThirdDeriv point‖ ≤ inverseBound)
    (hamplitudeBound : ∀ point ∈ Icc lower upper, ‖amplitude point‖ ≤ amplitudeBound ∧
      ‖amplitudeDeriv point‖ ≤ amplitudeBound ∧ ‖amplitudeSecondDeriv point‖ ≤ amplitudeBound ∧
      ‖amplitudeThirdDeriv point‖ ≤ amplitudeBound) :
    ‖∫ point in lower..upper, Complex.exp (phase point) * amplitude point‖ ≤
      24 * amplitudeBound * inverseBound ^ 3 * (upper - lower) := by
  let next := fun point ↦
    amplitudeDeriv point * inverse point + amplitude point * inverseDeriv point
  let nextDeriv := fun point ↦ amplitudeSecondDeriv point * inverse point +
    2 * amplitudeDeriv point * inverseDeriv point + amplitude point * inverseSecondDeriv point
  let nextSecondDeriv := fun point ↦ amplitudeThirdDeriv point * inverse point +
    3 * amplitudeSecondDeriv point * inverseDeriv point +
    3 * amplitudeDeriv point * inverseSecondDeriv point + amplitude point * inverseThirdDeriv point
  have hnext point (hp : point ∈ Icc lower upper) : HasDerivAt next (nextDeriv point) point := by
    refine (((hamplitudeDeriv point hp).mul (hinverse point hp)).add
      ((hamplitude point hp).mul (hinverseDeriv point hp))).congr_deriv ?_
    simp [nextDeriv] <;> ring
  have hnextDeriv point (hp : point ∈ Icc lower upper) :
      HasDerivAt nextDeriv (nextSecondDeriv point) point := by
    refine ((((hamplitudeSecondDeriv point hp).mul (hinverse point hp)).add
      (((hamplitudeDeriv point hp).const_mul 2).mul (hinverseDeriv point hp))).add
      ((hamplitude point hp).mul (hinverseSecondDeriv point hp))).congr_deriv ?_
    simp [nextSecondDeriv] <;> ring
  have hcontAmplitude : ContinuousOn amplitude (Icc lower upper) :=
    fun point hp ↦ (hamplitude point hp).continuousAt.continuousWithinAt
  have hcontAmplitudeDeriv : ContinuousOn amplitudeDeriv (Icc lower upper) :=
    fun point hp ↦ (hamplitudeDeriv point hp).continuousAt.continuousWithinAt
  have hcontAmplitudeSecondDeriv : ContinuousOn amplitudeSecondDeriv (Icc lower upper) :=
    fun point hp ↦ (hamplitudeSecondDeriv point hp).continuousAt.continuousWithinAt
  have hcontInverse : ContinuousOn inverse (Icc lower upper) :=
    fun point hp ↦ (hinverse point hp).continuousAt.continuousWithinAt
  have hcontInverseDeriv : ContinuousOn inverseDeriv (Icc lower upper) :=
    fun point hp ↦ (hinverseDeriv point hp).continuousAt.continuousWithinAt
  have hcontInverseSecondDeriv : ContinuousOn inverseSecondDeriv (Icc lower upper) :=
    fun point hp ↦ (hinverseSecondDeriv point hp).continuousAt.continuousWithinAt
  have hcontNextSecondDeriv : ContinuousOn nextSecondDeriv (Icc lower upper) :=
    (((hamplitudeThirdDeriv.mul hcontInverse).add
      ((continuousOn_const.mul hcontAmplitudeSecondDeriv).mul hcontInverseDeriv)).add
      ((continuousOn_const.mul hcontAmplitudeDeriv).mul hcontInverseSecondDeriv)).add
      (hcontAmplitude.mul hinverseThirdDeriv)
  have hnextLower : next lower = 0 := by simp [next, hlower, hlowerDeriv]
  have hnextUpper : next upper = 0 := by simp [next, hupper, hupperDeriv]
  have hnextDerivLower : nextDeriv lower = 0 := by
    simp [nextDeriv, hlower, hlowerDeriv, hlowerSecond]
  have hnextDerivUpper : nextDeriv upper = 0 := by
    simp [nextDeriv, hupper, hupperDeriv, hupperSecond]
  have hnextBound point (hp : point ∈ Icc lower upper) :
      ‖next point‖ ≤ 2 * amplitudeBound * inverseBound ∧
      ‖nextDeriv point‖ ≤ 4 * amplitudeBound * inverseBound ∧
      ‖nextSecondDeriv point‖ ≤ 8 * amplitudeBound * inverseBound := by
    obtain ⟨hi, hid, hidd, hiddd⟩ := hinverseBound point hp
    obtain ⟨ha, had, hadd, haddd⟩ := hamplitudeBound point hp
    have hamp : 0 ≤ amplitudeBound := (norm_nonneg _).trans ha
    have hmul {left right : ℂ} (hl : ‖left‖ ≤ amplitudeBound) (hr : ‖right‖ ≤ inverseBound) :
        ‖left * right‖ ≤ amplitudeBound * inverseBound := by
      rw [norm_mul]
      exact mul_le_mul hl hr (norm_nonneg _) hamp
    have hmulTwo {left right : ℂ} (hl : ‖left‖ ≤ amplitudeBound) (hr : ‖right‖ ≤ inverseBound) :
        ‖2 * left * right‖ ≤ 2 * (amplitudeBound * inverseBound) := by
      rw [mul_assoc, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (hmul hl hr) (by norm_num)
    have hmulThree {left right : ℂ} (hl : ‖left‖ ≤ amplitudeBound)
        (hr : ‖right‖ ≤ inverseBound) :
        ‖3 * left * right‖ ≤ 3 * (amplitudeBound * inverseBound) := by
      rw [mul_assoc, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (hmul hl hr) (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · exact (norm_add_le _ _).trans (by linarith [hmul had hi, hmul ha hid])
    · refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      exact (add_le_add (add_le_add (hmul hadd hi) (hmulTwo had hid))
        (hmul ha hidd)).trans_eq (by ring)
    · refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
      exact (add_le_add (add_le_add (add_le_add (hmul haddd hi) (hmulThree hadd hid))
        (hmulThree had hidd)) (hmul ha hiddd)).trans_eq (by ring)
  rw [integral_cexp_mul_eq_neg_integral_cexp_mul_of_hasDerivAt hinterval hphase hinverse hamplitude
    hspeed hcontInverseDeriv hcontAmplitudeDeriv hproduct hlower hupper, norm_neg]
  have hbound := norm_intervalIntegral_cexp_mul_le_of_deriv_inv hinterval hphase hspeed hinverse
    hinverseDeriv hnext hnextDeriv hcontInverseSecondDeriv hcontNextSecondDeriv hproduct hphaseBound
    hnextLower hnextUpper hnextDerivLower hnextDerivUpper
    (fun point hp ↦ (hinverseBound point hp).1) (fun point hp ↦ (hinverseBound point hp).2.1)
    (fun point hp ↦ (hinverseBound point hp).2.2.1) (fun point hp ↦ (hnextBound point hp).1)
    (fun point hp ↦ (hnextBound point hp).2.1) (fun point hp ↦ (hnextBound point hp).2.2)
  convert hbound using 1
  ring

end Erdos352
