/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Fourier.AddCircle

import Erdos352.Analysis.Fourier.IntervalCoefficients
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Erdos352

@[expose] noncomputable def shearPhaseDifference (frequency gap : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (-(2 * Real.pi * frequency) / gap) * Complex.I) - 1

private theorem norm_exp_mul_I_sub_one_le (angle : ℝ) :
    ‖Complex.exp ((angle : ℂ) * Complex.I) - 1‖ ≤ 2 * |angle| := by
  have hnorm : ‖(angle : ℂ) * Complex.I‖ = |angle| := by
    simp [Complex.norm_real, Real.norm_eq_abs]
  by_cases hangle : |angle| ≤ 1
  · have hsmall : ‖(angle : ℂ) * Complex.I‖ ≤ 1 := hnorm.symm ▸ hangle
    rw [← hnorm]
    exact Complex.norm_exp_sub_one_le hsmall
  · calc
      _ ≤ ‖Complex.exp ((angle : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [Complex.norm_exp_ofReal_mul_I]; norm_num
      _ ≤ 2 * |angle| := by linarith

private theorem abs_div_pow_le {numerator gap : ℝ} (hgap : (1 / 2 : ℝ) ≤ gap) (power : ℕ) :
    |numerator / gap ^ power| ≤ |numerator| * 2 ^ power := by
  have hpositive : 0 < gap := by linarith
  have hinv : gap⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpositive]
    linarith
  rw [abs_div, abs_pow, abs_of_pos hpositive, div_eq_mul_inv, ← inv_pow]
  gcongr

theorem norm_shearPhaseDifference_le {frequency gap : ℝ} (hgap : (1 / 2 : ℝ) ≤ gap) :
    ‖shearPhaseDifference frequency gap‖ ≤ (8 * Real.pi) * |frequency| := by
  unfold shearPhaseDifference
  refine (norm_exp_mul_I_sub_one_le _).trans ?_
  have h := abs_div_pow_le (numerator := -(2 * Real.pi * frequency)) hgap 1
  rw [pow_one, pow_one, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at h
  linarith

private theorem hasDerivAt_affine (base slope point : ℝ) :
    HasDerivAt (fun coord ↦ base + slope * coord) slope point := by
  simpa only [id_eq, mul_one] using ((hasDerivAt_id point).const_mul slope).const_add base

private theorem hasDerivAt_const_div_affine_pow (amplitude base slope point : ℝ) (power : ℕ)
    (hpoint : base + slope * point ≠ 0) :
    HasDerivAt (fun coord ↦ amplitude / (base + slope * coord) ^ power)
      (-(amplitude * power * slope) / (base + slope * point) ^ (power + 1)) point := by
  have hinv := (hasDerivAt_affine base slope point).inv hpoint
  have hpower := (hinv.pow power).const_mul amplitude
  cases power with
  | zero => simpa using hasDerivAt_const point amplitude
  | succ power =>
    simp only [Nat.succ_sub_one] at hpower
    have hfunction : (fun coord ↦ amplitude / (base + slope * coord) ^ (power + 1)) =
        (fun coord ↦ amplitude * ((base + slope * coord)⁻¹) ^ (power + 1)) := by
      funext coord
      simp only [div_eq_mul_inv, inv_pow]
    rw [hfunction]
    refine hpower.congr_deriv ?_
    simp only [Pi.inv_apply, Nat.cast_succ, inv_pow]
    rw [pow_succ _ (power + 1), pow_succ _ power]
    field_simp [hpoint] <;> ring

private noncomputable def phaseDerivative (frequency base slope coord : ℝ) : ℂ :=
  let gap := base + slope * coord
  Complex.exp (Complex.ofReal (-(2 * Real.pi * frequency) / gap) * Complex.I) *
    (Complex.ofReal (2 * Real.pi * frequency * slope / gap ^ 2) * Complex.I)

private noncomputable def phaseSecondDerivative (frequency base slope coord : ℝ) : ℂ :=
  let gap := base + slope * coord
  Complex.exp (Complex.ofReal (-(2 * Real.pi * frequency) / gap) * Complex.I) *
    ((Complex.ofReal (2 * Real.pi * frequency * slope / gap ^ 2) * Complex.I) ^ (2 : ℕ) +
      Complex.ofReal (-(4 * Real.pi * frequency * slope ^ 2) / gap ^ 3) * Complex.I)

private theorem hasDerivAt_phaseExp (frequency base slope point : ℝ)
    (hpoint : base + slope * point ≠ 0) :
    HasDerivAt
      (fun coord ↦ Complex.exp
        (Complex.ofReal (-(2 * Real.pi * frequency) / (base + slope * coord)) * Complex.I))
      (phaseDerivative frequency base slope point) point := by
  have hangle := hasDerivAt_const_div_affine_pow (-(2 * Real.pi * frequency)) base slope
    point 1 hpoint
  have hangle' : HasDerivAt (fun coord ↦ -(2 * Real.pi * frequency) / (base + slope * coord))
      (2 * Real.pi * frequency * slope / (base + slope * point) ^ 2) point := by
    simpa only [pow_one, Nat.cast_one, mul_one, neg_mul, neg_neg] using hangle
  exact (hangle'.ofReal_comp.mul_const Complex.I).cexp

private theorem hasDerivAt_shearPhaseDifference (frequency base slope point : ℝ)
    (hpoint : base + slope * point ≠ 0) :
    HasDerivAt (fun coord ↦ shearPhaseDifference frequency (base + slope * coord))
      (phaseDerivative frequency base slope point) point :=
  (hasDerivAt_phaseExp frequency base slope point hpoint).sub_const 1

private theorem hasDerivAt_phaseDerivative (frequency base slope point : ℝ)
    (hpoint : base + slope * point ≠ 0) :
    HasDerivAt (phaseDerivative frequency base slope)
      (phaseSecondDerivative frequency base slope point) point := by
  have hangle := hasDerivAt_const_div_affine_pow (2 * Real.pi * frequency * slope) base slope
    point 2 hpoint
  have hangle' : HasDerivAt
      (fun coord ↦ 2 * Real.pi * frequency * slope / (base + slope * coord) ^ 2)
      (-(4 * Real.pi * frequency * slope ^ 2) / (base + slope * point) ^ 3) point := by
    convert hangle using 1
    push_cast
    ring
  refine ((hasDerivAt_phaseExp frequency base slope point hpoint).mul
    (hangle'.ofReal_comp.mul_const Complex.I)).congr_deriv ?_
  simp only [phaseSecondDerivative, phaseDerivative]
  ring

private theorem abs_phaseDerivativeAngle_le {frequency base slope coord : ℝ}
    (hgap : (1 / 2 : ℝ) ≤ base + slope * coord) (hslope : |slope| ≤ 1) :
    |2 * Real.pi * frequency * slope / (base + slope * coord) ^ 2| ≤
      (8 * Real.pi) * |frequency| := by
  refine (abs_div_pow_le hgap 2).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  calc
    _ ≤ 2 * Real.pi * |frequency| * 1 * 2 ^ (2 : ℕ) := by gcongr
    _ = _ := by ring

private theorem norm_phaseDerivative_le {frequency base slope coord : ℝ}
    (hgap : (1 / 2 : ℝ) ≤ base + slope * coord) (hslope : |slope| ≤ 1) :
    ‖phaseDerivative frequency base slope coord‖ ≤ (8 * Real.pi) * |frequency| := by
  simpa only [phaseDerivative, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] using
    abs_phaseDerivativeAngle_le (frequency := frequency) hgap hslope

private theorem norm_phaseSecondDerivative_le {frequency base slope coord : ℝ}
    (hgap : (1 / 2 : ℝ) ≤ base + slope * coord) (hslope : |slope| ≤ 1) (hfreq : |frequency| ≤ 2) :
    ‖phaseSecondDerivative frequency base slope coord‖ ≤
      (128 * Real.pi ^ 2 + 32 * Real.pi) * |frequency| := by
  let gap := base + slope * coord
  let first := Complex.ofReal (2 * Real.pi * frequency * slope / gap ^ 2) * Complex.I
  let second := Complex.ofReal (-(4 * Real.pi * frequency * slope ^ 2) / gap ^ 3) * Complex.I
  have hfirst : ‖first‖ ≤ (8 * Real.pi) * |frequency| := by
    simpa only [first, gap, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] using abs_phaseDerivativeAngle_le (frequency := frequency) hgap hslope
  have hsecond : ‖second‖ ≤ (32 * Real.pi) * |frequency| := by
    simp only [second, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_div_pow_le hgap 3).trans ?_
    rw [abs_neg, abs_mul, abs_pow, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi)]
    calc
      _ ≤ 4 * Real.pi * |frequency| * 1 ^ (2 : ℕ) * 2 ^ (3 : ℕ) := by gcongr
      _ = _ := by ring
  calc
    _ = ‖first ^ (2 : ℕ) + second‖ := by
      simp only [phaseSecondDerivative, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rfl
    _ ≤ ‖first‖ ^ 2 + ‖second‖ := by
      simpa only [Complex.norm_pow] using norm_add_le (first ^ (2 : ℕ)) second
    _ ≤ ((8 * Real.pi) * |frequency|) ^ 2 + (32 * Real.pi) * |frequency| := by gcongr
    _ ≤ _ := by
      have hsq := mul_le_mul_of_nonneg_left hfreq
        (show 0 ≤ (64 * Real.pi ^ 2) * |frequency| by positivity)
      nlinarith only [hsq]

private noncomputable def phaseBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 3 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def phaseCutoff (coord : ℝ) : ℂ := phaseBump coord

private theorem contDiff_phaseCutoff : ContDiff ℝ ∞ phaseCutoff :=
  Complex.ofRealCLM.contDiff.comp phaseBump.contDiff

private theorem contDiff_deriv_phaseCutoff : ContDiff ℝ ∞ (deriv phaseCutoff) :=
  (contDiff_infty_iff_deriv.mp contDiff_phaseCutoff).2

private theorem contDiff_secondDeriv_phaseCutoff : ContDiff ℝ ∞ (deriv (deriv phaseCutoff)) :=
  (contDiff_infty_iff_deriv.mp contDiff_deriv_phaseCutoff).2

private theorem phaseCutoff_eq_one {coord : ℝ} (hcoord : coord ∈ Icc (-(1 / 2)) (1 / 2)) :
    phaseCutoff coord = 1 := by
  have hball : coord ∈ Metric.closedBall 0 phaseBump.rIn := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    exact hcoord
  rw [phaseCutoff, phaseBump.one_of_mem_closedBall hball, Complex.ofReal_one]

private theorem phaseCutoff_eventuallyEq_zero {coord : ℝ} (hcoord : 3 / 2 < |coord|) :
    phaseCutoff =ᶠ[𝓝 coord] 0 := by
  have hnear : ∀ᶠ point in 𝓝 coord, (3 / 2 : ℝ) < |point| :=
    (isOpen_lt (continuous_const (y := (3 / 2 : ℝ))) continuous_abs).mem_nhds hcoord
  filter_upwards [hnear] with point hp
  have hdist : phaseBump.rOut ≤ dist point 0 := by
    simpa [phaseBump, Real.dist_eq] using hp.le
  simp [phaseCutoff, phaseBump.zero_of_le_dist hdist]

private theorem exists_phaseCutoff_norm_bounds : ∃ bound : ℝ, 0 ≤ bound ∧
    ∀ coord ∈ Icc (-2 : ℝ) 2,
      ‖phaseCutoff coord‖ ≤ bound ∧ ‖deriv phaseCutoff coord‖ ≤ bound ∧
        ‖deriv (deriv phaseCutoff) coord‖ ≤ bound := by
  have h1 := contDiff_deriv_phaseCutoff
  have h2 := contDiff_secondDeriv_phaseCutoff
  let norms := fun coord ↦ ‖phaseCutoff coord‖ + ‖deriv phaseCutoff coord‖ +
    ‖deriv (deriv phaseCutoff) coord‖
  have hnorms : Continuous norms :=
    (contDiff_phaseCutoff.continuous.norm.add h1.continuous.norm).add h2.continuous.norm
  obtain ⟨bound, hbound⟩ := (isCompact_Icc.bddAbove_image hnorms.continuousOn :
    BddAbove (norms '' Icc (-2 : ℝ) 2))
  refine ⟨max 0 bound, le_max_left _ _, fun coord hcoord ↦ ?_⟩
  have hle : norms coord ≤ max 0 bound := (hbound (mem_image_of_mem _ hcoord)).trans
    (le_max_right _ _)
  dsimp [norms] at hle
  exact ⟨by linarith [norm_nonneg (deriv phaseCutoff coord),
    norm_nonneg (deriv (deriv phaseCutoff) coord)], by
      linarith [norm_nonneg (phaseCutoff coord), norm_nonneg (deriv (deriv phaseCutoff) coord)], by
      linarith [norm_nonneg (phaseCutoff coord), norm_nonneg (deriv phaseCutoff coord)]⟩

private theorem neg_two_lt_two : (-2 : ℝ) < 2 := by norm_num

noncomputable def shearPhaseCoefficient (frequency base slope : ℝ) (index : ℤ) : ℂ :=
  fourierCoeffOn neg_two_lt_two
    (fun coord ↦ phaseCutoff coord * shearPhaseDifference frequency (base + slope * coord)) index

theorem measurable_shearPhaseCoefficient (slope : ℝ) (index : ℤ) :
    Measurable (fun point : ℝ × ℝ ↦ shearPhaseCoefficient point.1 point.2 slope index) := by
  let weight (coord : ℝ) : ℂ := fourier (-index) (coord : AddCircle ((2 : ℝ) - (-2)))
  have hweight : Measurable weight :=
    ((fourier (-index)).continuous.comp (AddCircle.continuous_mk' ((2 : ℝ) - (-2)))).measurable
  let integrand (pair : (ℝ × ℝ) × ℝ) : ℂ := weight pair.2 *
    (phaseCutoff pair.2 * shearPhaseDifference pair.1.1 (pair.1.2 + slope * pair.2))
  have hgap : Measurable (fun pair : (ℝ × ℝ) × ℝ ↦ pair.1.2 + slope * pair.2) := by fun_prop
  have hfreq : Measurable (fun pair : (ℝ × ℝ) × ℝ ↦ -(2 * Real.pi * pair.1.1)) := by fun_prop
  have hphase : Measurable (fun pair : (ℝ × ℝ) × ℝ ↦
      shearPhaseDifference pair.1.1 (pair.1.2 + slope * pair.2)) := by
    unfold shearPhaseDifference
    exact (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (hfreq.div hgap)).mul_const _)).sub_const _
  have hint : Measurable integrand :=
    (hweight.comp measurable_snd).mul
      ((contDiff_phaseCutoff.continuous.measurable.comp measurable_snd).mul hphase)
  have hsection : Measurable (fun point : ℝ × ℝ ↦ ∫ coord : ℝ,
      integrand (point, coord) ∂(volume.restrict (Ioc (-2) 2))) :=
    hint.stronglyMeasurable.integral_prod_right'.measurable
  convert hsection.const_smul (1 / ((2 : ℝ) - (-2))) using 1
  funext point
  rw [shearPhaseCoefficient, fourierCoeffOn_eq_integral,
    intervalIntegral.integral_of_le neg_two_lt_two.le]
  rfl

private theorem phaseSeries_data (frequency base slope : ℝ)
    (hgap : ∀ coord ∈ Icc (-2 : ℝ) 2, (1 / 2 : ℝ) ≤ base + slope * coord) :
    let phase := fun coord ↦ shearPhaseDifference frequency (base + slope * coord)
    let phase' := phaseDerivative frequency base slope
    let phase'' := phaseSecondDerivative frequency base slope
    let input := fun coord ↦ phaseCutoff coord * phase coord
    let derivative := fun coord ↦ deriv phaseCutoff coord * phase coord +
      phaseCutoff coord * phase' coord
    let secondDerivative := fun coord ↦ deriv (deriv phaseCutoff) coord * phase coord +
      2 * deriv phaseCutoff coord * phase' coord + phaseCutoff coord * phase'' coord
    (∀ coord ∈ Icc (-2 : ℝ) 2, HasDerivAt input (derivative coord) coord) ∧
    (∀ coord ∈ Icc (-2 : ℝ) 2, HasDerivAt derivative (secondDerivative coord) coord) ∧
    IntervalIntegrable secondDerivative volume (-2) 2 ∧
    input (-2) = input 2 ∧ derivative (-2) = derivative 2 := by
  dsimp only
  have hnz : ∀ coord ∈ Icc (-2 : ℝ) 2, base + slope * coord ≠ 0 :=
    fun coord hc ↦ ne_of_gt (lt_of_lt_of_le (by norm_num) (hgap coord hc))
  have hcut : ∀ coord : ℝ, HasDerivAt phaseCutoff (deriv phaseCutoff coord) coord :=
    fun coord ↦ ((contDiff_phaseCutoff.differentiable (by simp)) coord).hasDerivAt
  have hcut' : ∀ coord : ℝ,
      HasDerivAt (deriv phaseCutoff) (deriv (deriv phaseCutoff) coord) coord :=
    fun coord ↦ ((contDiff_deriv_phaseCutoff.differentiable (by simp)) coord).hasDerivAt
  have hfirst (coord : ℝ) (hc : coord ∈ Icc (-2 : ℝ) 2) :=
    (hcut coord).mul (hasDerivAt_shearPhaseDifference frequency base slope coord (hnz coord hc))
  have hsecond (coord : ℝ) (hc : coord ∈ Icc (-2 : ℝ) 2) :=
    ((hcut' coord).mul (hasDerivAt_shearPhaseDifference frequency base slope coord
      (hnz coord hc))).add ((hcut coord).mul
      (hasDerivAt_phaseDerivative frequency base slope coord (hnz coord hc)))
  refine ⟨hfirst, fun coord hc ↦ ?_, ?_, ?_, ?_⟩
  · exact (hsecond coord hc).congr_deriv (by ring)
  · apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    have hphase : ContinuousOn
        (fun coord ↦ shearPhaseDifference frequency (base + slope * coord)) (Icc (-2 : ℝ) 2) :=
      fun coord hc ↦ (hasDerivAt_shearPhaseDifference frequency base slope coord
        (hnz coord hc)).continuousAt.continuousWithinAt
    have hphase' : ContinuousOn (phaseDerivative frequency base slope) (Icc (-2 : ℝ) 2) :=
      fun coord hc ↦ (hasDerivAt_phaseDerivative frequency base slope coord
        (hnz coord hc)).continuousAt.continuousWithinAt
    have hphase'' : ContinuousOn (phaseSecondDerivative frequency base slope) (Icc (-2 : ℝ) 2) := by
      intro coord hc
      have hdiv (constant : ℝ) (power : ℕ) : ContinuousWithinAt
          (fun pos ↦ constant / (base + slope * pos) ^ power) (Icc (-2 : ℝ) 2) coord :=
        (hasDerivAt_const_div_affine_pow constant base slope coord power
          (hnz coord hc)).continuousAt.continuousWithinAt
      have hcast (constant : ℝ) (power : ℕ) : ContinuousWithinAt
          (fun pos ↦ Complex.ofReal (constant / (base + slope * pos) ^ power) * Complex.I)
          (Icc (-2 : ℝ) 2) coord :=
        (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (hdiv constant power)).mul continuousWithinAt_const
      have hcont := (hcast (-(2 * Real.pi * frequency)) 1).cexp.mul
        (((hcast (2 * Real.pi * frequency * slope) 2).pow 2).add
          (hcast (-(4 * Real.pi * frequency * slope ^ 2)) 3))
      convert hcont using 1
      funext pos
      simp only [phaseSecondDerivative, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, pow_one]
    have hcutCont : ContinuousOn phaseCutoff (Icc (-2 : ℝ) 2) :=
      contDiff_phaseCutoff.continuous.continuousOn
    have hcut'Cont : ContinuousOn (deriv phaseCutoff) (Icc (-2 : ℝ) 2) :=
      contDiff_deriv_phaseCutoff.continuous.continuousOn
    have hcut''Cont : ContinuousOn (deriv (deriv phaseCutoff)) (Icc (-2 : ℝ) 2) :=
      contDiff_secondDeriv_phaseCutoff.continuous.continuousOn
    exact ((hcut''Cont.mul hphase).add
      ((continuousOn_const.mul hcut'Cont).mul hphase')).add (hcutCont.mul hphase'')
  · have hleft := (phaseCutoff_eventuallyEq_zero (coord := -2) (by norm_num)).eq_of_nhds
    have hright := (phaseCutoff_eventuallyEq_zero (coord := 2) (by norm_num)).eq_of_nhds
    simp only [hleft, hright, Pi.zero_apply, zero_mul]
  · have hzero {coord : ℝ} (hc : 3 / 2 < |coord|) :
        phaseCutoff coord = 0 ∧ deriv phaseCutoff coord = 0 := by
      have hnear := phaseCutoff_eventuallyEq_zero hc
      exact ⟨hnear.eq_of_nhds, ((hasDerivAt_const coord (0 : ℂ)).congr_of_eventuallyEq hnear).deriv⟩
    obtain ⟨hl, hl'⟩ := hzero (coord := -2) (by norm_num)
    obtain ⟨hr, hr'⟩ := hzero (coord := 2) (by norm_num)
    simp only [hl, hl', hr, hr', zero_mul, add_zero]

private theorem hasSum_fourierCoeffOn_four {input : ℝ → ℂ} {coord : ℝ}
    (hcoord : coord ∈ Ioc (-2 : ℝ) 2) (hcont : ContinuousOn input (Icc (-2 : ℝ) 2))
    (hperiodic : input (-2) = input 2) (hsum : Summable (fourierCoeffOn neg_two_lt_two input)) :
    HasSum (fun index : ℤ ↦ fourierCoeffOn neg_two_lt_two input index *
      fourier index (coord : AddCircle ((2 : ℝ) - (-2)))) (input coord) := by
  let period := (2 : ℝ) - (-2)
  let : Fact (0 < period) := ⟨by norm_num [period]⟩
  have hend : (-2 : ℝ) + period = 2 := by norm_num [period]
  let lifted : C(AddCircle period, ℂ) :=
    ⟨AddCircle.liftIoc period (-2) input,
      AddCircle.liftIoc_continuous (by rw [hend]; exact hperiodic) (hend.symm ▸ hcont)⟩
  have hsumLifted : Summable (fourierCoeff lifted) := hsum
  have hval : lifted (coord : AddCircle period) = input coord :=
    AddCircle.liftIoc_coe_apply (hend.symm ▸ hcoord)
  rw [← hval]
  exact has_pointwise_sum_fourier_series_of_summable hsumLifted (coord : AddCircle period)

theorem hasSum_shearPhaseCoefficient {frequency base slope coord : ℝ}
    (hgap : ∀ pos ∈ Icc (-2 : ℝ) 2, (1 / 2 : ℝ) ≤ base + slope * pos)
    (hcoord : coord ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    HasSum (fun index : ℤ ↦ shearPhaseCoefficient frequency base slope index *
      fourier index (coord : AddCircle ((2 : ℝ) - (-2))))
      (shearPhaseDifference frequency (base + slope * coord)) := by
  obtain ⟨hfirst, hsecond, hintegrable, hperiodic, hperiodic'⟩ :=
    phaseSeries_data frequency base slope hgap
  have hsum := summable_fourierCoeffOn_of_hasDerivAt neg_two_lt_two hfirst hsecond hintegrable
    hperiodic hperiodic'
  have hcont : ContinuousOn
      (fun pos ↦ phaseCutoff pos * shearPhaseDifference frequency (base + slope * pos))
      (Icc (-2 : ℝ) 2) := fun pos hp ↦ (hfirst pos hp).continuousAt.continuousWithinAt
  have hcoord' : coord ∈ Ioc (-2 : ℝ) 2 := ⟨by linarith [hcoord.1], by linarith [hcoord.2]⟩
  have h := hasSum_fourierCoeffOn_four hcoord' hcont hperiodic hsum
  rw [phaseCutoff_eq_one hcoord, one_mul] at h
  exact h

theorem exists_norm_shearPhaseCoefficient_le : ∃ constant : ℝ, 0 ≤ constant ∧
    ∀ {frequency base slope : ℝ}, |frequency| ≤ 2 → |slope| ≤ 1 →
      (∀ pos ∈ Icc (-2 : ℝ) 2, (1 / 2 : ℝ) ≤ base + slope * pos) →
      ∀ index : ℤ, ‖shearPhaseCoefficient frequency base slope index‖ ≤
        (constant * |frequency|) / (1 + |(index : ℝ)|) ^ 2 := by
  obtain ⟨bound, hb, hcut⟩ := exists_phaseCutoff_norm_bounds
  let phaseBound := (128 * Real.pi ^ 2 + 56 * Real.pi) * bound
  have hphaseBound : 0 ≤ phaseBound := by dsimp [phaseBound]; positivity
  refine ⟨68 * phaseBound, by positivity, ?_⟩
  intro frequency base slope hfreq hslope hgap index
  obtain ⟨hfirst, hsecond, hint, hperiodic, hperiodic'⟩ :=
    phaseSeries_data frequency base slope hgap
  have hnorm (coord : ℝ) (hc : coord ∈ Icc (-2 : ℝ) 2) :
      ‖phaseCutoff coord * shearPhaseDifference frequency (base + slope * coord)‖ ≤
        phaseBound * |frequency| := by
    rw [norm_mul]
    calc
      _ ≤ bound * ((8 * Real.pi) * |frequency|) :=
        mul_le_mul (hcut coord hc).1 (norm_shearPhaseDifference_le (hgap coord hc))
          (norm_nonneg _) hb
      _ ≤ _ := by
        dsimp [phaseBound]
        have hpos : 0 ≤ bound * |frequency| := mul_nonneg hb (abs_nonneg _)
        nlinarith [mul_nonneg hpos (sq_nonneg Real.pi), mul_nonneg hpos Real.pi_pos.le]
  have hnorm'' (coord : ℝ) (hc : coord ∈ Icc (-2 : ℝ) 2) :
      ‖deriv (deriv phaseCutoff) coord * shearPhaseDifference frequency (base + slope * coord) +
        2 * deriv phaseCutoff coord * phaseDerivative frequency base slope coord +
        phaseCutoff coord * phaseSecondDerivative frequency base slope coord‖ ≤
        phaseBound * |frequency| := by
    calc
      _ ≤ bound * ((8 * Real.pi) * |frequency|) +
          2 * bound * ((8 * Real.pi) * |frequency|) +
          bound * ((128 * Real.pi ^ 2 + 32 * Real.pi) * |frequency|) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
        · simp only [norm_mul, Complex.norm_two]
          exact add_le_add
            (mul_le_mul (hcut coord hc).2.2 (norm_shearPhaseDifference_le (hgap coord hc))
              (norm_nonneg _) hb)
            (mul_le_mul (mul_le_mul_of_nonneg_left (hcut coord hc).2.1 (by norm_num))
              (norm_phaseDerivative_le (hgap coord hc) hslope) (norm_nonneg _) (by positivity))
        · rw [norm_mul]
          exact mul_le_mul (hcut coord hc).1
            (norm_phaseSecondDerivative_le (hgap coord hc) hslope hfreq) (norm_nonneg _) hb
      _ = _ := by dsimp [phaseBound]; ring
  have hle := norm_fourierCoeffOn_le_of_hasDerivAt neg_two_lt_two hfirst hsecond hint
    hperiodic hperiodic' hnorm hnorm'' index
  change ‖shearPhaseCoefficient frequency base slope index‖ ≤ _ at hle
  norm_num at hle
  simpa only [mul_assoc] using hle

theorem hasSum_integral_shearPhaseCoefficient_mul {spectrum : ℝ → ℂ} {base slope coord : ℝ}
    (hsp : Integrable spectrum) (hfreq : ∀ᵐ freq : ℝ ∂volume, 2 < |freq| → spectrum freq = 0)
    (hslope : |slope| ≤ 1)
    (hgap : ∀ pos ∈ Icc (-2 : ℝ) 2, (1 / 2 : ℝ) ≤ base + slope * pos)
    (hcoord : coord ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    HasSum (fun index : ℤ ↦ (∫ freq : ℝ, shearPhaseCoefficient freq base slope index *
      spectrum freq) * fourier index (coord : AddCircle ((2 : ℝ) - (-2))))
      (∫ freq : ℝ, shearPhaseDifference freq (base + slope * coord) * spectrum freq) := by
  obtain ⟨constant, hc, hcoeff⟩ := exists_norm_shearPhaseCoefficient_le
  let decay (index : ℤ) : ℝ := 1 / (1 + |(index : ℝ)|) ^ 2
  have hdecay : Summable decay := summable_one_div_one_add_abs_sq
  let monomial (index : ℤ) : ℂ := fourier index (coord : AddCircle ((2 : ℝ) - (-2)))
  have hmonomial (index : ℤ) : ‖monomial index‖ = 1 := by
    change ‖fourier index (coord : AddCircle ((2 : ℝ) - (-2)))‖ = 1
    rw [fourier_apply]
    exact Circle.norm_coe _
  let terms (index : ℤ) (freq : ℝ) : ℂ :=
    shearPhaseCoefficient freq base slope index * spectrum freq * monomial index
  let bound (index : ℤ) (freq : ℝ) : ℝ := 2 * constant * ‖spectrum freq‖ * decay index
  have hmeas (index : ℤ) : AEStronglyMeasurable (terms index) volume := by
    have hpair : Measurable (fun freq : ℝ ↦ (freq, base)) := measurable_id.prodMk measurable_const
    have hcoeffMeas : Measurable (fun freq : ℝ ↦ shearPhaseCoefficient freq base slope index) := by
      change Measurable ((fun point : ℝ × ℝ ↦ shearPhaseCoefficient point.1 point.2 slope index) ∘
        (fun freq : ℝ ↦ (freq, base)))
      exact (measurable_shearPhaseCoefficient slope index).comp hpair
    exact (hcoeffMeas.aestronglyMeasurable.mul hsp.aestronglyMeasurable).mul_const _
  have hle (index : ℤ) : ∀ᵐ freq : ℝ ∂volume, ‖terms index freq‖ ≤ bound index freq := by
    filter_upwards [hfreq] with freq hf
    by_cases hsmall : |freq| ≤ 2
    · simp only [terms, norm_mul, hmonomial, mul_one, bound]
      have hcoeff' := hcoeff hsmall hslope hgap index
      calc
        _ ≤ ((constant * |freq|) * decay index) * ‖spectrum freq‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          simpa only [decay, mul_one_div] using hcoeff'
        _ ≤ _ := by
          rw [mul_comm 2 constant, mul_right_comm (constant * 2)]
          gcongr
    · simp [terms, bound, hf (lt_of_not_ge hsmall)]
  have hsum : ∀ᵐ freq : ℝ ∂volume, Summable (fun index : ℤ ↦ bound index freq) :=
    Eventually.of_forall fun freq ↦ hdecay.mul_left _
  have hint : Integrable (fun freq : ℝ ↦ ∑' index : ℤ, bound index freq) := by
    simp only [bound, tsum_mul_left]
    exact (hsp.norm.const_mul (2 * constant)).mul_const _
  have hlimit : ∀ᵐ freq : ℝ ∂volume, HasSum (fun index : ℤ ↦ terms index freq)
      (shearPhaseDifference freq (base + slope * coord) * spectrum freq) :=
    Eventually.of_forall fun freq ↦ by
      have h := (hasSum_shearPhaseCoefficient (frequency := freq) hgap hcoord).mul_right
        (spectrum freq)
      simpa only [terms, monomial, mul_right_comm] using h
  have h := hasSum_integral_of_dominated_convergence bound hmeas hle hsum hint hlimit
  simpa only [terms, integral_mul_const, monomial] using h

end Erdos352
