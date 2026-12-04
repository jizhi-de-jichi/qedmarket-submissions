/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.ShearProjection.Defs
public import Erdos352.Analysis.Fourier.VerticalBand
public import Erdos352.Analysis.Integration.DyadicIntervals

import Erdos352.Analysis.Fourier.IntervalCoefficients
import Erdos352.Analysis.Fourier.ShearProjection.BandEstimate
import Erdos352.Analysis.Fourier.ShearProjection.CellGeometry
import Erdos352.Analysis.Fourier.ShearProjection.Congruence
import Erdos352.Analysis.Fourier.ShearProjection.Phase
import Erdos352.Analysis.Integration.IntervalPartition
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

public section

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform NNReal

namespace Erdos352

private theorem aestronglyMeasurable_shearProjection_of_memLp {input : ℝ × ℝ → ℂ}
    (hinput : MemLp input 2 volume) : AEStronglyMeasurable (shearProjection input) volume :=
  (measurable_shearProjection hinput.aemeasurable.measurable_mk).aestronglyMeasurable.congr
    (shearProjection_congr_ae hinput.aemeasurable.ae_eq_mk).symm

private theorem lintegral_enorm_shearProjection_mul_le {left right : ℝ × ℝ → ℂ}
    (hleft : AEStronglyMeasurable (shearProjection left) volume)
    (hright : AEStronglyMeasurable (shearProjection right) volume) :
    (∫⁻ line : ℝ × ℝ, ‖shearProjection left line * shearProjection right line‖ₑ) ≤
      eLpNorm (shearProjection left) 2 volume * eLpNorm (shearProjection right) 2 volume := by
  have hholder : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) ENNReal.ofNat_ne_top]
  simpa only [enorm_mul, Pi.mul_apply, ENNReal.toReal_ofNat] using
    (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hholder hleft.aemeasurable.enorm
      hright.aemeasurable.enorm)

theorem lintegral_enorm_shearProjection_mul_le_of_verticallyBandLimited
    {left right : ℝ × ℝ → ℂ} {leftRadius rightRadius : ℝ}
    (hleftRadius : 0 < leftRadius) (hrightRadius : 0 < rightRadius)
    (hleft : MemLp left 2 volume) (hright : MemLp right 2 volume)
    (hleftBand : VerticallyBandLimited left leftRadius)
    (hrightBand : VerticallyBandLimited right rightRadius) {leftWindow rightWindow : Set ℝ}
    (hleftWindow : Bornology.IsBounded leftWindow) (hrightWindow : Bornology.IsBounded rightWindow)
    (hleftSupport : HorizontallySupported left leftWindow)
    (hrightSupport : HorizontallySupported right rightWindow) :
    (∫⁻ line : ℝ × ℝ, ‖shearProjection left line * shearProjection right line‖ₑ) ≤
      (ENNReal.ofReal (2 / leftRadius)) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (2 / rightRadius)) ^ (1 / 2 : ℝ) *
        eLpNorm left 2 volume * eLpNorm right 2 volume := by
  refine (lintegral_enorm_shearProjection_mul_le
    (aestronglyMeasurable_shearProjection_of_memLp hleft)
    (aestronglyMeasurable_shearProjection_of_memLp hright)).trans ?_
  have hle := mul_le_mul'
    (eLpNorm_shearProjection_le_of_verticallyBandLimited hleftRadius hleft hleftBand
      hleftWindow hleftSupport)
    (eLpNorm_shearProjection_le_of_verticallyBandLimited hrightRadius hright hrightBand
      hrightWindow hrightSupport)
  simpa only [mul_assoc, mul_left_comm (eLpNorm left 2 volume)] using hle

private theorem integral_gap_mul_eq_centered {left right : ℝ → ℂ} (center : ℝ)
    (hleft : Integrable left) (hright : Integrable right)
    (hleftWeighted : Integrable (fun coord : ℝ ↦ Complex.ofReal (coord - center) * left coord))
    (hrightWeighted : Integrable (fun coord : ℝ ↦
      Complex.ofReal (coord - center) * right coord)) :
    (∫ coords : ℝ × ℝ, Complex.ofReal (coords.2 - coords.1) * left coords.1 * right coords.2) =
      (∫ coord : ℝ, left coord) * (∫ coord : ℝ, Complex.ofReal (coord - center) * right coord) -
        (∫ coord : ℝ, Complex.ofReal (coord - center) * left coord) *
          (∫ coord : ℝ, right coord) := by
  have heq : ∀ coords : ℝ × ℝ,
      Complex.ofReal (coords.2 - coords.1) * left coords.1 * right coords.2 =
        left coords.1 * (Complex.ofReal (coords.2 - center) * right coords.2) -
          (Complex.ofReal (coords.1 - center) * left coords.1) * right coords.2 := by
    intro coords
    simp only [Complex.ofReal_sub]
    ring
  simp_rw [heq]
  rw [MeasureTheory.Measure.volume_eq_prod]
  rw [integral_sub (hleft.mul_prod hrightWeighted) (hleftWeighted.mul_prod hright),
    integral_prod_mul left (fun coord : ℝ ↦ Complex.ofReal (coord - center) * right coord),
    integral_prod_mul (fun coord : ℝ ↦ Complex.ofReal (coord - center) * left coord) right]

private theorem integrable_shearSection_verticalFourierInv {spectrum : ℝ × ℝ → ℂ}
    (hspMeas : Measurable spectrum) (hspInt : Integrable spectrum)
    (line : ℝ × ℝ) :
    Integrable (fun coord : ℝ ↦ verticalFourierInv spectrum (coord, line.2 + line.1 * coord)) := by
  have hdom : Integrable (fun coord : ℝ ↦ ∫ freq : ℝ, ‖spectrum (coord, freq)‖) :=
    hspInt.norm.integral_prod_left
  have hmeas : Measurable (fun coord : ℝ ↦
      verticalFourierInv spectrum (coord, line.2 + line.1 * coord)) :=
    (measurable_verticalFourierInv hspMeas).comp (by fun_prop)
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun coord ↦ ?_)
  rw [verticalFourierInv_eq_integral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem eLpNorm_shearProjection_verticalFourierInv_mul_le {spectrum multiplier : ℝ × ℝ → ℂ}
    {radius bound : ℝ} {window : Set ℝ} (hradius : 0 < radius)
    (hwindow : Bornology.IsBounded window)
    (hspMeas : Measurable spectrum) (hspInt : Integrable spectrum) (hsp : MemLp spectrum 2 volume)
    (hsupport : Function.support spectrum ⊆ {point | point.1 ∈ window ∧
      |point.2| ∈ Icc (radius / 2) (2 * radius)})
    (hmMeas : Measurable multiplier) (hm : ∀ point ∈ Function.support spectrum,
      ‖multiplier point‖ ≤ bound) :
    eLpNorm (shearProjection (verticalFourierInv (multiplier * spectrum))) 2 volume ≤
      (ENNReal.ofReal (2 / radius)) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal bound * eLpNorm spectrum 2 volume) := by
  let weighted := multiplier * spectrum
  have hweighted : Measurable weighted := hmMeas.mul hspMeas
  have hnorm : ∀ᵐ point : ℝ × ℝ ∂volume, ‖weighted point‖ ≤ bound * ‖spectrum point‖ := by
    refine Eventually.of_forall fun point ↦ ?_
    by_cases hp : spectrum point = 0
    · simp [weighted, hp]
    · rw [show weighted point = multiplier point * spectrum point from rfl, norm_mul]
      exact mul_le_mul_of_nonneg_right (hm point hp) (norm_nonneg _)
  have hweightedLp := hsp.of_le_mul hweighted.aestronglyMeasurable hnorm
  have hweightedInt : Integrable weighted :=
    (hspInt.norm.const_mul bound).mono' hweighted.aestronglyMeasurable hnorm
  have hweightedSupport : Function.support weighted ⊆ Function.support spectrum := by
    intro point hp hz
    exact hp (show multiplier point * spectrum point = 0 by rw [hz, mul_zero])
  have hzcoord : HorizontallySupported (verticalFourierInv weighted) window := by
    refine Eventually.of_forall fun point hp ↦ ?_
    have hz (freq : ℝ) : weighted (point.1, freq) = 0 :=
      not_not.mp (fun hnonzero ↦ hp ((hsupport (hweightedSupport hnonzero)).1))
    simp only [verticalFourierInv_eq_integral, hz, mul_zero, integral_zero]
  have hfreq : ∀ᵐ point : ℝ × ℝ ∂volume,
      |point.2| ∉ Icc (radius / 2) (2 * radius) → weighted point = 0 :=
    Eventually.of_forall fun point hp ↦
      not_not.mp (fun hnonzero ↦ hp ((hsupport (hweightedSupport hnonzero)).2))
  have hrelation := hasVerticalSpectrum_verticalFourierInv hweightedLp hweightedInt
  have hlp := memLp_verticalFourierInv hweightedLp hweightedInt
  refine (eLpNorm_shearProjection_le_of_verticallyBandLimited hradius hlp
    ⟨weighted, hweightedLp, hrelation, hfreq⟩ hwindow hzcoord).trans ?_
  rw [← hrelation.eLpNorm_eq hlp.aestronglyMeasurable hweighted.aestronglyMeasurable]
  exact mul_le_mul' le_rfl (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hnorm 2)

private theorem bandProjectionWeight_mul_radius {radius bound : ℝ}
    (hradius : 0 < radius) :
    (ENNReal.ofReal (2 / radius)) ^ (1 / 2 : ℝ) * ENNReal.ofReal (bound * radius) =
      ENNReal.ofReal (bound * Real.sqrt 2 * Real.sqrt radius) := by
  have hnonneg : 0 ≤ 2 / radius := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hnonneg (by norm_num), ← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  have hsqrt : Real.sqrt (2 / radius) * radius = Real.sqrt 2 * Real.sqrt radius := by
    have hne : Real.sqrt radius ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hradius)
    calc
      _ = (Real.sqrt 2 / Real.sqrt radius) * (Real.sqrt radius * Real.sqrt radius) := by
        rw [Real.sqrt_div (by norm_num), Real.mul_self_sqrt hradius.le]
      _ = _ := by field_simp
  calc
    Real.sqrt (2 / radius) * (bound * radius) =
        bound * (Real.sqrt (2 / radius) * radius) := by ring
    _ = _ := by rw [hsqrt]; ring

private theorem lintegral_enorm_shearProjection_verticalFourierInv_mul_le
    {left right leftMultiplier rightMultiplier : ℝ × ℝ → ℂ}
    {leftRadius rightRadius leftBound rightBound : ℝ} {leftWindow rightWindow : Set ℝ}
    (hleftRadius : 0 < leftRadius) (hrightRadius : 0 < rightRadius)
    (hleftBound : 0 ≤ leftBound)
    (hleftWindow : Bornology.IsBounded leftWindow) (hrightWindow : Bornology.IsBounded rightWindow)
    (hleftMeas : Measurable left) (hrightMeas : Measurable right)
    (hleftInt : Integrable left) (hrightInt : Integrable right)
    (hleft : MemLp left 2 volume) (hright : MemLp right 2 volume)
    (hleftSupport : Function.support left ⊆ {point | point.1 ∈ leftWindow ∧
      |point.2| ∈ Icc (leftRadius / 2) (2 * leftRadius)})
    (hrightSupport : Function.support right ⊆ {point | point.1 ∈ rightWindow ∧
      |point.2| ∈ Icc (rightRadius / 2) (2 * rightRadius)})
    (hleftM : Measurable leftMultiplier) (hrightM : Measurable rightMultiplier)
    (hleftMNorm : ∀ point ∈ Function.support left,
      ‖leftMultiplier point‖ ≤ leftBound * leftRadius)
    (hrightMNorm : ∀ point ∈ Function.support right,
      ‖rightMultiplier point‖ ≤ rightBound * rightRadius) :
    (∫⁻ line : ℝ × ℝ, ‖shearProjection (verticalFourierInv (leftMultiplier * left)) line *
      shearProjection (verticalFourierInv (rightMultiplier * right)) line‖ₑ) ≤
      ENNReal.ofReal (2 * leftBound * rightBound * Real.sqrt (leftRadius * rightRadius)) *
        eLpNorm left 2 volume * eLpNorm right 2 volume := by
  have hL := eLpNorm_shearProjection_verticalFourierInv_mul_le hleftRadius hleftWindow
    hleftMeas hleftInt hleft hleftSupport hleftM hleftMNorm
  have hR := eLpNorm_shearProjection_verticalFourierInv_mul_le hrightRadius hrightWindow
    hrightMeas hrightInt hright hrightSupport hrightM hrightMNorm
  rw [← mul_assoc, bandProjectionWeight_mul_radius hleftRadius] at hL
  rw [← mul_assoc, bandProjectionWeight_mul_radius hrightRadius] at hR
  refine (lintegral_enorm_shearProjection_mul_le
    (measurable_shearProjection (measurable_verticalFourierInv (hleftM.mul hleftMeas))
      |>.aestronglyMeasurable)
    (measurable_shearProjection (measurable_verticalFourierInv (hrightM.mul hrightMeas))
      |>.aestronglyMeasurable)).trans ((mul_le_mul' hL hR).trans_eq ?_)
  rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  have hreal : (leftBound * Real.sqrt 2 * Real.sqrt leftRadius) *
      (rightBound * Real.sqrt 2 * Real.sqrt rightRadius) =
        2 * leftBound * rightBound * Real.sqrt (leftRadius * rightRadius) := by
    rw [Real.sqrt_mul hleftRadius.le]
    calc
      _ = (Real.sqrt 2 * Real.sqrt 2) * leftBound * rightBound *
          (Real.sqrt leftRadius * Real.sqrt rightRadius) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [hreal]
  exact (mul_assoc (ENNReal.ofReal (2 * leftBound * rightBound *
    Real.sqrt (leftRadius * rightRadius))) (eLpNorm left 2 volume) (eLpNorm right 2 volume)).symm

private theorem integrable_exp_mul_section {spectrum : ℝ → ℂ} (hspectrum : Integrable spectrum)
    (ordinate : ℝ) :
    Integrable (fun freq : ℝ ↦
      Complex.exp (Complex.ofReal (2 * Real.pi * freq * ordinate) * Complex.I) *
        spectrum freq) := by
  apply hspectrum.mono
  · exact ((show Continuous (fun freq : ℝ ↦
        Complex.exp (Complex.ofReal (2 * Real.pi * freq * ordinate) * Complex.I)) by fun_prop
      ).aestronglyMeasurable.mul hspectrum.aestronglyMeasurable)
  · exact Eventually.of_forall fun freq ↦ by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem verticalFourierInv_sub_shift_eq_integral {spectrum : ℝ × ℝ → ℂ}
    {coord : ℝ} (hspectrum : Integrable (fun freq : ℝ ↦ spectrum (coord, freq)))
    (ordinate gap : ℝ) :
    verticalFourierInv spectrum (coord, ordinate - 1 / gap) -
      verticalFourierInv spectrum (coord, ordinate) = ∫ freq : ℝ,
        Complex.exp (Complex.ofReal (2 * Real.pi * freq * ordinate) * Complex.I) *
          (Complex.exp (Complex.ofReal (-(2 * Real.pi * freq) / gap) * Complex.I) - 1) *
          spectrum (coord, freq) := by
  rw [verticalFourierInv_eq_integral, verticalFourierInv_eq_integral,
    ← integral_sub (integrable_exp_mul_section hspectrum (ordinate - 1 / gap))
      (integrable_exp_mul_section hspectrum ordinate)]
  apply integral_congr_ae
  filter_upwards with freq
  have hangle : (2 * Real.pi * freq * (ordinate - 1 / gap) : ℝ) =
      2 * Real.pi * freq * ordinate + -(2 * Real.pi * freq) / gap := by ring
  rw [hangle, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

private theorem lintegral_enorm_le_tsum_of_ae_hasSum {ι : Type*} [Countable ι]
    {term : ι → (ℝ × ℝ → ℂ)} {target : ℝ × ℝ → ℂ}
    (hterm : ∀ index, AEMeasurable (term index) volume)
    (hsum : ∀ᵐ line : ℝ × ℝ ∂volume, HasSum (fun index ↦ term index line) (target line)) :
    (∫⁻ line : ℝ × ℝ, ‖target line‖ₑ) ≤ ∑' index, ∫⁻ line : ℝ × ℝ, ‖term index line‖ₑ := by
  rw [← lintegral_tsum (fun index ↦ (hterm index).enorm)]
  refine lintegral_mono_ae ?_
  filter_upwards [hsum] with line hline
  rw [← hline.tsum_eq]
  exact enorm_tsum_le_tsum_enorm

private noncomputable def lowBandMonomial (center : ℝ) (index : ℤ) (coord : ℝ) : ℂ :=
  fourier index (shearCellRescale center coord : AddCircle ((2 : ℝ) - (-2)))

private theorem measurable_lowBandMonomial (center : ℝ) (index : ℤ) :
    Measurable (lowBandMonomial center index) :=
  ((fourier index).continuous.comp (AddCircle.continuous_mk' ((2 : ℝ) - (-2)))).measurable.comp
    (by unfold shearCellRescale; fun_prop)

private theorem norm_lowBandMonomial (center : ℝ) (index : ℤ) (coord : ℝ) :
    ‖lowBandMonomial center index coord‖ = 1 := by
  rw [lowBandMonomial, fourier_apply]
  exact Circle.norm_coe _

private noncomputable def lowBandDecay (index : ℤ) : ℝ := 1 / (1 + |(index : ℝ)|) ^ 2

private theorem lowBandDecay_nonneg (index : ℤ) : 0 ≤ lowBandDecay index := by
  unfold lowBandDecay
  positivity

private theorem summable_lowBandDecay : Summable lowBandDecay :=
  summable_one_div_one_add_abs_sq

private theorem summable_lowBandDecay_prod :
    Summable (fun index : ℤ × ℤ ↦ lowBandDecay index.1 * lowBandDecay index.2) :=
  summable_lowBandDecay.mul_of_nonneg summable_lowBandDecay
    lowBandDecay_nonneg lowBandDecay_nonneg

private noncomputable def lowBandCoeff (base : ℝ → ℝ) (slope : ℝ) (index : ℤ)
    (point : ℝ × ℝ) : ℂ := shearPhaseCoefficient point.2 (base point.1) slope index

private theorem measurable_lowBandCoeff {base : ℝ → ℝ} (hbase : Measurable base)
    (slope : ℝ) (index : ℤ) : Measurable (lowBandCoeff base slope index) :=
  (measurable_shearPhaseCoefficient slope index).comp
    (measurable_snd.prodMk (hbase.comp measurable_fst))

private noncomputable def lowBandSection (spectrum : ℝ × ℝ → ℂ) (line : ℝ × ℝ) (coord : ℝ) : ℂ :=
  verticalFourierInv spectrum (coord, line.2 + line.1 * coord)

private noncomputable def lowBandMass (spectrum : ℝ × ℝ → ℂ) (coord : ℝ) : ℝ :=
  ∫ freq : ℝ, ‖spectrum (coord, freq)‖

private theorem lowBandMass_nonneg (spectrum : ℝ × ℝ → ℂ) (coord : ℝ) :
    0 ≤ lowBandMass spectrum coord := integral_nonneg fun _ ↦ norm_nonneg _

private theorem integrable_lowBandMass {spectrum : ℝ × ℝ → ℂ} (hsp : Integrable spectrum) :
    Integrable (lowBandMass spectrum) := hsp.norm.integral_prod_left

private theorem measurable_lowBandSection {spectrum : ℝ × ℝ → ℂ} (hspectrum : Measurable spectrum)
    (line : ℝ × ℝ) : Measurable (lowBandSection spectrum line) :=
  (measurable_verticalFourierInv hspectrum).comp (by fun_prop)

private theorem norm_lowBandSection_mul_le {spectrum multiplier : ℝ × ℝ → ℂ}
    {bound : ℝ}
    (hmul : ∀ point ∈ Function.support spectrum, ‖multiplier point‖ ≤ bound)
    (line : ℝ × ℝ) {coord : ℝ} (hint : Integrable (fun freq : ℝ ↦ spectrum (coord, freq))) :
    ‖lowBandSection (multiplier * spectrum) line coord‖ ≤ bound * lowBandMass spectrum coord := by
  unfold lowBandSection
  rw [verticalFourierInv_eq_integral, lowBandMass, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hint.norm.const_mul bound) (Eventually.of_forall fun freq ↦ ?_)
  by_cases hz : spectrum (coord, freq) = 0
  · simp [hz]
  · simp only [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hmul _ hz) (norm_nonneg _)

private theorem verticalFourierInv_eq_zero {spectrum : ℝ × ℝ → ℂ} {coord : ℝ}
    (hzero : ∀ freq : ℝ, spectrum (coord, freq) = 0) (ord : ℝ) :
    verticalFourierInv spectrum (coord, ord) = 0 := by
  simp [verticalFourierInv_eq_integral, hzero]

private theorem hasSum_lowBandSection_shift {spectrum : ℝ × ℝ → ℂ} {base : ℝ → ℝ}
    {slope center coord opposite : ℝ} (hslope : |slope| ≤ 1)
    (hgap : ∀ pos ∈ Icc (-2 : ℝ) 2, (1 / 2 : ℝ) ≤ base coord + slope * pos)
    (hopposite : opposite ∈ shearCell center)
    (hint : Integrable (fun freq : ℝ ↦ spectrum (coord, freq)))
    (hfreq : ∀ freq : ℝ, 2 < |freq| → spectrum (coord, freq) = 0) (line : ℝ × ℝ) :
    HasSum (fun index : ℤ ↦ lowBandSection (lowBandCoeff base slope index * spectrum) line coord *
      lowBandMonomial center index opposite)
      (verticalFourierInv spectrum (coord, line.2 + line.1 * coord -
        1 / (base coord + slope * shearCellRescale center opposite)) -
        lowBandSection spectrum line coord) := by
  let ord := line.2 + line.1 * coord
  let phase (freq : ℝ) := Complex.exp (Complex.ofReal (2 * Real.pi * freq * ord) * Complex.I)
  have h := hasSum_integral_shearPhaseCoefficient_mul
    (spectrum := fun freq ↦ phase freq * spectrum (coord, freq))
    (integrable_exp_mul_section hint ord)
    (Eventually.of_forall fun freq hf ↦ by rw [hfreq freq hf, mul_zero])
    hslope hgap (shearCellRescale_mem hopposite)
  rw [show lowBandSection spectrum line coord = verticalFourierInv spectrum (coord, ord) from rfl,
    verticalFourierInv_sub_shift_eq_integral hint]
  have hvalue : (∫ freq : ℝ, shearPhaseDifference freq
      (base coord + slope * shearCellRescale center opposite) *
        (phase freq * spectrum (coord, freq))) =
      (∫ freq : ℝ, phase freq * shearPhaseDifference freq
        (base coord + slope * shearCellRescale center opposite) * spectrum (coord, freq)) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun _ ↦ by ring
  rw [hvalue] at h
  refine h.congr_fun fun index ↦ ?_
  unfold lowBandMonomial
  congr 1
  rw [lowBandSection, verticalFourierInv_eq_integral]
  apply integral_congr_ae
  exact Eventually.of_forall fun freq ↦ by
    simp only [lowBandCoeff, Pi.mul_apply, phase, ord]
    ring

private noncomputable def lowBandHorizontalWeight (weight : ℝ → ℂ) (multiplier : ℝ × ℝ → ℂ)
    (point : ℝ × ℝ) : ℂ := weight point.1 * multiplier point

private theorem measurable_lowBandHorizontalWeight {weight : ℝ → ℂ} {multiplier : ℝ × ℝ → ℂ}
    (hweight : Measurable weight) (hmultiplier : Measurable multiplier) :
    Measurable (lowBandHorizontalWeight weight multiplier) :=
  (hweight.comp measurable_fst).mul hmultiplier

private theorem lowBandSection_horizontalWeight (weight : ℝ → ℂ) (multiplier spectrum : ℝ × ℝ → ℂ)
    (line : ℝ × ℝ) (coord : ℝ) :
    lowBandSection (lowBandHorizontalWeight weight multiplier * spectrum) line coord =
      weight coord * lowBandSection (multiplier * spectrum) line coord := by
  simp only [lowBandSection, verticalFourierInv_eq_integral, Pi.mul_apply, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun freq ↦ by simp only [lowBandHorizontalWeight]; ring

private theorem integrable_lowBandSection_mul {spectrum multiplier : ℝ × ℝ → ℂ}
    {bound : ℝ} (hsp : Integrable spectrum)
    (hspMeas : Measurable spectrum) (hmMeas : Measurable multiplier)
    (hmul : ∀ point ∈ Function.support spectrum, ‖multiplier point‖ ≤ bound)
    (line : ℝ × ℝ) : Integrable (lowBandSection (multiplier * spectrum) line) := by
  refine ((integrable_lowBandMass hsp).const_mul bound).mono'
    (measurable_lowBandSection (hmMeas.mul hspMeas) line).aestronglyMeasurable ?_
  filter_upwards [hsp.prod_right_ae] with coord hcoord
  exact norm_lowBandSection_mul_le hmul line hcoord

private theorem lintegral_enorm_sub_le {first second : (ℝ × ℝ) → ℂ}
    (hfirst : Measurable first) :
    (∫⁻ line, ‖first line - second line‖ₑ) ≤
      (∫⁻ line, ‖first line‖ₑ) + ∫⁻ line, ‖second line‖ₑ := by
  rw [← lintegral_add_left hfirst.enorm]
  exact lintegral_mono fun _ ↦ enorm_sub_le

private theorem exists_lowBandCoefficient_bound : ∃ bound : ℝ, 0 ≤ bound ∧
    ∀ {frequency base slope radius : ℝ}, radius ≤ 1 → |frequency| ≤ 2 * radius →
      |slope| ≤ 1 → (∀ pos ∈ Icc (-2 : ℝ) 2, (1 / 2 : ℝ) ≤ base + slope * pos) →
      ∀ index : ℤ, ‖shearPhaseCoefficient frequency base slope index‖ ≤
        (bound * lowBandDecay index) * radius := by
  obtain ⟨constant, hc, hcoeff⟩ := exists_norm_shearPhaseCoefficient_le
  refine ⟨2 * constant, by positivity, ?_⟩
  intro frequency base slope radius hradius hfreq hslope hgap index
  refine (hcoeff (by linarith) hslope hgap index).trans ?_
  rw [div_eq_mul_one_div, ← lowBandDecay]
  calc
    _ ≤ (constant * (2 * radius)) * lowBandDecay index := by
      gcongr
      exact lowBandDecay_nonneg _
    _ = _ := by ring

private theorem lowBandCell_dist {center coord : ℝ} (hcoord : coord ∈ shearCell center) :
    |coord - center| ≤ 1 / 32 := by
  rcases hcoord with ⟨hlo, hhi⟩
  change center - 1 / 32 ≤ coord at hlo
  change coord < center + 1 / 32 at hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem lowBandCell_geometry {leftCenter rightCenter bound : ℝ}
    (hlower : (7 / 8 : ℝ) ≤ rightCenter - leftCenter)
    (hupper : rightCenter - leftCenter + 1 ≤ bound) :
    (∀ coord ∈ shearCell leftCenter, ∀ pos ∈ Icc (-2 : ℝ) 2,
      (1 / 2 : ℝ) ≤ rightCenter - coord + (1 / 16) * pos) ∧
    (∀ coord ∈ shearCell rightCenter, ∀ pos ∈ Icc (-2 : ℝ) 2,
      (1 / 2 : ℝ) ≤ coord - leftCenter + (-(1 / 16)) * pos) ∧
    (∀ coord ∈ shearCell leftCenter, |coord - leftCenter| ≤ bound) ∧
    (∀ coord ∈ shearCell rightCenter, |coord - leftCenter| ≤ bound) ∧
    (∀ left ∈ shearCell leftCenter, ∀ right ∈ shearCell rightCenter,
      |right - left| ≤ bound) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro coord hcoord pos hpos
    linarith [(abs_le.mp (lowBandCell_dist hcoord)).2, hpos.1]
  · intro coord hcoord pos hpos
    linarith [(abs_le.mp (lowBandCell_dist hcoord)).1, hpos.2]
  · intro coord hcoord
    linarith [lowBandCell_dist hcoord]
  · intro coord hcoord
    obtain ⟨hlo, hhi⟩ := abs_le.mp (lowBandCell_dist hcoord)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro left hleft right hright
    obtain ⟨hllo, hlhi⟩ := abs_le.mp (lowBandCell_dist hleft)
    obtain ⟨hrlo, hrhi⟩ := abs_le.mp (lowBandCell_dist hright)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem lowBandFreq_zero {spectrum : ℝ × ℝ → ℂ} {window : Set ℝ} {radius : ℝ}
    (hsupport : Function.support spectrum ⊆ {point | point.1 ∈ window ∧
      |point.2| ∈ Icc (radius / 2) (2 * radius)})
    (hradius : radius ≤ 1) (coord freq : ℝ) (hfreq : 2 < |freq|) : spectrum (coord, freq) = 0 := by
  by_contra hne
  have hupper := (hsupport hne).2.2
  change |freq| ≤ 2 * radius at hupper
  linarith

private theorem lowBandWindow_zero {spectrum : ℝ × ℝ → ℂ} {window : Set ℝ} {coord : ℝ}
    (hsupport : Function.support spectrum ⊆ Prod.fst ⁻¹' window) (hcoord : coord ∉ window)
    (freq : ℝ) : spectrum (coord, freq) = 0 := by
  by_contra hne
  exact hcoord (hsupport hne)

private theorem hasSum_mul_pair_const {left right : ℤ → ℂ} {leftValue rightValue : ℂ}
    (hleft : HasSum left leftValue) (hright : HasSum right rightValue)
    (hleftNorm : Summable (fun index ↦ ‖left index‖))
    (hrightNorm : Summable (fun index ↦ ‖right index‖)) (gap : ℂ) :
    HasSum (fun index : ℤ × ℤ ↦ gap * (left index.1 * right index.2))
      ((gap * leftValue) * rightValue) := by
  rw [mul_assoc]
  exact (hleft.mul hright (summable_mul_of_summable_norm hleftNorm hrightNorm)).mul_left gap

private theorem hasSum_lowBandCell_integral {left right : ℝ × ℝ → ℂ}
    {leftCenter rightCenter leftRadius rightRadius bound coefficientBound : ℝ}
    (hbound : 0 ≤ bound)
    (hleftMeas : Measurable left) (hrightMeas : Measurable right)
    (hleftInt : Integrable left) (hrightInt : Integrable right)
    (hleftRadius : 0 < leftRadius) (hleftSmall : leftRadius ≤ 1)
    (hrightRadius : 0 < rightRadius) (hrightSmall : rightRadius ≤ 1)
    (hleftSupport : Function.support left ⊆ {point | point.1 ∈ shearCell leftCenter ∧
      |point.2| ∈ Icc (leftRadius / 2) (2 * leftRadius)})
    (hrightSupport : Function.support right ⊆ {point | point.1 ∈ shearCell rightCenter ∧
      |point.2| ∈ Icc (rightRadius / 2) (2 * rightRadius)})
    (hgapLeft : ∀ coord ∈ shearCell leftCenter, ∀ pos ∈ Icc (-2 : ℝ) 2,
      (1 / 2 : ℝ) ≤ rightCenter - coord + (1 / 16) * pos)
    (hgapRight : ∀ coord ∈ shearCell rightCenter, ∀ pos ∈ Icc (-2 : ℝ) 2,
      (1 / 2 : ℝ) ≤ coord - leftCenter + (-(1 / 16)) * pos)
    (hgapBound : ∀ x ∈ shearCell leftCenter, ∀ z ∈ shearCell rightCenter, |z - x| ≤ bound)
    (hleftCoeff : ∀ index : ℤ, ∀ point ∈ Function.support left,
      ‖lowBandCoeff (rightCenter - ·) (1 / 16) index point‖ ≤
        (coefficientBound * lowBandDecay index) * leftRadius)
    (hrightCoeff : ∀ index : ℤ, ∀ point ∈ Function.support right,
      ‖lowBandCoeff (· - leftCenter) (-(1 / 16)) index point‖ ≤
        (coefficientBound * lowBandDecay index) * rightRadius)
    (line : ℝ × ℝ) :
    HasSum (fun index : ℤ × ℤ ↦ ∫ coords : ℝ × ℝ, Complex.ofReal (coords.2 - coords.1) *
      lowBandSection (lowBandHorizontalWeight (lowBandMonomial leftCenter index.2)
        (lowBandCoeff (rightCenter - ·) (1 / 16) index.1) * left) line coords.1 *
      lowBandSection (lowBandHorizontalWeight (lowBandMonomial rightCenter index.1)
        (lowBandCoeff (· - leftCenter) (-(1 / 16)) index.2) * right) line coords.2)
      (shearProjectionDoubleDifference 1 (verticalFourierInv left)
        (verticalFourierInv right) line) := by
  let leftCoeff := lowBandCoeff (rightCenter - ·) (1 / 16)
  let rightCoeff := lowBandCoeff (· - leftCenter) (-(1 / 16))
  let leftM (index : ℤ × ℤ) :=
    lowBandHorizontalWeight (lowBandMonomial leftCenter index.2) (leftCoeff index.1)
  let rightM (index : ℤ × ℤ) :=
    lowBandHorizontalWeight (lowBandMonomial rightCenter index.1) (rightCoeff index.2)
  let term (index : ℤ × ℤ) (coords : ℝ × ℝ) := Complex.ofReal (coords.2 - coords.1) *
    lowBandSection (leftM index * left) line coords.1 *
    lowBandSection (rightM index * right) line coords.2
  let envelope (coords : ℝ × ℝ) := (bound * coefficientBound ^ 2 * leftRadius * rightRadius) *
    (lowBandMass left coords.1 * lowBandMass right coords.2)
  let dom (index : ℤ × ℤ) (coords : ℝ × ℝ) :=
    envelope coords * (lowBandDecay index.1 * lowBandDecay index.2)
  have henvelope (coords : ℝ × ℝ) : 0 ≤ envelope coords := by
    unfold envelope
    exact mul_nonneg (by positivity) (mul_nonneg (lowBandMass_nonneg _ _) (lowBandMass_nonneg _ _))
  have hdomsum (coords : ℝ × ℝ) : Summable (fun index ↦ dom index coords) :=
    summable_lowBandDecay_prod.mul_left _
  have hdomint : Integrable (fun coords ↦ ∑' index, dom index coords) := by
    simp only [dom, tsum_mul_left]
    have hmass := (integrable_lowBandMass hleftInt).mul_prod (integrable_lowBandMass hrightInt)
    exact (hmass.const_mul _).mul_const _
  have hmeas (index : ℤ × ℤ) : Measurable (term index) := by
    have hL := measurable_lowBandHorizontalWeight (measurable_lowBandMonomial leftCenter index.2)
      (measurable_lowBandCoeff (base := (rightCenter - ·)) (by fun_prop) (1 / 16) index.1)
    have hR := measurable_lowBandHorizontalWeight (measurable_lowBandMonomial rightCenter index.1)
      (measurable_lowBandCoeff (base := (· - leftCenter)) (by fun_prop) (-(1 / 16)) index.2)
    have hgapMeas : Measurable (fun coords : ℝ × ℝ ↦ Complex.ofReal (coords.2 - coords.1)) :=
      by fun_prop
    have hsectionL := (measurable_lowBandSection (hL.mul hleftMeas) line).comp
      (show Measurable (Prod.fst : ℝ × ℝ → ℝ) from measurable_fst)
    have hsectionR := (measurable_lowBandSection (hR.mul hrightMeas) line).comp
      (show Measurable (Prod.snd : ℝ × ℝ → ℝ) from measurable_snd)
    exact (hgapMeas.mul hsectionL).mul hsectionR
  have hae : ∀ᵐ coords : ℝ × ℝ ∂volume,
      Integrable (fun freq : ℝ ↦ left (coords.1, freq)) ∧
        Integrable (fun freq : ℝ ↦ right (coords.2, freq)) := by
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hleftInt.prod_right_ae,
      Measure.quasiMeasurePreserving_snd.ae hrightInt.prod_right_ae] with _ hx hz
    exact ⟨hx, hz⟩
  have hcoeffSection {spectrum : ℝ × ℝ → ℂ} {coeff : ℤ → ℝ × ℝ → ℂ} {radius : ℝ}
      (hcoeff : ∀ index : ℤ, ∀ point ∈ Function.support spectrum,
        ‖coeff index point‖ ≤ (coefficientBound * lowBandDecay index) * radius)
      {coord : ℝ} (hint : Integrable (fun freq : ℝ ↦ spectrum (coord, freq))) (index : ℤ) :
      ‖lowBandSection (coeff index * spectrum) line coord‖ ≤
        (coefficientBound * lowBandDecay index) * radius * lowBandMass spectrum coord :=
    norm_lowBandSection_mul_le (hcoeff index) line hint
  have hleftZero {coord : ℝ} (hcoord : coord ∉ shearCell leftCenter) (freq : ℝ) :
      left (coord, freq) = 0 :=
    lowBandWindow_zero (window := shearCell leftCenter)
      (fun _ hp ↦ (hleftSupport hp).1) hcoord freq
  have hrightZero {coord : ℝ} (hcoord : coord ∉ shearCell rightCenter) (freq : ℝ) :
      right (coord, freq) = 0 :=
    lowBandWindow_zero (window := shearCell rightCenter)
      (fun _ hp ↦ (hrightSupport hp).1) hcoord freq
  have htermLeftZero {coords : ℝ × ℝ} (hcoords : coords.1 ∉ shearCell leftCenter)
      (index : ℤ × ℤ) : term index coords = 0 := by
    simp [term, lowBandSection, verticalFourierInv_eq_zero (spectrum := leftM index * left)
      (coord := coords.1) (fun freq ↦ by simp [hleftZero hcoords freq])]
  have htermRightZero {coords : ℝ × ℝ} (hcoords : coords.2 ∉ shearCell rightCenter)
      (index : ℤ × ℤ) : term index coords = 0 := by
    simp [term, lowBandSection, verticalFourierInv_eq_zero (spectrum := rightM index * right)
      (coord := coords.2) (fun freq ↦ by simp [hrightZero hcoords freq])]
  unfold shearProjectionDoubleDifference
  refine hasSum_integral_of_dominated_convergence dom
    (fun index ↦ (hmeas index).aestronglyMeasurable) ?_ (Eventually.of_forall hdomsum) hdomint ?_
  · intro index
    filter_upwards [hae] with coords hcoords
    change ‖term index coords‖ ≤ dom index coords
    by_cases hx : coords.1 ∈ shearCell leftCenter
    · by_cases hz : coords.2 ∈ shearCell rightCenter
      · simp only [term, leftM, rightM, lowBandSection_horizontalWeight, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, norm_lowBandMonomial, one_mul]
        have hCL := hcoeffSection hleftCoeff hcoords.1 index.1
        have hCR := hcoeffSection hrightCoeff hcoords.2 index.2
        calc
          _ ≤ bound * ((coefficientBound * lowBandDecay index.1) * leftRadius *
              lowBandMass left coords.1) * ((coefficientBound * lowBandDecay index.2) *
                rightRadius * lowBandMass right coords.2) := by
            exact mul_le_mul (mul_le_mul (hgapBound _ hx _ hz) hCL (norm_nonneg _) hbound)
              hCR (norm_nonneg _) (mul_nonneg hbound ((norm_nonneg _).trans hCL))
          _ = dom index coords := by unfold dom envelope; ring
      · rw [htermRightZero hz, norm_zero]
        exact mul_nonneg (henvelope _) (mul_nonneg (lowBandDecay_nonneg _) (lowBandDecay_nonneg _))
    · rw [htermLeftZero hx, norm_zero]
      exact mul_nonneg (henvelope _) (mul_nonneg (lowBandDecay_nonneg _) (lowBandDecay_nonneg _))
  · filter_upwards [hae] with coords hcoords
    change HasSum (fun index ↦ term index coords) _
    by_cases hx : coords.1 ∈ shearCell leftCenter
    · by_cases hz : coords.2 ∈ shearCell rightCenter
      · have hL := hasSum_lowBandSection_shift (base := (rightCenter - ·))
          (by norm_num : |(1 / 16 : ℝ)| ≤ 1)
          (hgapLeft _ hx) hz hcoords.1 (lowBandFreq_zero hleftSupport hleftSmall _) line
        have hR := hasSum_lowBandSection_shift (base := (· - leftCenter))
          (by norm_num : |(-(1 / 16) : ℝ)| ≤ 1)
          (hgapRight _ hz) hx hcoords.2 (lowBandFreq_zero hrightSupport hrightSmall _) line
        have hLnorm : Summable (fun index : ℤ ↦ ‖lowBandSection (leftCoeff index * left)
            line coords.1 * lowBandMonomial rightCenter index coords.2‖) := by
          simp only [norm_mul, norm_lowBandMonomial, mul_one]
          refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (hcoeffSection hleftCoeff hcoords.1) ?_
          have hsum := (summable_lowBandDecay.mul_left coefficientBound).mul_right leftRadius
          exact hsum.mul_right _
        have hRnorm : Summable (fun index : ℤ ↦ ‖lowBandSection (rightCoeff index * right)
            line coords.2 * lowBandMonomial leftCenter index coords.1‖) := by
          simp only [norm_mul, norm_lowBandMonomial, mul_one]
          refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (hcoeffSection hrightCoeff hcoords.2) ?_
          have hsum := (summable_lowBandDecay.mul_left coefficientBound).mul_right rightRadius
          exact hsum.mul_right _
        have hLgap : rightCenter - coords.1 + 1 / 16 * shearCellRescale rightCenter coords.2 =
            coords.2 - coords.1 := by unfold shearCellRescale; ring
        have hRgap : coords.2 - leftCenter + -(1 / 16) * shearCellRescale leftCenter coords.1 =
            coords.2 - coords.1 := by unfold shearCellRescale; ring
        rw [hLgap] at hL
        rw [hRgap] at hR
        simp only [leftCoeff] at hLnorm
        simp only [rightCoeff] at hRnorm
        have hprod := hasSum_mul_pair_const hL hR hLnorm hRnorm
          (Complex.ofReal (coords.2 - coords.1))
        refine hprod.congr_fun fun index ↦ ?_
        simp only [term, leftM, rightM, lowBandSection_horizontalWeight, leftCoeff, rightCoeff]
        ring
      · simp only [verticalFourierInv_eq_zero (hrightZero hz), sub_self, mul_zero]
        simpa only [htermRightZero hz] using (hasSum_zero : HasSum (fun _ : ℤ × ℤ ↦ (0 : ℂ)) 0)
    · simp only [verticalFourierInv_eq_zero (hleftZero hx), sub_self, mul_zero, zero_mul]
      simpa only [htermLeftZero hx] using (hasSum_zero : HasSum (fun _ : ℤ × ℤ ↦ (0 : ℂ)) 0)

private theorem lintegral_lowBandCell_le {left right : ℝ × ℝ → ℂ}
    {leftCenter rightCenter leftRadius rightRadius bound coefficientBound : ℝ}
    (hc : 0 ≤ coefficientBound)
    (hcoeff : ∀ {frequency base slope radius : ℝ}, radius ≤ 1 → |frequency| ≤ 2 * radius →
      |slope| ≤ 1 → (∀ pos ∈ Icc (-2 : ℝ) 2, (1 / 2 : ℝ) ≤ base + slope * pos) →
      ∀ index : ℤ, ‖shearPhaseCoefficient frequency base slope index‖ ≤
        (coefficientBound * lowBandDecay index) * radius)
    (hlower : (7 / 8 : ℝ) ≤ rightCenter - leftCenter)
    (hupper : rightCenter - leftCenter + 1 ≤ bound)
    (hleftMeas : Measurable left) (hrightMeas : Measurable right)
    (hleftInt : Integrable left) (hrightInt : Integrable right)
    (hleft : MemLp left 2 volume) (hright : MemLp right 2 volume)
    (hleftRadius : 0 < leftRadius) (hleftSmall : leftRadius ≤ 1)
    (hrightRadius : 0 < rightRadius) (hrightSmall : rightRadius ≤ 1)
    (hleftSupport : Function.support left ⊆ {point | point.1 ∈ shearCell leftCenter ∧
      |point.2| ∈ Icc (leftRadius / 2) (2 * leftRadius)})
    (hrightSupport : Function.support right ⊆ {point | point.1 ∈ shearCell rightCenter ∧
      |point.2| ∈ Icc (rightRadius / 2) (2 * rightRadius)}) :
    (∫⁻ line : ℝ × ℝ, ‖shearProjectionDoubleDifference 1 (verticalFourierInv left)
      (verticalFourierInv right) line‖ₑ) ≤
      ENNReal.ofReal (4 * bound * coefficientBound ^ 2 *
        ∑' index : ℤ × ℤ, lowBandDecay index.1 * lowBandDecay index.2) *
      ENNReal.ofReal (Real.sqrt (leftRadius * rightRadius)) *
        eLpNorm left 2 volume * eLpNorm right 2 volume := by
  have hbound : 0 ≤ bound := by linarith
  obtain ⟨hgapL, hgapR, hdistL, hdistR, hgapBound⟩ := lowBandCell_geometry hlower hupper
  let leftCoeff := lowBandCoeff (rightCenter - ·) (1 / 16)
  let rightCoeff := lowBandCoeff (· - leftCenter) (-(1 / 16))
  let leftM (index : ℤ × ℤ) :=
    lowBandHorizontalWeight (lowBandMonomial leftCenter index.2) (leftCoeff index.1)
  let rightM (index : ℤ × ℤ) :=
    lowBandHorizontalWeight (lowBandMonomial rightCenter index.1) (rightCoeff index.2)
  let centerWeight (coord : ℝ) := Complex.ofReal (coord - leftCenter)
  let leftW (index : ℤ × ℤ) := lowBandHorizontalWeight centerWeight (leftM index)
  let rightW (index : ℤ × ℤ) := lowBandHorizontalWeight centerWeight (rightM index)
  let proj (spectrum multiplier : ℝ × ℝ → ℂ) :=
    shearProjection (verticalFourierInv (multiplier * spectrum))
  let term (index : ℤ × ℤ) (line : ℝ × ℝ) :=
    proj left (leftM index) line * proj right (rightW index) line -
      proj left (leftW index) line * proj right (rightM index) line
  let weight (index : ℤ) := coefficientBound * lowBandDecay index
  have hweight (index : ℤ) : 0 ≤ weight index := mul_nonneg hc (lowBandDecay_nonneg _)
  have hleftCoeff (index : ℤ) (point : ℝ × ℝ) (hp : point ∈ Function.support left) :
      ‖leftCoeff index point‖ ≤ weight index * leftRadius :=
    hcoeff hleftSmall (hleftSupport hp).2.2 (by norm_num) (hgapL _ (hleftSupport hp).1) _
  have hrightCoeff (index : ℤ) (point : ℝ × ℝ) (hp : point ∈ Function.support right) :
      ‖rightCoeff index point‖ ≤ weight index * rightRadius :=
    hcoeff hrightSmall (hrightSupport hp).2.2 (by norm_num) (hgapR _ (hrightSupport hp).1) _
  have hleftM (index : ℤ × ℤ) : Measurable (leftM index) :=
    measurable_lowBandHorizontalWeight (measurable_lowBandMonomial leftCenter index.2)
      (measurable_lowBandCoeff (by fun_prop) _ _)
  have hrightM (index : ℤ × ℤ) : Measurable (rightM index) :=
    measurable_lowBandHorizontalWeight (measurable_lowBandMonomial rightCenter index.1)
      (measurable_lowBandCoeff (by fun_prop) _ _)
  have hcenterWeight : Measurable centerWeight := by dsimp [centerWeight]; fun_prop
  have hleftW (index : ℤ × ℤ) : Measurable (leftW index) :=
    measurable_lowBandHorizontalWeight hcenterWeight (hleftM index)
  have hrightW (index : ℤ × ℤ) : Measurable (rightW index) :=
    measurable_lowBandHorizontalWeight hcenterWeight (hrightM index)
  have hleftMB (index : ℤ × ℤ) (point : ℝ × ℝ) (hp : point ∈ Function.support left) :
      ‖leftM index point‖ ≤ weight index.1 * leftRadius := by
    simpa only [leftM, lowBandHorizontalWeight, norm_mul, norm_lowBandMonomial, one_mul]
      using hleftCoeff index.1 point hp
  have hrightMB (index : ℤ × ℤ) (point : ℝ × ℝ) (hp : point ∈ Function.support right) :
      ‖rightM index point‖ ≤ weight index.2 * rightRadius := by
    simpa only [rightM, lowBandHorizontalWeight, norm_mul, norm_lowBandMonomial, one_mul]
      using hrightCoeff index.2 point hp
  have hleftWB (index : ℤ × ℤ) (point : ℝ × ℝ) (hp : point ∈ Function.support left) :
      ‖leftW index point‖ ≤ (bound * weight index.1) * leftRadius := by
    simp only [leftW, centerWeight, lowBandHorizontalWeight, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    rw [mul_assoc]
    exact mul_le_mul (hdistL _ (hleftSupport hp).1) (hleftMB index point hp) (norm_nonneg _) hbound
  have hrightWB (index : ℤ × ℤ) (point : ℝ × ℝ) (hp : point ∈ Function.support right) :
      ‖rightW index point‖ ≤ (bound * weight index.2) * rightRadius := by
    simp only [rightW, centerWeight, lowBandHorizontalWeight, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    rw [mul_assoc]
    exact mul_le_mul (hdistR _ (hrightSupport hp).1) (hrightMB index point hp)
      (norm_nonneg _) hbound
  have hseries (line : ℝ × ℝ) : HasSum (fun index ↦ term index line)
      (shearProjectionDoubleDifference 1 (verticalFourierInv left)
        (verticalFourierInv right) line) := by
    refine (hasSum_lowBandCell_integral hbound hleftMeas hrightMeas hleftInt hrightInt
      hleftRadius hleftSmall hrightRadius hrightSmall hleftSupport hrightSupport
      hgapL hgapR hgapBound hleftCoeff hrightCoeff line).congr_fun fun index ↦ ?_
    change term index line = ∫ coords : ℝ × ℝ, Complex.ofReal (coords.2 - coords.1) *
      lowBandSection (leftM index * left) line coords.1 *
        lowBandSection (rightM index * right) line coords.2
    have hiL := integrable_lowBandSection_mul
      hleftInt hleftMeas (hleftM index) (hleftMB index) line
    have hiR := integrable_lowBandSection_mul
      hrightInt hrightMeas (hrightM index) (hrightMB index) line
    have hiLW := integrable_lowBandSection_mul
      hleftInt hleftMeas (hleftW index) (hleftWB index) line
    have hiRW := integrable_lowBandSection_mul
      hrightInt hrightMeas (hrightW index) (hrightWB index) line
    have heL : lowBandSection (leftW index * left) line =
        fun coord ↦ Complex.ofReal (coord - leftCenter) *
          lowBandSection (leftM index * left) line coord :=
      funext (lowBandSection_horizontalWeight _ _ _ _)
    have heR : lowBandSection (rightW index * right) line =
        fun coord ↦ Complex.ofReal (coord - leftCenter) *
          lowBandSection (rightM index * right) line coord :=
      funext (lowBandSection_horizontalWeight _ _ _ _)
    have heq := integral_gap_mul_eq_centered leftCenter hiL hiR (heL ▸ hiLW) (heR ▸ hiRW)
    rw [heq, ← heL, ← heR]
    rfl
  have hproj {spectrum multiplier : ℝ × ℝ → ℂ} (hs : Measurable spectrum)
      (hm : Measurable multiplier) : Measurable (proj spectrum multiplier) :=
    measurable_shearProjection (measurable_verticalFourierInv (hm.mul hs))
  have hterm (index : ℤ × ℤ) : Measurable (term index) :=
    ((hproj hleftMeas (hleftM index)).mul (hproj hrightMeas (hrightW index))).sub
      ((hproj hleftMeas (hleftW index)).mul (hproj hrightMeas (hrightM index)))
  have hWL : Bornology.IsBounded (shearCell leftCenter) := Metric.isBounded_Ico _ _
  have hWR : Bornology.IsBounded (shearCell rightCenter) := Metric.isBounded_Ico _ _
  let scale := ENNReal.ofReal (Real.sqrt (leftRadius * rightRadius)) *
    eLpNorm left 2 volume * eLpNorm right 2 volume
  let coeff (index : ℤ × ℤ) :=
    4 * bound * coefficientBound ^ 2 * (lowBandDecay index.1 * lowBandDecay index.2)
  have hcoeffNonneg (index : ℤ × ℤ) : 0 ≤ coeff index :=
    mul_nonneg (by positivity) (mul_nonneg (lowBandDecay_nonneg _) (lowBandDecay_nonneg _))
  have htermBound (index : ℤ × ℤ) : (∫⁻ line, ‖term index line‖ₑ) ≤
      ENNReal.ofReal (coeff index) * scale := by
    have hfirst := lintegral_enorm_shearProjection_verticalFourierInv_mul_le
      hleftRadius hrightRadius (hweight index.1) hWL hWR hleftMeas hrightMeas hleftInt hrightInt
      hleft hright hleftSupport hrightSupport (hleftM index) (hrightW index)
      (hleftMB index) (hrightWB index)
    have hsecond := lintegral_enorm_shearProjection_verticalFourierInv_mul_le
      hleftRadius hrightRadius (mul_nonneg hbound (hweight index.1)) hWL hWR
      hleftMeas hrightMeas hleftInt hrightInt hleft hright hleftSupport hrightSupport
      (hleftW index) (hrightM index) (hleftWB index) (hrightMB index)
    let half := 2 * bound * weight index.1 * weight index.2
    have hhalf : 0 ≤ half :=
      mul_nonneg (mul_nonneg (by positivity) (hweight index.1)) (hweight index.2)
    have hreal₁ : 2 * weight index.1 * (bound * weight index.2) = half := by unfold half; ring
    have hreal₂ : 2 * (bound * weight index.1) * weight index.2 = half := by unfold half; ring
    rw [hreal₁, ENNReal.ofReal_mul hhalf] at hfirst
    rw [hreal₂, ENNReal.ofReal_mul hhalf] at hsecond
    have hsum : half + half = coeff index := by unfold half coeff weight; ring
    refine (lintegral_enorm_sub_le ((hproj hleftMeas (hleftM index)).mul
      (hproj hrightMeas (hrightW index)))).trans ((add_le_add hfirst hsecond).trans_eq ?_)
    simp only [mul_assoc, ← add_mul, ← ENNReal.ofReal_add hhalf hhalf, hsum, scale]
  calc
    _ ≤ ∑' index, ∫⁻ line, ‖term index line‖ₑ :=
      lintegral_enorm_le_tsum_of_ae_hasSum (fun index ↦ (hterm index).aemeasurable)
        (Eventually.of_forall hseries)
    _ ≤ ∑' index, ENNReal.ofReal (coeff index) * scale := ENNReal.tsum_le_tsum htermBound
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hcoeffNonneg
        (summable_lowBandDecay_prod.mul_left _)]
      simp only [coeff, tsum_mul_left, scale, mul_assoc]

private theorem lowBandWindow_subset_Icc {leftWindow rightWindow : Set ℝ} {upper left right : ℝ}
    (hsep : IsSeparated leftWindow rightWindow 1 upper)
    (hleft : left ∈ leftWindow) (hright : right ∈ rightWindow) :
    leftWindow ⊆ Icc (left - (upper - 1)) (left + (upper - 1)) ∧
      rightWindow ⊆ Icc (right - (upper - 1)) (right + (upper - 1)) := by
  obtain ⟨hlo, hhi⟩ := hsep hleft hright
  constructor
  · intro coord hcoord
    obtain ⟨hlo', hhi'⟩ := hsep hcoord hright
    exact ⟨by linarith, by linarith⟩
  · intro coord hcoord
    obtain ⟨hlo', hhi'⟩ := hsep hleft hcoord
    exact ⟨by linarith, by linarith⟩

private theorem lowBand_retained_centers {leftWindow rightWindow : Set ℝ}
    {upper leftCenter rightCenter : ℝ} (hsep : IsSeparated leftWindow rightWindow 1 upper)
    (hleft : (shearCell leftCenter ∩ leftWindow).Nonempty)
    (hright : (shearCell rightCenter ∩ rightWindow).Nonempty) :
    (7 / 8 : ℝ) ≤ rightCenter - leftCenter ∧ rightCenter - leftCenter + 1 ≤ upper + 2 := by
  obtain ⟨left, hleftCell, hleftWin⟩ := hleft
  obtain ⟨right, hrightCell, hrightWin⟩ := hright
  obtain ⟨hlower, hupper⟩ := hsep hleftWin hrightWin
  obtain ⟨hllo, hlhi⟩ := abs_le.mp (lowBandCell_dist hleftCell)
  obtain ⟨hrlo, hrhi⟩ := abs_le.mp (lowBandCell_dist hrightCell)
  exact ⟨by linarith, by linarith⟩

private theorem norm_verticalFourierInv_le_mass (spectrum : ℝ × ℝ → ℂ) (coord ord : ℝ) :
    ‖verticalFourierInv spectrum (coord, ord)‖ ≤ lowBandMass spectrum coord := by
  rw [verticalFourierInv_eq_integral, lowBandMass]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private noncomputable def lowBandKernel (left right : ℝ × ℝ → ℂ) (line coords : ℝ × ℝ) : ℂ :=
  let gap := coords.2 - coords.1
  let leftOrd := line.2 + line.1 * coords.1
  let rightOrd := line.2 + line.1 * coords.2
  Complex.ofReal gap * (verticalFourierInv left (coords.1, leftOrd - 1 / gap) -
    verticalFourierInv left (coords.1, leftOrd)) *
    (verticalFourierInv right (coords.2, rightOrd - 1 / gap) -
      verticalFourierInv right (coords.2, rightOrd))

private theorem measurable_lowBandKernel {left right : ℝ × ℝ → ℂ}
    (hleft : Measurable left) (hright : Measurable right) :
    Measurable (fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦ lowBandKernel left right pair.1 pair.2) := by
  have hL := measurable_verticalFourierInv hleft
  have hR := measurable_verticalFourierInv hright
  unfold lowBandKernel
  dsimp only
  fun_prop

private theorem norm_lowBandKernel_le (left right : ℝ × ℝ → ℂ) (line coords : ℝ × ℝ) :
    ‖lowBandKernel left right line coords‖ ≤
      |coords.2 - coords.1| * (2 * lowBandMass left coords.1) *
        (2 * lowBandMass right coords.2) := by
  unfold lowBandKernel
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hdiff (spectrum : ℝ × ℝ → ℂ) (coord first second : ℝ) :
      ‖verticalFourierInv spectrum (coord, first) - verticalFourierInv spectrum (coord, second)‖ ≤
        2 * lowBandMass spectrum coord := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (norm_verticalFourierInv_le_mass _ _ _)
      (norm_verticalFourierInv_le_mass _ _ _))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hdiff _ _ _ _) (abs_nonneg _))
    (hdiff _ _ _ _) (norm_nonneg _)
    (mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (lowBandMass_nonneg _ _)))

private theorem verticalFourierInv_indicator_fst (spectrum : ℝ × ℝ → ℂ) (window : Set ℝ)
    (coord ord : ℝ) : verticalFourierInv ((Prod.fst ⁻¹' window).indicator spectrum) (coord, ord) =
      window.indicator (fun pos : ℝ ↦ verticalFourierInv spectrum (pos, ord)) coord := by
  classical
  by_cases hcoord : coord ∈ window
  · simp [verticalFourierInv_eq_integral, hcoord, Set.indicator]
  · rw [indicator_of_notMem hcoord]
    exact verticalFourierInv_eq_zero (fun freq ↦ indicator_of_notMem (show
      (coord, freq) ∉ Prod.fst ⁻¹' window from hcoord) _) ord

private theorem lowBandKernel_indicator (left right : ℝ × ℝ → ℂ) (leftCell rightCell : Set ℝ)
    (line coords : ℝ × ℝ) :
    lowBandKernel ((Prod.fst ⁻¹' leftCell).indicator left)
      ((Prod.fst ⁻¹' rightCell).indicator right) line coords =
    (leftCell ×ˢ rightCell).indicator (lowBandKernel left right line) coords := by
  classical
  by_cases hx : coords.1 ∈ leftCell <;> by_cases hz : coords.2 ∈ rightCell <;>
    simp [lowBandKernel, verticalFourierInv_indicator_fst, hx, hz, Set.indicator]

private theorem lintegral_lowBand_partition_le {left right : ℝ × ℝ → ℂ}
    {leftAnchor rightAnchor bound : ℝ} {leftIndices rightIndices : Finset ℤ}
    (hleftMeas : Measurable left) (hrightMeas : Measurable right)
    (hleftInt : Integrable left) (hrightInt : Integrable right)
    (hleftSupport : Function.support left ⊆ Prod.fst ⁻¹'
      (⋃ index ∈ leftIndices, shearCell (shearCellCenter leftAnchor index)))
    (hrightSupport : Function.support right ⊆ Prod.fst ⁻¹'
      (⋃ index ∈ rightIndices, shearCell (shearCellCenter rightAnchor index)))
    (hgap : ∀ index ∈ leftIndices, ∀ other ∈ rightIndices,
      ∀ x ∈ shearCell (shearCellCenter leftAnchor index),
      ∀ z ∈ shearCell (shearCellCenter rightAnchor other), |z - x| ≤ bound) :
    (∫⁻ line : ℝ × ℝ, ‖shearProjectionDoubleDifference 1 (verticalFourierInv left)
      (verticalFourierInv right) line‖ₑ) ≤ ∑ pair ∈ leftIndices ×ˢ rightIndices,
      ∫⁻ line : ℝ × ℝ, ‖shearProjectionDoubleDifference 1
        (verticalFourierInv ((Prod.fst ⁻¹' shearCell
          (shearCellCenter leftAnchor pair.1)).indicator left))
        (verticalFourierInv ((Prod.fst ⁻¹' shearCell
          (shearCellCenter rightAnchor pair.2)).indicator right)) line‖ₑ := by
  classical
  let lc (index : ℤ) := shearCell (shearCellCenter leftAnchor index)
  let rc (index : ℤ) := shearCell (shearCellCenter rightAnchor index)
  let cells (pair : ℤ × ℤ) := lc pair.1 ×ˢ rc pair.2
  let pairs := leftIndices ×ˢ rightIndices
  let kernel := lowBandKernel left right
  let term (pair : ℤ × ℤ) (line : ℝ × ℝ) := ∫ coords in cells pair, kernel line coords
  have hcells (pair : ℤ × ℤ) : MeasurableSet (cells pair) :=
    measurableSet_Ico.prod measurableSet_Ico
  have hdisjoint : Set.Pairwise (↑pairs)
      (fun first second ↦ Disjoint (cells first) (cells second)) := by
    intro first _ second _ hne
    apply Set.disjoint_left.mpr
    intro coords hfirst hsecond
    by_cases hx : first.1 = second.1
    · have hz : first.2 ≠ second.2 := fun heq ↦ hne (Prod.ext hx heq)
      exact Set.disjoint_left.mp (pairwise_disjoint_shearCell rightAnchor hz) hfirst.2 hsecond.2
    · exact Set.disjoint_left.mp (pairwise_disjoint_shearCell leftAnchor hx) hfirst.1 hsecond.1
  have hkernel := measurable_lowBandKernel hleftMeas hrightMeas
  have hterm (pair : ℤ × ℤ) : Measurable (term pair) :=
    (hkernel.stronglyMeasurable.integral_prod_right').measurable
  have hlocal (pair : ℤ × ℤ) (line : ℝ × ℝ) : term pair line =
      shearProjectionDoubleDifference 1
        (verticalFourierInv ((Prod.fst ⁻¹' lc pair.1).indicator left))
        (verticalFourierInv ((Prod.fst ⁻¹' rc pair.2).indicator right)) line := by
    change _ = ∫ coords, lowBandKernel ((Prod.fst ⁻¹' lc pair.1).indicator left)
      ((Prod.fst ⁻¹' rc pair.2).indicator right) line coords
    simp only [lowBandKernel_indicator, integral_indicator (hcells pair), term, kernel, cells]
  have hsum (line : ℝ × ℝ) :
      shearProjectionDoubleDifference 1 (verticalFourierInv left) (verticalFourierInv right) line =
        ∑ pair ∈ pairs, term pair line := by
    change (∫ coords, kernel line coords) = _
    have heq : (∫ coords, kernel line coords) = ∫ coords in ⋃ pair ∈ pairs, cells pair,
        kernel line coords := by
      rw [← integral_indicator (Finset.measurableSet_biUnion _ fun pair _ ↦ hcells pair)]
      apply integral_congr_ae
      refine Eventually.of_forall fun coords ↦ ?_
      by_cases hx : coords.1 ∈ ⋃ index ∈ leftIndices, lc index
      · by_cases hz : coords.2 ∈ ⋃ index ∈ rightIndices, rc index
        · obtain ⟨first, hfirst, hxi⟩ := mem_iUnion₂.mp hx
          obtain ⟨second, hsecond, hzj⟩ := mem_iUnion₂.mp hz
          have hcell : coords ∈ cells (first, second) := ⟨hxi, hzj⟩
          have hmem : coords ∈ ⋃ pair ∈ pairs, cells pair :=
            mem_iUnion₂.mpr ⟨(first, second), Finset.mem_product.mpr ⟨hfirst, hsecond⟩, hcell⟩
          exact (indicator_of_mem hmem _).symm
        · have hzero : kernel line coords = 0 := by
            simp [kernel, lowBandKernel,
              verticalFourierInv_eq_zero (lowBandWindow_zero hrightSupport hz)]
          simp [hzero, indicator_apply]
      · have hzero : kernel line coords = 0 := by
          simp [kernel, lowBandKernel,
            verticalFourierInv_eq_zero (lowBandWindow_zero hleftSupport hx)]
        simp [hzero, indicator_apply]
    rw [heq]
    apply integral_biUnion_finset pairs (fun pair _ ↦ hcells pair) hdisjoint
    intro pair hpair
    obtain ⟨hx, hz⟩ := Finset.mem_product.mp hpair
    have hdom := ((integrable_lowBandMass hleftInt).mul_prod
      (integrable_lowBandMass hrightInt)).const_mul (4 * bound)
    refine hdom.integrableOn.mono'
      ((hkernel.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
    rw [ae_restrict_iff' (hcells pair)]
    refine Eventually.of_forall fun coords hcoords ↦
      (norm_lowBandKernel_le left right line coords).trans ?_
    calc
      _ ≤ bound * (2 * lowBandMass left coords.1) * (2 * lowBandMass right coords.2) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (hgap _ hx _ hz _ hcoords.1 _ hcoords.2)
          (mul_nonneg (by norm_num) (lowBandMass_nonneg _ _)))
          (mul_nonneg (by norm_num) (lowBandMass_nonneg _ _))
      _ = _ := by ring
  calc
    _ ≤ ∫⁻ line, ∑ pair ∈ pairs, ‖term pair line‖ₑ :=
      lintegral_mono fun line ↦ by rw [hsum]; exact enorm_sum_le _ _
    _ = _ := by
      rw [lintegral_finsetSum pairs (fun pair _ ↦ (hterm pair).enorm)]
      simp only [hlocal, lc, rc, pairs]

private theorem horizontallySupported_eq_zero_of_not_nonempty {input : ℝ × ℝ → ℂ}
    {window : Set ℝ} (hsupport : HorizontallySupported input window) (hempty : ¬window.Nonempty) :
    input =ᵐ[volume] 0 :=
  Eventually.mono hsupport fun point hp ↦ hp fun hmem ↦ hempty ⟨point.1, hmem⟩

private theorem lintegral_enorm_congr_ae {left right : ℝ × ℝ → ℂ} (heq : left =ᵐ[volume] right) :
    (∫⁻ line, ‖left line‖ₑ) = ∫⁻ line, ‖right line‖ₑ :=
  lintegral_congr_ae (heq.mono fun _ hp ↦ congrArg (fun value : ℂ ↦ ‖value‖ₑ) hp)

private theorem lowBandGrid_bounded (anchor : ℝ) (indices : Finset ℤ) :
    Bornology.IsBounded (⋃ index ∈ indices, shearCell (shearCellCenter anchor index)) :=
  (Bornology.isBounded_biUnion_finset indices).mpr fun _ _ ↦ Metric.isBounded_Ico _ _

private theorem lowBandLocalize_support {spectrum : ℝ × ℝ → ℂ} {window cell : Set ℝ} {radius : ℝ}
    (hsupport : Function.support spectrum ⊆ {point | point.1 ∈ window ∧
      |point.2| ∈ Icc (radius / 2) (2 * radius)}) :
    Function.support ((Prod.fst ⁻¹' cell).indicator spectrum) ⊆ {point | point.1 ∈ cell ∧
      |point.2| ∈ Icc (radius / 2) (2 * radius)} := by
  intro point hp
  have hcell : point ∈ Prod.fst ⁻¹' cell := support_indicator_subset hp
  rw [Function.mem_support, indicator_of_mem hcell] at hp
  exact ⟨hcell, (hsupport hp).2⟩

theorem lintegral_norm_shearProjectionDoubleDifference_le_of_low_bands
    (upper : ℝ) : ∃ constant : ℝ≥0∞, constant < ∞ ∧
      ∀ {leftWindow rightWindow : Set ℝ},
        IsSeparated leftWindow rightWindow 1 upper →
        ∀ {left right : ℝ × ℝ → ℂ},
          HorizontallySupported left leftWindow → HorizontallySupported right rightWindow →
          MemLp left 2 volume → MemLp right 2 volume →
          ∀ {leftRadius rightRadius : ℝ}, 0 < leftRadius → leftRadius ≤ 1 →
            0 < rightRadius → rightRadius ≤ 1 →
            VerticallyBandLimited left leftRadius → VerticallyBandLimited right rightRadius →
            (∫⁻ line : ℝ × ℝ, ‖shearProjectionDoubleDifference 1 left right line‖ₑ) ≤
              constant * ENNReal.ofReal (Real.sqrt (leftRadius * rightRadius)) *
                eLpNorm left 2 volume * eLpNorm right 2 volume := by
  classical
  obtain ⟨coefficientBound, hc, hcoeff⟩ := exists_lowBandCoefficient_bound
  obtain ⟨indices, hcover⟩ := exists_finset_Ico_cover_of_subset_Icc (radius := upper - 1)
    (by norm_num : (0 : ℝ) < 1 / 16)
  let cellConstant := ENNReal.ofReal (4 * (upper + 2) * coefficientBound ^ 2 *
    ∑' index : ℤ × ℤ, lowBandDecay index.1 * lowBandDecay index.2)
  let count : ℝ≥0∞ := ↑(indices ×ˢ indices).card
  refine ⟨count * cellConstant, ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top,
    ?_⟩
  intro leftWindow rightWindow hsep left right hleftSupport hrightSupport hleft hright
    leftRadius rightRadius hleftRadius hleftSmall hrightRadius hrightSmall hleftBand hrightBand
  by_cases hleftWin : leftWindow.Nonempty
  · by_cases hrightWin : rightWindow.Nonempty
    · obtain ⟨leftAnchor, hleftAnchor⟩ := hleftWin
      obtain ⟨rightAnchor, hrightAnchor⟩ := hrightWin
      obtain ⟨hleftSub, hrightSub⟩ := lowBandWindow_subset_Icc hsep hleftAnchor hrightAnchor
      let lc (index : ℤ) := shearCell (shearCellCenter leftAnchor index)
      let rc (index : ℤ) := shearCell (shearCellCenter rightAnchor index)
      let leftIndices := indices.filter fun index ↦ (lc index ∩ leftWindow).Nonempty
      let rightIndices := indices.filter fun index ↦ (rc index ∩ rightWindow).Nonempty
      let leftUnion := ⋃ index ∈ leftIndices, lc index
      let rightUnion := ⋃ index ∈ rightIndices, rc index
      have hleftCover : leftWindow ⊆ leftUnion :=
        subset_iUnion_shearCell_filter hleftSub
          (by simpa only [shearCell_shearCellCenter] using hcover leftAnchor)
      have hrightCover : rightWindow ⊆ rightUnion :=
        subset_iUnion_shearCell_filter hrightSub
          (by simpa only [shearCell_shearCellCenter] using hcover rightAnchor)
      have hleftUnion : MeasurableSet leftUnion :=
        Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ico
      have hrightUnion : MeasurableSet rightUnion :=
        Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ico
      obtain ⟨leftSpec, hleftMeas, hleftInt, hleftLp, hleftRel, hleftSpec, hleftEq⟩ :=
        hleftBand.exists_measurable_spectrum hleft.aestronglyMeasurable hleftUnion
          (lowBandGrid_bounded leftAnchor leftIndices)
          (hleftSupport.mono hleftCover)
      obtain ⟨rightSpec, hrightMeas, hrightInt, hrightLp, hrightRel, hrightSpec, hrightEq⟩ :=
        hrightBand.exists_measurable_spectrum hright.aestronglyMeasurable hrightUnion
          (lowBandGrid_bounded rightAnchor rightIndices)
          (hrightSupport.mono hrightCover)
      have hcenter {first second : ℤ} (hfirst : first ∈ leftIndices)
          (hsecond : second ∈ rightIndices) :
          (7 / 8 : ℝ) ≤ shearCellCenter rightAnchor second - shearCellCenter leftAnchor first ∧
            shearCellCenter rightAnchor second - shearCellCenter leftAnchor first + 1 ≤
              upper + 2 :=
        lowBand_retained_centers hsep (Finset.mem_filter.mp hfirst).2
          (Finset.mem_filter.mp hsecond).2
      have hgap (first : ℤ) (hfirst : first ∈ leftIndices) (second : ℤ)
          (hsecond : second ∈ rightIndices) : ∀ x ∈ lc first, ∀ z ∈ rc second,
            |z - x| ≤ upper + 2 :=
        (lowBandCell_geometry (hcenter hfirst hsecond).1 (hcenter hfirst hsecond).2).2.2.2.2
      have hrep := shearProjectionDoubleDifference_congr_ae 1 hleftEq hrightEq
      rw [lintegral_enorm_congr_ae hrep]
      have hpart := lintegral_lowBand_partition_le hleftMeas hrightMeas hleftInt hrightInt
        (leftAnchor := leftAnchor) (rightAnchor := rightAnchor)
        (leftIndices := leftIndices) (rightIndices := rightIndices)
        (fun _ hp ↦ (hleftSpec hp).1) (fun _ hp ↦ (hrightSpec hp).1) hgap
      refine hpart.trans ?_
      let size := cellConstant * ENNReal.ofReal (Real.sqrt (leftRadius * rightRadius)) *
        eLpNorm left 2 volume * eLpNorm right 2 volume
      refine (Finset.sum_le_sum (g := fun _ ↦ size) ?_).trans ?_
      · intro pair hpair
        obtain ⟨hfirst, hsecond⟩ := Finset.mem_product.mp hpair
        have hlc : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' lc pair.1) :=
          measurable_fst measurableSet_Ico
        have hrc : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' rc pair.2) :=
          measurable_fst measurableSet_Ico
        have hlocal := lintegral_lowBandCell_le hc hcoeff (hcenter hfirst hsecond).1
          (hcenter hfirst hsecond).2 (hleftMeas.indicator hlc) (hrightMeas.indicator hrc)
          (hleftInt.indicator hlc) (hrightInt.indicator hrc) (hleftLp.indicator hlc)
          (hrightLp.indicator hrc) hleftRadius hleftSmall hrightRadius hrightSmall
          (lowBandLocalize_support hleftSpec) (lowBandLocalize_support hrightSpec)
        have hnormL := (eLpNorm_indicator_le (p := 2) (μ := volume)
          (s := (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' lc pair.1) leftSpec).trans_eq
          (hleftRel.eLpNorm_eq hleft.aestronglyMeasurable hleftMeas.aestronglyMeasurable)
        have hnormR := (eLpNorm_indicator_le (p := 2) (μ := volume)
          (s := (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' rc pair.2) rightSpec).trans_eq
          (hrightRel.eLpNorm_eq hright.aestronglyMeasurable hrightMeas.aestronglyMeasurable)
        exact hlocal.trans (mul_le_mul' (mul_le_mul' le_rfl hnormL) hnormR)
      · have hsubset : leftIndices ×ˢ rightIndices ⊆ indices ×ˢ indices := by
          intro pair hp
          obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
          exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hr).1⟩
        change (∑ _ ∈ leftIndices ×ˢ rightIndices, size) ≤ _
        rw [Finset.sum_const, nsmul_eq_mul]
        calc
          _ ≤ count * size := mul_le_mul' (by
            dsimp only [count]
            exact_mod_cast Finset.card_le_card hsubset) le_rfl
          _ = _ := by simp only [size, mul_assoc]
    · have hz := horizontallySupported_eq_zero_of_not_nonempty hrightSupport hrightWin
      rw [lintegral_enorm_congr_ae (shearProjectionDoubleDifference_congr_ae 1 (left := left)
        EventuallyEq.rfl hz)]
      simp [shearProjectionDoubleDifference]
  · have hz := horizontallySupported_eq_zero_of_not_nonempty hleftSupport hleftWin
    rw [lintegral_enorm_congr_ae (shearProjectionDoubleDifference_congr_ae 1 (right := right)
      hz EventuallyEq.rfl)]
    simp [shearProjectionDoubleDifference]

end Erdos352
