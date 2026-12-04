module

public import Erdos352.Analysis.Fourier.ShearProjection.BilinearKernel
public import Erdos352.Analysis.Fourier.ShearProjection.Plancherel

import Erdos352.Analysis.Fourier.ShearProjection.FrequencyCoordinates
import Erdos352.Analysis.Fourier.ShearProjection.KernelFourier
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace Erdos352

private theorem integral_shearSpectrum_phase (phase : Fin 3)
    {left right leftCutoff rightCutoff : ℝ × ℝ → ℂ}
    (hleft : Measurable left) (hright : Measurable right)
    (hleftCutoff : ∀ point ∈ support left, leftCutoff (point.2 * point.1, point.2) = 1)
    (hrightCutoff : ∀ point ∈ support right, rightCutoff (point.2 * point.1, point.2) = 1)
    (hint : Integrable (fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦
      phasedShearSymbol phase leftCutoff rightCutoff pair *
        (shearProjectionSpectrum left pair.1 * shearProjectionSpectrum right pair.2)))
    (line : ℝ × ℝ) :
    (∫ output : ℝ × ℝ, inverseShearPhase line output * phasedShearConvolution phase
      leftCutoff rightCutoff (shearProjectionSpectrum left)
      (shearProjectionSpectrum right) output) =
    ∫ pair : (ℝ × ℝ) × (ℝ × ℝ), ((pair.2.1 - pair.1.1 : ℝ) : ℂ) *
      reciprocalShearPhase (![pair.1.2 + pair.2.2, pair.1.2, pair.2.2] phase)
        (pair.2.1 - pair.1.1) *
      inverseShearPhase line
        ((pair.1.2 * pair.1.1, pair.1.2) + (pair.2.2 * pair.2.1, pair.2.2)) *
      (left pair.1 * right pair.2) := by
  rw [integral_inverseShearPhase_mul_phasedShearConvolution _ _ _ _ _ _ hint]
  let weight (pair : (ℝ × ℝ) × (ℝ × ℝ)) := ((pair.2.1 - pair.1.1 : ℝ) : ℂ) *
    reciprocalShearPhase (![pair.1.2 + pair.2.2, pair.1.2, pair.2.2] phase) (pair.2.1 - pair.1.1) *
    inverseShearPhase line
      ((pair.1.2 * pair.1.1, pair.1.2) + (pair.2.2 * pair.2.1, pair.2.2))
  have hnum : Measurable (fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ![pair.1.2 + pair.2.2, pair.1.2, pair.2.2] phase) := by
    fin_cases phase <;> first
    | exact measurable_fst.snd.add measurable_snd.snd
    | exact measurable_fst.snd
    | exact measurable_snd.snd
  have hweight : Measurable weight := by
    unfold weight reciprocalShearPhase inverseShearPhase
    fun_prop
  rw [← integral_mul_shearProjectionSpectrum_prod hleft hright hweight]
  apply integral_congr_ae
  filter_upwards with pair
  by_cases hfirst : shearProjectionSpectrum left pair.1 = 0
  · simp [hfirst]
  by_cases hsecond : shearProjectionSpectrum right pair.2 = 0
  · simp [hsecond]
  have hfirstFreq : pair.1.2 ≠ 0 := by
    intro hz
    exact hfirst (by simp [shearProjectionSpectrum, hz])
  have hsecondFreq : pair.2.2 ≠ 0 := by
    intro hz
    exact hsecond (by simp [shearProjectionSpectrum, hz])
  have hleftNZ : (pair.1.1 / pair.1.2, pair.1.2) ∈ support left := by
    intro hz
    exact hfirst (by simp [shearProjectionSpectrum, hz])
  have hrightNZ : (pair.2.1 / pair.2.2, pair.2.2) ∈ support right := by
    intro hz
    exact hsecond (by simp [shearProjectionSpectrum, hz])
  simp only [weight, phasedShearSymbol, mul_div_cancel₀ _ hfirstFreq,
    mul_div_cancel₀ _ hsecondFreq]
  have hleftOne := hleftCutoff _ hleftNZ
  have hrightOne := hrightCutoff _ hrightNZ
  simp only [mul_div_cancel₀ _ hfirstFreq, mul_div_cancel₀ _ hsecondFreq] at hleftOne hrightOne
  rw [hleftOne, hrightOne, mul_one, mul_one]
  unfold inverseShearPhase
  rw [← Complex.exp_add]
  rw [show (2 * Real.pi * (pair.1.1 * line.1 + pair.1.2 * line.2) : ℝ) * Complex.I +
      (2 * Real.pi * (pair.2.1 * line.1 + pair.2.2 * line.2) : ℝ) * Complex.I =
      (2 * Real.pi * ((pair.1 + pair.2).1 * line.1 + (pair.1 + pair.2).2 * line.2) : ℝ) *
        Complex.I by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring]
  ring

private theorem integrable_phasedShearSymbol_mul_prod (phase : Fin 3)
    {left right leftCutoff rightCutoff : ℝ × ℝ → ℂ}
    (hleft : Integrable left) (hright : Integrable right)
    (hcompact : HasCompactSupport (phasedShearSymbol phase leftCutoff rightCutoff))
    (hcontinuous : Continuous (phasedShearSymbol phase leftCutoff rightCutoff)) :
    Integrable (fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦
      phasedShearSymbol phase leftCutoff rightCutoff pair * (left pair.1 * right pair.2)) := by
  obtain ⟨bound, hbound⟩ := hcompact.norm.isCompact_range hcontinuous.norm |>.bddAbove
  have hprod := hleft.mul_prod hright
  refine (hprod.const_mul ((max bound 0 : ℝ) : ℂ)).mono
    (hcontinuous.measurable.aestronglyMeasurable.mul hprod.aestronglyMeasurable)
    (ae_of_all _ fun pair ↦ ?_)
  change ‖phasedShearSymbol phase leftCutoff rightCutoff pair * (left pair.1 * right pair.2)‖ ≤
    ‖((max bound 0 : ℝ) : ℂ) * (left pair.1 * right pair.2)‖
  have hnonneg : 0 ≤ max bound 0 := le_max_right _ _
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact mul_le_mul_of_nonneg_right ((hbound (mem_range_self pair)).trans (le_max_left _ _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem integral_inverseShearPhase_mul_phasedShearConvolution_eq_of_cutoffs
    (phase : Fin 3) {left right leftCutoff rightCutoff : ℝ × ℝ → ℂ}
    (hleft : Measurable left) (hright : Measurable right)
    (hleftInt : Integrable left) (hrightInt : Integrable right)
    (hleftOne : ∀ point ∈ support left, leftCutoff (point.2 * point.1, point.2) = 1)
    (hrightOne : ∀ point ∈ support right, rightCutoff (point.2 * point.1, point.2) = 1)
    (hcompact : HasCompactSupport (phasedShearSymbol phase leftCutoff rightCutoff))
    (hcontinuous : Continuous (phasedShearSymbol phase leftCutoff rightCutoff))
    (line : ℝ × ℝ) :
    (∫ output : ℝ × ℝ, inverseShearPhase line output * phasedShearConvolution phase
      leftCutoff rightCutoff (shearProjectionSpectrum left)
      (shearProjectionSpectrum right) output) =
    ∫ pair : (ℝ × ℝ) × (ℝ × ℝ), ((pair.2.1 - pair.1.1 : ℝ) : ℂ) *
      reciprocalShearPhase (![pair.1.2 + pair.2.2, pair.1.2, pair.2.2] phase)
        (pair.2.1 - pair.1.1) *
      inverseShearPhase line
        ((pair.1.2 * pair.1.1, pair.1.2) + (pair.2.2 * pair.2.1, pair.2.2)) *
      (left pair.1 * right pair.2) := by
  have hleftPlanar := (integrable_shearProjectionSpectrum_iff hleft).mpr hleftInt
  have hrightPlanar := (integrable_shearProjectionSpectrum_iff hright).mpr hrightInt
  exact integral_shearSpectrum_phase phase hleft hright hleftOne hrightOne
    (integrable_phasedShearSymbol_mul_prod phase hleftPlanar hrightPlanar hcompact
      hcontinuous) line

theorem integral_inverseShearPhase_mul_phasedShearConvolution_eq_kernel_of_cutoffs
    (phase : Fin 3) {left right leftCutoff rightCutoff : ℝ × ℝ → ℂ}
    (hleft : Measurable left) (hright : Measurable right)
    (hleftInt : Integrable left) (hrightInt : Integrable right)
    (hleftCompact : HasCompactSupport leftCutoff) (hrightCompact : HasCompactSupport rightCutoff)
    (hleftSmooth : ContDiff ℝ ∞ leftCutoff) (hrightSmooth : ContDiff ℝ ∞ rightCutoff)
    (hleftBand : ∀ point ∈ tsupport leftCutoff, point.2 ≠ 0)
    (hrightBand : ∀ point ∈ tsupport rightCutoff, point.2 ≠ 0)
    (hgap : ∀ first ∈ tsupport leftCutoff, ∀ second ∈ tsupport rightCutoff,
      second.1 / second.2 - first.1 / first.2 ≠ 0) (line : ℝ × ℝ) :
    (∫ output : ℝ × ℝ, inverseShearPhase line output * phasedShearConvolution phase
      leftCutoff rightCutoff (shearProjectionSpectrum left)
      (shearProjectionSpectrum right) output) =
    ∫ shift : (ℝ × ℝ) × (ℝ × ℝ), phasedShearKernel phase leftCutoff rightCutoff shift *
      (∫ freq : ℝ × ℝ, shearProjectionSpectrum left freq *
        inverseShearPhase (line - shift.1) freq) *
      (∫ freq : ℝ × ℝ, shearProjectionSpectrum right freq *
        inverseShearPhase (line - shift.2) freq) := by
  obtain ⟨hcompact, hsmooth⟩ := hasCompactSupport_contDiff_phasedShearSymbol phase
    hleftCompact hrightCompact hleftSmooth hrightSmooth hleftBand hrightBand hgap
  obtain ⟨hkernel, hinv⟩ := integrable_phasedShearKernel_and_inversion phase
    leftCutoff rightCutoff hcompact hsmooth
  exact integral_inverseShearPhase_mul_phasedShearConvolution_eq_kernel phase
    leftCutoff rightCutoff ((integrable_shearProjectionSpectrum_iff hleft).mpr hleftInt)
    ((integrable_shearProjectionSpectrum_iff hright).mpr hrightInt) line hkernel hinv

end Erdos352
