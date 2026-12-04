/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.ShearProjection.SquarePartition

import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

public section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace Erdos352

theorem eLpNorm_integral_sub_restrict_unitSquare_le {kernel input : ℝ × ℝ → ℂ}
    (_hkernel : AEStronglyMeasurable kernel volume) (hinput : AEStronglyMeasurable input volume)
    (weight : ℤ × ℤ → ℝ≥0∞) (index : ℤ × ℤ)
    (hbound : ∀ source : ℤ × ℤ, ∀ point ∈ unitSquare index, ∀ offset ∈ unitSquare source,
      ‖kernel (point - offset) * input offset‖ₑ ≤ weight (index - source) * ‖input offset‖ₑ) :
    eLpNorm (fun point ↦ ∫ offset, kernel (point - offset) * input offset) 2
      (volume.restrict (unitSquare index)) ≤
      ∑' source : ℤ × ℤ, weight (index - source) *
        eLpNorm input 2 (volume.restrict (unitSquare source)) := by
  let result := fun point ↦ ∫ offset : ℝ × ℝ, kernel (point - offset) * input offset
  have hmass (source : ℤ × ℤ) : volume.restrict (unitSquare source) univ = 1 := by
    rw [Measure.restrict_apply_univ, volume_unitSquare]
  have hlin (source : ℤ × ℤ) :
      (∫⁻ offset in unitSquare source, ‖input offset‖ₑ) ≤
        eLpNorm input 2 (volume.restrict (unitSquare source)) := by
    rw [← eLpNorm_one_eq_lintegral_enorm]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hinput.restrict).trans_eq ?_
    rw [hmass, ENNReal.one_rpow, mul_one]
  have hpt (point : ℝ × ℝ) (hp : point ∈ unitSquare index) :
      ‖result point‖ₑ ≤ ∑' source : ℤ × ℤ, weight (index - source) *
        eLpNorm input 2 (volume.restrict (unitSquare source)) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hvolume : (volume : Measure (ℝ × ℝ)).restrict (⋃ source, unitSquare source) = volume := by
      rw [iUnion_unitSquare, Measure.restrict_univ]
    calc
      _ = ∑' source : ℤ × ℤ, ∫⁻ offset in unitSquare source,
          ‖kernel (point - offset) * input offset‖ₑ := by
        rw [← lintegral_iUnion measurableSet_unitSquare pairwiseDisjoint_unitSquare, hvolume]
      _ ≤ _ := ?_
    apply ENNReal.tsum_le_tsum
    intro source
    have hs : AEMeasurable (fun offset : ℝ × ℝ ↦ ‖input offset‖ₑ)
        (volume.restrict (unitSquare source)) := hinput.restrict.enorm
    refine (setLIntegral_mono' (measurableSet_unitSquare source) (hbound source point hp)).trans ?_
    rw [lintegral_const_mul'' _ hs]
    exact mul_le_mul_right (hlin source) _
  have hAE : ∀ᵐ point ∂volume.restrict (unitSquare index),
      ‖result point‖ₑ ≤ ∑' source : ℤ × ℤ, weight (index - source) *
        eLpNorm input 2 (volume.restrict (unitSquare source)) :=
    (ae_restrict_mem (measurableSet_unitSquare index)).mono hpt
  have hnorm := eLpNorm_le_of_ae_enorm_bound (p := 2) hAE
  simpa only [hmass, ENNReal.one_rpow, smul_eq_mul, mul_one] using hnorm

end Erdos352
