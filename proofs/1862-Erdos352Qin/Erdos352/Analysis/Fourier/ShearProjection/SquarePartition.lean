/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.ShearProjection.Modulation

import Erdos352.Analysis.Integration.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

public section

open Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace Erdos352

theorem measurableSet_unitSquare (index : ℤ × ℤ) : MeasurableSet (unitSquare index) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem volume_unitSquare (index : ℤ × ℤ) : volume (unitSquare index) = 1 := by
  simp [unitSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]

theorem lintegral_unitSquare_le_eLpNorm {Codomain : Type*} [TopologicalSpace Codomain]
    [ContinuousENorm Codomain] (output : ℝ × ℝ → Codomain)
    (houtput : AEStronglyMeasurable output volume) (gridPoint : ℤ × ℤ) :
    (∫⁻ line in unitSquare gridPoint, ‖output line‖ₑ) ≤ eLpNorm output 2 volume := by
  have : IsProbabilityMeasure (volume.restrict (unitSquare gridPoint)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitSquare]⟩
  calc
    (∫⁻ line in unitSquare gridPoint, ‖output line‖ₑ) =
        eLpNorm output 1 (volume.restrict (unitSquare gridPoint)) :=
      eLpNorm_one_eq_lintegral_enorm.symm
    _ ≤ eLpNorm output 2 (volume.restrict (unitSquare gridPoint)) :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) houtput.restrict
    _ ≤ eLpNorm output 2 volume := eLpNorm_mono_measure output Measure.restrict_le_self

theorem iUnion_unitSquare : (⋃ index : ℤ × ℤ, unitSquare index) = univ := by
  apply eq_univ_of_forall
  intro point
  exact mem_iUnion.mpr ⟨(⌊point.1⌋, ⌊point.2⌋), Int.floor_eq_iff.mp rfl, Int.floor_eq_iff.mp rfl⟩

theorem pairwiseDisjoint_unitSquare : Pairwise (Disjoint on unitSquare) := by
  intro left right hne
  apply disjoint_left.mpr
  intro point hleft hright
  exact hne (Prod.ext ((Int.floor_eq_iff.mpr hleft.1).symm.trans (Int.floor_eq_iff.mpr hright.1))
    ((Int.floor_eq_iff.mpr hleft.2).symm.trans (Int.floor_eq_iff.mpr hright.2)))

theorem tsum_eLpNorm_restrict_unitSquare_sq {input : ℝ × ℝ → ℂ}
    (hinput : AEStronglyMeasurable input volume) :
    (∑' index : ℤ × ℤ, eLpNorm input 2 (volume.restrict (unitSquare index)) ^ 2) =
      eLpNorm input 2 volume ^ 2 := by
  simp_rw [← lintegral_sq_enorm_eq_eLpNorm_sq hinput.restrict]
  rw [← lintegral_iUnion measurableSet_unitSquare pairwiseDisjoint_unitSquare,
    iUnion_unitSquare, Measure.restrict_univ, lintegral_sq_enorm_eq_eLpNorm_sq hinput]

end Erdos352
