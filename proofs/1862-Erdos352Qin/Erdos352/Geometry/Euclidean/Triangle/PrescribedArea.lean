module

public import Erdos352.Geometry.Euclidean.Triangle.Area
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Probability.Notation

import Erdos352.Analysis.Fourier.IndicatorEnergy
import Erdos352.Analysis.GeometricMeasure.PlaneCoordinates
import Erdos352.Analysis.GeometricMeasure.TriangleIncidenceEnergy
import Erdos352.Analysis.Integration.CompactApproximation
import Erdos352.Analysis.Integration.DyadicRectangles
import Mathlib.Topology.MetricSpace.Bounded

public section

open scoped ENNReal EuclideanGeometry ProbabilityTheory
open MeasureTheory Set

namespace EuclideanGeometry

open Erdos352 in
theorem volume_le_of_forall_abs_triangleArea_ne :
    ∃ constant > (0 : ℝ), ∀ area > (0 : ℝ), ∀ region : Set ℝ²,
      NullMeasurableSet region volume →
      (∀ ⦃first second third⦄, first ∈ region → second ∈ region → third ∈ region →
        |triangleArea first second third| ≠ area) →
      volume region ≤ ENNReal.ofReal (constant * area) := by
  obtain ⟨constant, hconstant, hincidence⟩ :=
    volume_inter_mul_le_verticalEnergy_of_forall_abs_triangleArea_ne 4
  let weightBound := ENNReal.ofReal (2 * (1 - (2 : ℝ) ^ (-(1 / 100 : ℝ)))⁻¹)
  let coefficient := 2 * (constant * (2 * weightBound))
  have hcoefficient : coefficient ≠ ∞ := by
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hconstant.ne
      (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top))
  refine ⟨2 * (coefficient.toReal + 1), by positivity, ?_⟩
  intro area harea region hregion havoid
  apply hregion.measure_le_of_forall_isCompact_subset
  intro compact hsubset hcompact
  let pulled := planeEquiv ⁻¹' compact
  have hpulled : IsCompact pulled := by
    simpa only [pulled, preimage, planeEquiv_apply] using isCompact_preimage_planePoint hcompact
  have hvolume : volume pulled = volume compact :=
    measurePreserving_planeEquiv.measure_preimage hcompact.measurableSet.nullMeasurableSet
  rw [← hvolume]
  by_cases hzero : volume pulled = 0
  · rw [hzero]
    exact zero_le
  let shift := 2 * area
  have hshift : 0 < shift := by positivity
  have hshiftArea : shift / 2 = area := by dsimp only [shift]; ring
  have havoidPulled ⦃first second third : ℝ × ℝ⦄ (hfirst : first ∈ pulled)
      (hsecond : second ∈ pulled) (hthird : third ∈ pulled) :
      |triangleArea (planePoint first) (planePoint second) (planePoint third)| ≠ shift / 2 := by
    rw [hshiftArea, ← planeEquiv_apply, ← planeEquiv_apply, ← planeEquiv_apply]
    exact havoid (hsubset hfirst) (hsubset hsecond) (hsubset hthird)
  let sectionSet (scale index : ℤ) := pulled ∩ Prod.fst ⁻¹' dyadicInterval scale index
  let energy (scale index : ℤ) := verticalEnergy shift (2 ^ scale)
    ((sectionSet scale index).indicator (fun _ ↦ (1 : ℂ)))
  have henergySum : (∑' scale : ℤ, ∑' index : ℤ, energy scale index) ≤
      weightBound * volume pulled := by
    have hscaleSum (scale : ℤ) : (∑' index : ℤ, energy scale index) =
        verticalEnergy shift (2 ^ scale) (pulled.indicator (fun _ ↦ (1 : ℂ))) := by
      simpa only [energy, sectionSet, indicator_indicator, inter_comm] using
        tsum_verticalEnergy_indicator_dyadicInterval shift scale
          (pulled.indicator (fun _ ↦ (1 : ℂ)))
    simpa only [hscaleSum] using
      tsum_verticalEnergy_zpow_indicator_le hpulled.measurableSet hpulled.measure_lt_top hshift.le
  have hbounded (scale index : ℤ) : Bornology.IsBounded (dyadicInterval scale index) :=
    Metric.isBounded_Ico _ _
  let Pairs := {pair : ℤ × ℤ × ℤ // IsSeparatedDyadicPair pair.2.1 pair.2.2}
  have hpair (indices : Pairs) :
      volume (sectionSet indices.val.1 indices.val.2.1) *
          volume (sectionSet indices.val.1 indices.val.2.2) ≤
        (constant * ENNReal.ofReal shift) *
          ((energy indices.val.1 indices.val.2.1).rpow (1 / 2) *
            (energy indices.val.1 indices.val.2.2).rpow (1 / 2)) := by
    simpa only [mul_assoc] using hincidence pulled hpulled shift (2 ^ indices.val.1)
      hshift (zpow_pos two_pos _) havoidPulled
      (dyadicInterval indices.val.1 indices.val.2.1) (dyadicInterval indices.val.1 indices.val.2.2)
      (measurableSet_dyadicInterval _ _) (measurableSet_dyadicInterval _ _)
      (hbounded _ _) (hbounded _ _) (isSeparated_dyadicInterval_pair indices.property _)
  have hproduct : volume pulled * volume pulled ≤
      (coefficient * ENNReal.ofReal shift) * volume pulled := calc
    volume pulled * volume pulled = 2 * (∑' indices : Pairs,
        volume (sectionSet indices.val.1 indices.val.2.1) *
          volume (sectionSet indices.val.1 indices.val.2.2)) :=
      (two_mul_tsum_volume_inter_dyadicInterval_prod hpulled.measurableSet).symm
    _ ≤ 2 * ((constant * ENNReal.ofReal shift) * ∑' indices : Pairs,
        (energy indices.val.1 indices.val.2.1).rpow (1 / 2) *
          (energy indices.val.1 indices.val.2.2).rpow (1 / 2)) := by
      rw [← ENNReal.tsum_mul_left (a := constant * ENNReal.ofReal shift)]
      exact mul_le_mul_right (ENNReal.tsum_le_tsum hpair) 2
    _ ≤ 2 * ((constant * ENNReal.ofReal shift) * (2 * (weightBound * volume pulled))) :=
      mul_le_mul_right (mul_le_mul_right
        ((tsum_rpow_mul_rpow_of_isSeparatedDyadicPair_le energy).trans
          (mul_le_mul_right henergySum 2)) _) 2
    _ = _ := by dsimp only [coefficient]; ac_rfl
  have hcancel := (ENNReal.mul_le_mul_iff_left hzero hpulled.measure_lt_top.ne).mp hproduct
  calc
    volume pulled ≤ coefficient * ENNReal.ofReal shift := hcancel
    _ = ENNReal.ofReal (coefficient.toReal * shift) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hcoefficient]
    _ ≤ ENNReal.ofReal (2 * (coefficient.toReal + 1) * area) := by
      apply ENNReal.ofReal_le_ofReal
      dsimp only [shift]
      nlinarith

theorem exists_triangle_of_volume_ge :
    ∃ threshold > (0 : ℝ), ∀ region : Set ℝ², MeasurableSet region →
      ℙ region ≥ threshold.toEReal → ∃ triangle : Affine.Triangle ℝ ℝ²,
        (∀ vertex : Fin 3, triangle.points vertex ∈ region) ∧
        triangleArea (triangle.points 0) (triangle.points 1) (triangle.points 2) = 1 := by
  obtain ⟨constant, hconstant, hbound⟩ := volume_le_of_forall_abs_triangleArea_ne
  refine ⟨constant + 1, by positivity, ?_⟩
  intro region hregion hvolume
  by_contra hmissing
  have hbuild (first second third : ℝ²) (hfirst : first ∈ region) (hsecond : second ∈ region)
      (hthird : third ∈ region) (harea : triangleArea first second third = 1) : False := by
    apply hmissing
    refine ⟨⟨![first, second, third], affineIndependent_of_triangleArea_ne_zero
      (harea.symm ▸ one_ne_zero)⟩, ?_, ?_⟩
    · intro vertex
      fin_cases vertex
      · exact hfirst
      · exact hsecond
      · exact hthird
    · exact harea
  have havoid ⦃first second third : ℝ²⦄ (hfirst : first ∈ region) (hsecond : second ∈ region)
      (hthird : third ∈ region) : |triangleArea first second third| ≠ 1 := by
    intro habs
    by_cases hsign : 0 ≤ triangleArea first second third
    · exact hbuild first second third hfirst hsecond hthird ((abs_of_nonneg hsign).symm.trans habs)
    · exact hbuild second first third hsecond hfirst hthird
        ((triangleArea_swap first second third).trans ((abs_of_neg (lt_of_not_ge hsign)).symm.trans
          habs))
  have hle : volume region ≤ ENNReal.ofReal constant := by
    simpa only [mul_one] using hbound 1 one_pos region hregion.nullMeasurableSet havoid
  have hle' : (ℙ region : EReal) ≤ constant.toEReal := by
    simpa only [EReal.coe_ennreal_ofReal, max_eq_left hconstant.le] using
      EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle
  exact (not_lt_of_ge hvolume) (hle'.trans_lt (EReal.coe_lt_coe (lt_add_one constant)))

end EuclideanGeometry
