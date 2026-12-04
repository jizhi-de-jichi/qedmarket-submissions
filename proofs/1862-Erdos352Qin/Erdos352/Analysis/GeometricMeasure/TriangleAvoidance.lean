module

public import Erdos352.Analysis.Fourier.ShearProjection.Defs
public import Erdos352.Analysis.GeometricMeasure.PlaneCoordinates
public import Erdos352.Analysis.GeometricMeasure.TriangleIncidence

public section

open scoped EuclideanGeometry ENNReal
open MeasureTheory Set

namespace Erdos352

theorem shiftedShearIntersection_eq_zero_of_mem_affineLinePoint
    {region : Set ℝ²} {left right : Set (ℝ × ℝ)} (hleft : MapsTo planePoint left region)
    (hright : MapsTo planePoint right region) {shift : ℝ} (hshift : 0 ≤ shift)
    (havoid : ∀ ⦃first second third⦄, first ∈ region → second ∈ region → third ∈ region →
      |EuclideanGeometry.triangleArea first second third| ≠ shift / 2)
    {line : ℝ × ℝ} {coord : ℝ} (hline : affineLinePoint line coord ∈ region) :
    shiftedShearIntersection shift left right line = 0 := by
  unfold shiftedShearIntersection
  refine (lintegral_congr fun abscissae ↦ ?_).trans lintegral_zero
  dsimp only
  by_cases horder : abscissae.1 < abscissae.2
  · refine indicator_of_notMem ?_ _
    rintro ⟨hfirst, hsecond⟩
    apply havoid (hleft hfirst) (hright hsecond) hline
    change |EuclideanGeometry.triangleArea
      (shiftedLinePoint line abscissae.1 (shift / (abscissae.2 - abscissae.1)))
      (shiftedLinePoint line abscissae.2 (shift / (abscissae.2 - abscissae.1)))
      (affineLinePoint line coord)| = shift / 2
    rw [triangleArea_affineLinePoint_eq horder, abs_of_nonneg (by positivity)]
  · have hgap : ENNReal.ofReal (abscissae.2 - abscissae.1) = 0 :=
      ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt horder))
    simp [hgap]

private lemma shearProjection_indicator_eq_zero_of_forall_notMem
    {region : Set ℝ²} {piece : Set (ℝ × ℝ)} (hpiece : MapsTo planePoint piece region)
    {line : ℝ × ℝ} (hline : ∀ coord, affineLinePoint line coord ∉ region) :
    shearProjection (piece.indicator (fun _ ↦ (1 : ℂ))) line = 0 := by
  unfold shearProjection
  refine (integral_congr_ae (ae_of_all _ fun coord ↦ ?_)).trans (integral_zero ℝ ℂ)
  refine indicator_of_notMem (fun hmem ↦ hline coord ?_) _
  exact hpiece hmem

theorem lintegral_shiftedShearIntersection_restrict_eq_mul
    {region : Set ℝ²} {left right : Set (ℝ × ℝ)} (hleft : MeasurableSet left)
    (hright : MeasurableSet right) (hleftMap : MapsTo planePoint left region)
    (hrightMap : MapsTo planePoint right region)
    (horder : ∀ ⦃first second⦄, first ∈ left → second ∈ right → first.1 < second.1)
    {shift : ℝ} (hshift : 0 ≤ shift)
    (havoid : ∀ ⦃first second third⦄, first ∈ region → second ∈ region → third ∈ region →
      |EuclideanGeometry.triangleArea first second third| ≠ shift / 2) :
    (∫⁻ line : ℝ × ℝ in {line | shearProjection (left.indicator (fun _ ↦ (1 : ℂ))) line = 0 ∧
        shearProjection (right.indicator (fun _ ↦ (1 : ℂ))) line = 0},
      shiftedShearIntersection shift left right line) = volume left * volume right := by
  let common := {line | shearProjection (left.indicator (fun _ ↦ (1 : ℂ))) line = 0 ∧
    shearProjection (right.indicator (fun _ ↦ (1 : ℂ))) line = 0}
  change (∫⁻ line in common, shiftedShearIntersection shift left right line) = _
  have hleftProjection : Measurable (shearProjection (left.indicator (fun _ ↦ (1 : ℂ)))) :=
    measurable_shearProjection (measurable_const.indicator hleft)
  have hrightProjection : Measurable (shearProjection (right.indicator (fun _ ↦ (1 : ℂ)))) :=
    measurable_shearProjection (measurable_const.indicator hright)
  have hcommon : MeasurableSet common :=
    (hleftProjection (measurableSet_singleton _)).inter
      (hrightProjection (measurableSet_singleton _))
  rw [← lintegral_indicator hcommon]
  refine (lintegral_congr fun line ↦ ?_).trans
    (lintegral_shiftedShearIntersection_eq_mul hleft hright horder shift)
  by_cases hline : line ∈ common
  · exact indicator_of_mem hline _
  · rw [indicator_of_notMem hline]
    by_contra hnonzero
    have hmiss (coord : ℝ) : affineLinePoint line coord ∉ region := fun hmem ↦
      hnonzero ((shiftedShearIntersection_eq_zero_of_mem_affineLinePoint hleftMap hrightMap
        hshift havoid hmem).symm)
    exact hline ⟨shearProjection_indicator_eq_zero_of_forall_notMem hleftMap hmiss,
      shearProjection_indicator_eq_zero_of_forall_notMem hrightMap hmiss⟩

end Erdos352
