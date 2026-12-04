module

public import Erdos352.Analysis.GeometricMeasure.TriangleAvoidance
public import Erdos352.Analysis.Fourier.VerticalEnergy
public import Erdos352.Analysis.Integration.DyadicIntervals

import Erdos352.Analysis.Fourier.ShearProjection.WeightedEstimate
import Erdos352.Analysis.Fourier.VerticalSpectrum
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Bornology

public section

open scoped EuclideanGeometry ENNReal
open MeasureTheory Set

namespace Erdos352

private lemma shiftedShearIntersection_eq_enorm_of_forall_notMem
    {left right : Set (ℝ × ℝ)} (hleft : MeasurableSet left) (hright : MeasurableSet right)
    {lower upper : ℝ} (hleftBounds : MapsTo Prod.fst left (Icc lower upper))
    (hrightBounds : MapsTo Prod.fst right (Icc lower upper))
    (horder : ∀ ⦃first second⦄, first ∈ left → second ∈ right → first.1 < second.1)
    (shift : ℝ) (line : ℝ × ℝ)
    (hmissLeft : ∀ coord, (coord, line.2 + line.1 * coord) ∉ left)
    (hmissRight : ∀ coord, (coord, line.2 + line.1 * coord) ∉ right) :
    shiftedShearIntersection shift left right line =
      ‖shearProjectionDoubleDifference shift (left.indicator (fun _ ↦ (1 : ℂ)))
        (right.indicator (fun _ ↦ (1 : ℂ))) line‖ₑ := by
  let gap (coords : ℝ × ℝ) := coords.2 - coords.1
  let first (coords : ℝ × ℝ) :=
    (coords.1, line.2 + line.1 * coords.1 - shift / gap coords)
  let second (coords : ℝ × ℝ) :=
    (coords.2, line.2 + line.1 * coords.2 - shift / gap coords)
  let both := {coords | first coords ∈ left ∧ second coords ∈ right}
  let box := Icc lower upper ×ˢ Icc lower upper
  let weight := both.indicator gap
  have hgap : Measurable gap := measurable_snd.sub measurable_fst
  have hdiv : Measurable (fun coords ↦ shift / gap coords) := measurable_const.div hgap
  have hfirst : Measurable first := measurable_fst.prodMk
    ((measurable_const.add (measurable_const.mul measurable_fst)).sub hdiv)
  have hsecond : Measurable second := measurable_snd.prodMk
    ((measurable_const.add (measurable_const.mul measurable_snd)).sub hdiv)
  have hboth : MeasurableSet both := (hfirst hleft).inter (hsecond hright)
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hsubset : both ⊆ box := by
    intro coords hmem
    have hleftCoord := hleftBounds (show first coords ∈ left from hmem.1)
    have hrightCoord := hrightBounds (show second coords ∈ right from hmem.2)
    exact ⟨hleftCoord, hrightCoord⟩
  have hnonneg (coords : ℝ × ℝ) : 0 ≤ weight coords := by
    by_cases hmem : coords ∈ both
    · rw [show weight coords = gap coords from indicator_of_mem hmem _]
      exact sub_nonneg.mpr (horder hmem.1 hmem.2).le
    · rw [show weight coords = 0 from indicator_of_notMem hmem _]
  have hint : Integrable weight volume := by
    have hbound : Integrable (box.indicator (fun _ ↦ |upper - lower|)) volume :=
      (integrable_indicator_iff hbox.measurableSet).2
        (integrableOn_const hbox.measure_lt_top.ne)
    refine hbound.mono (hgap.indicator hboth).aestronglyMeasurable (ae_of_all _ ?_)
    intro coords
    by_cases hmem : coords ∈ both
    · have hgap_nonneg : 0 ≤ gap coords := sub_nonneg.mpr (horder hmem.1 hmem.2).le
      simp only [indicator_of_mem (hsubset hmem), Real.norm_eq_abs, abs_abs,
        show weight coords = gap coords from indicator_of_mem hmem _,
        abs_of_nonneg hgap_nonneg]
      exact (sub_le_sub (hrightBounds hmem.2).2 (hleftBounds hmem.1).1).trans (le_abs_self _)
    · rw [show weight coords = 0 from indicator_of_notMem hmem _, norm_zero]
      exact norm_nonneg _
  have hmass : shiftedShearIntersection shift left right line =
      ENNReal.ofReal (∫ coords, weight coords) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg)]
    unfold shiftedShearIntersection
    refine lintegral_congr fun coords ↦ ?_
    change (left ×ˢ right).indicator (fun _ ↦ ENNReal.ofReal (gap coords))
      (first coords, second coords) = ENNReal.ofReal (weight coords)
    by_cases hmem : coords ∈ both
    · rw [indicator_of_mem (show (first coords, second coords) ∈ left ×ˢ right from hmem),
        show weight coords = gap coords from indicator_of_mem hmem _]
    · rw [indicator_of_notMem (show (first coords, second coords) ∉ left ×ˢ right from hmem),
        show weight coords = 0 from indicator_of_notMem hmem _, ENNReal.ofReal_zero]
  have hdiff : shearProjectionDoubleDifference shift (left.indicator (fun _ ↦ (1 : ℂ)))
      (right.indicator (fun _ ↦ (1 : ℂ))) line = ((∫ coords, weight coords : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    unfold shearProjectionDoubleDifference
    refine integral_congr_ae (ae_of_all _ fun coords ↦ ?_)
    change (gap coords : ℂ) *
      (left.indicator (fun _ ↦ (1 : ℂ)) (first coords) -
        left.indicator (fun _ ↦ (1 : ℂ)) (coords.1, line.2 + line.1 * coords.1)) *
      (right.indicator (fun _ ↦ (1 : ℂ)) (second coords) -
        right.indicator (fun _ ↦ (1 : ℂ)) (coords.2, line.2 + line.1 * coords.2)) =
      (weight coords : ℂ)
    rw [indicator_of_notMem (hmissLeft coords.1), indicator_of_notMem (hmissRight coords.2),
      sub_zero, sub_zero]
    by_cases hl : first coords ∈ left <;> by_cases hr : second coords ∈ right <;>
      simp [weight, both, hl, hr]
  rw [hmass, hdiff, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg]
  exact integral_nonneg hnonneg

theorem volume_mul_le_lintegral_enorm_shearProjectionDoubleDifference
    {region : Set ℝ²} {left right : Set (ℝ × ℝ)} (hleft : MeasurableSet left)
    (hright : MeasurableSet right) (hleftMap : MapsTo planePoint left region)
    (hrightMap : MapsTo planePoint right region)
    {lower upper : ℝ} (hleftBounds : MapsTo Prod.fst left (Icc lower upper))
    (hrightBounds : MapsTo Prod.fst right (Icc lower upper))
    (horder : ∀ ⦃first second⦄, first ∈ left → second ∈ right → first.1 < second.1)
    {shift : ℝ} (hshift : 0 ≤ shift)
    (havoid : ∀ ⦃first second third⦄, first ∈ region → second ∈ region → third ∈ region →
      |EuclideanGeometry.triangleArea first second third| ≠ shift / 2) :
    volume left * volume right ≤
      ∫⁻ line : ℝ × ℝ in {line | shearProjection (left.indicator (fun _ ↦ (1 : ℂ))) line = 0 ∧
          shearProjection (right.indicator (fun _ ↦ (1 : ℂ))) line = 0},
        ‖shearProjectionDoubleDifference shift (left.indicator (fun _ ↦ (1 : ℂ)))
          (right.indicator (fun _ ↦ (1 : ℂ))) line‖ₑ := by
  rw [← lintegral_shiftedShearIntersection_restrict_eq_mul hleft hright hleftMap hrightMap
    horder hshift havoid]
  refine lintegral_mono fun line ↦ ?_
  by_cases hmass : shiftedShearIntersection shift left right line = 0
  · rw [hmass]
    exact zero_le
  · have hmiss (coord : ℝ) : affineLinePoint line coord ∉ region := fun hmem ↦
      hmass (shiftedShearIntersection_eq_zero_of_mem_affineLinePoint hleftMap hrightMap
        hshift havoid hmem)
    have hmissLeft (coord : ℝ) : (coord, line.2 + line.1 * coord) ∉ left := fun hmem ↦
      hmiss coord (hleftMap hmem)
    have hmissRight (coord : ℝ) : (coord, line.2 + line.1 * coord) ∉ right := fun hmem ↦
      hmiss coord (hrightMap hmem)
    exact (shiftedShearIntersection_eq_enorm_of_forall_notMem hleft hright hleftBounds
      hrightBounds horder shift line hmissLeft hmissRight).le

theorem volume_inter_mul_le_verticalEnergy_of_forall_abs_triangleArea_ne
    (upper : ℝ) : ∃ constant : ℝ≥0∞, constant < ∞ ∧
      ∀ (region : Set (ℝ × ℝ)), IsCompact region → ∀ (shift scale : ℝ),
        0 < shift → 0 < scale →
        (∀ ⦃first second third⦄, first ∈ region → second ∈ region → third ∈ region →
          |EuclideanGeometry.triangleArea (planePoint first) (planePoint second)
            (planePoint third)| ≠ shift / 2) →
        ∀ (leftWindow rightWindow : Set ℝ), MeasurableSet leftWindow →
          MeasurableSet rightWindow → Bornology.IsBounded leftWindow →
          Bornology.IsBounded rightWindow →
          IsSeparated leftWindow rightWindow scale (upper * scale) →
          let left := region ∩ Prod.fst ⁻¹' leftWindow
          let right := region ∩ Prod.fst ⁻¹' rightWindow
          let leftIndicator := left.indicator (fun _ ↦ (1 : ℂ))
          let rightIndicator := right.indicator (fun _ ↦ (1 : ℂ))
          volume left * volume right ≤ constant * ENNReal.ofReal shift *
            (verticalEnergy shift scale leftIndicator).rpow (1 / 2) *
            (verticalEnergy shift scale rightIndicator).rpow (1 / 2) := by
  obtain ⟨constant, hconstant, hestimate⟩ :=
    lintegral_norm_shearProjectionDoubleDifference_le_of_shearProjection_eq_zero upper
  refine ⟨constant, hconstant, ?_⟩
  intro region hregion shift scale hshift hscale havoid leftWindow rightWindow
    hleftWindow hrightWindow hleftBounded hrightBounded hseparation
  let sectionSet (window : Set ℝ) := region ∩ Prod.fst ⁻¹' window
  let realIndicator (window : Set ℝ) := (sectionSet window).indicator (fun _ ↦ (1 : ℝ))
  have hmeas (window : Set ℝ) (hwindow : MeasurableSet window) :
      MeasurableSet (sectionSet window) := hregion.measurableSet.inter (hwindow.preimage
    measurable_fst)
  have hmemLp (window : Set ℝ) (hwindow : MeasurableSet window) (exponent : ℝ≥0∞) :
      MemLp (realIndicator window) exponent volume :=
    memLp_indicator_const exponent (hmeas window hwindow) 1
      (Or.inr ((measure_mono inter_subset_left).trans_lt hregion.measure_lt_top).ne)
  have hnonneg (window : Set ℝ) : ∀ᵐ point ∂volume, 0 ≤ realIndicator window point :=
    Filter.Eventually.of_forall fun point ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) point
  have hcoe (window : Set ℝ) :
      (fun point ↦ (realIndicator window point : ℂ)) =
        (sectionSet window).indicator (fun _ ↦ (1 : ℂ)) := by
    funext point
    by_cases hpoint : point ∈ sectionSet window
    · simp only [realIndicator, indicator_of_mem hpoint, Complex.ofReal_one]
    · simp only [realIndicator, indicator_of_notMem hpoint, Complex.ofReal_zero]
  have hsupp (window : Set ℝ) :
      HorizontallySupported (fun point ↦ (realIndicator window point : ℂ)) window := by
    rw [hcoe]
    exact Filter.Eventually.of_forall fun _ hpoint ↦
      indicator_of_notMem (fun hmem ↦ hpoint hmem.2) _
  have hbounds := (hleftBounded.union hrightBounded).subset_Icc_sInf_sSup
  have hleftBounds : MapsTo Prod.fst (sectionSet leftWindow)
      (Icc (sInf (leftWindow ∪ rightWindow)) (sSup (leftWindow ∪ rightWindow))) :=
    fun _ hpoint ↦ hbounds (Or.inl hpoint.2)
  have hrightBounds : MapsTo Prod.fst (sectionSet rightWindow)
      (Icc (sInf (leftWindow ∪ rightWindow)) (sSup (leftWindow ∪ rightWindow))) :=
    fun _ hpoint ↦ hbounds (Or.inr hpoint.2)
  have horder : ∀ ⦃first second⦄, first ∈ sectionSet leftWindow →
      second ∈ sectionSet rightWindow → first.1 < second.1 :=
    fun {_ _} hfirst hsecond ↦ sub_pos.mp (hscale.trans_le (hseparation hfirst.2 hsecond.2).1)
  have hincidence := volume_mul_le_lintegral_enorm_shearProjectionDoubleDifference
    (region := planeEquiv '' region) (hmeas leftWindow hleftWindow) (hmeas rightWindow hrightWindow)
    (fun point hpoint ↦ ⟨point, hpoint.1, planeEquiv_apply point⟩)
    (fun point hpoint ↦ ⟨point, hpoint.1, planeEquiv_apply point⟩)
    hleftBounds hrightBounds horder hshift.le (by
      rintro _ _ _ ⟨first, hfirst, rfl⟩ ⟨second, hsecond, rfl⟩ ⟨third, hthird, rfl⟩
      simpa only [planeEquiv_apply] using havoid hfirst hsecond hthird)
  have henergy := hestimate hleftBounded hrightBounded hshift hscale hseparation
    (hmemLp leftWindow hleftWindow 1) (hmemLp leftWindow hleftWindow 2)
    (hmemLp rightWindow hrightWindow 1) (hmemLp rightWindow hrightWindow 2)
    (hnonneg leftWindow) (hnonneg rightWindow) (hsupp leftWindow) (hsupp rightWindow)
  rw [hcoe leftWindow, hcoe rightWindow] at henergy
  exact hincidence.trans henergy

end Erdos352
