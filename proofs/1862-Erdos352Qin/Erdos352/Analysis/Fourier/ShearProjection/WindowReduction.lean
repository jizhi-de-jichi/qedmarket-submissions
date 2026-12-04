module

public import Erdos352.Analysis.Fourier.ShearProjection.Translation
public import Erdos352.Analysis.Integration.DyadicIntervals

import Erdos352.Analysis.Fourier.ShearProjection.BandCutoffs

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Erdos352

theorem lintegral_enorm_shearProjectionDoubleDifference_le_of_centered
    {upper shift high low : ℝ} {bound : ℝ≥0∞}
    (hcentered : ∀ {left right : ℝ × ℝ → ℂ},
      HorizontallySupported left (Icc (-upper) (-1)) →
      HorizontallySupported right (Icc 0 (upper - 1)) →
      MemLp left 2 volume → MemLp right 2 volume →
      VerticallyBandLimited left high → VerticallyBandLimited right low →
      (∫⁻ line : ℝ × ℝ, ‖shearProjectionDoubleDifference shift left right line‖ₑ) ≤
        bound * eLpNorm left 2 volume * eLpNorm right 2 volume)
    {leftWindow rightWindow : Set ℝ} (hrightBounded : BddBelow rightWindow)
    (hsep : IsSeparated leftWindow rightWindow 1 upper) {left right : ℝ × ℝ → ℂ}
    (hleftSupport : HorizontallySupported left leftWindow)
    (hrightSupport : HorizontallySupported right rightWindow)
    (hleft : MemLp left 2 volume) (hright : MemLp right 2 volume)
    (hleftBand : VerticallyBandLimited left high) (hrightBand : VerticallyBandLimited right low) :
    (∫⁻ line : ℝ × ℝ, ‖shearProjectionDoubleDifference shift left right line‖ₑ) ≤
      bound * eLpNorm left 2 volume * eLpNorm right 2 volume := by
  by_cases hempty : leftWindow = ∅ ∨ rightWindow = ∅
  · rw [lintegral_congr_ae ((ae_shearProjectionDoubleDifference_eq_zero_of_empty_window shift
      hleftSupport hrightSupport hempty).mono fun line hline ↦ congrArg (fun z : ℂ ↦ ‖z‖ₑ) hline)]
    simp
  push Not at hempty
  obtain ⟨center, hleftWindow, hrightWindow⟩ := exists_subset_preimage_sub_Icc_of_isSeparated
    hrightBounded hempty.1 hempty.2 hsep
  have hleftCentered :
      HorizontallySupported (horizontalTranslate center left) (Icc (-upper) (-1)) := by
    filter_upwards [hleftSupport.horizontalTranslate center] with point hpoint hnot
    apply hpoint
    intro hp
    have hmem := hleftWindow hp
    change point.1 + center - center ∈ Icc (-upper) (-1) at hmem
    exact hnot (by simpa only [add_sub_cancel_right] using hmem)
  have hrightCentered :
      HorizontallySupported (horizontalTranslate center right) (Icc 0 (upper - 1)) := by
    filter_upwards [hrightSupport.horizontalTranslate center] with point hpoint hnot
    apply hpoint
    intro hp
    have hmem := hrightWindow hp
    change point.1 + center - center ∈ Icc 0 (upper - 1) at hmem
    exact hnot (by simpa only [add_sub_cancel_right] using hmem)
  have hbound := hcentered hleftCentered hrightCentered (memLp_horizontalTranslate hleft center)
    (memLp_horizontalTranslate hright center) (hleftBand.horizontalTranslate center)
    (hrightBand.horizontalTranslate center)
  simpa only [lintegral_enorm_shearProjectionDoubleDifference_horizontalTranslate,
    eLpNorm_horizontalTranslate hleft.aestronglyMeasurable,
    eLpNorm_horizontalTranslate hright.aestronglyMeasurable] using hbound

end Erdos352
