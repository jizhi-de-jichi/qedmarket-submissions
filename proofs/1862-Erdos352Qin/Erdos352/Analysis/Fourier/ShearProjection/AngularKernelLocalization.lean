/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.FrequencyPartition
public import Erdos352.Analysis.Fourier.ShearProjection.BandCutoffs
public import Erdos352.Analysis.Fourier.ShearProjection.Modulation
public import Erdos352.Analysis.Fourier.ShearProjection.StripOverlap

import Erdos352.Analysis.Fourier.ShearProjection.AngularLocalization
import Erdos352.Analysis.Fourier.ShearProjection.KernelIdentification
import Erdos352.Analysis.Fourier.ShearProjection.SquarePartition
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal

namespace Erdos352

theorem exists_angular_localization_lintegral_phasedShearKernel_le
    (upper radius : ℝ) (hradius : 1 ≤ radius) {leftAngular rightAngular vertical bump : ℝ → ℝ}
    (hleft : ContDiff ℝ ∞ leftAngular) (hright : ContDiff ℝ ∞ rightAngular)
    (hvertical : ContDiff ℝ ∞ vertical)
    (hleftSupp : tsupport leftAngular ⊆ Icc (-upper - 1 / 4) (-3 / 4))
    (hrightSupp : tsupport rightAngular ⊆ Icc (-1 / 4) (upper - 3 / 4))
    (hverticalSupp : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4})
    (hbump : ContDiff ℝ ∞ bump) (hone : EqOn bump 1 (Icc (-1) 1))
    (hsupp : tsupport bump ⊆ Icc (-2) 2) :
    ∃ angularConstant outputConstant : ℝ≥0∞,
      angularConstant < ⊤ ∧ outputConstant < ⊤ ∧
      ∀ (high low : ℝ), 1 ≤ low → low ≤ high → 64 < high / low →
        ∀ (phase : Fin 3), phase ≠ 2 →
          ∃ indices : Finset ℤ,
            (indices.card : ℝ≥0∞) ≤ angularConstant * ENNReal.ofReal (high / low) ∧
            (∀ index ∈ indices,
              (index : ℝ) / (high / low) ∈ Icc (-2) (max upper 1 + 2)) ∧
            (∀ index ∈ indices, EqOn (fun point : ℝ × ℝ ↦
              bump ((high / low) * (point.1 / point.2) - (index : ℝ))) 1
                (support (fun point : ℝ × ℝ ↦
                  unitTranslateBump ((high / low) * (point.1 / point.2) - (index : ℝ))))) ∧
            ∀ {left right : ℝ × ℝ → ℂ}, MemLp left 2 volume → MemLp right 2 volume →
              ∃ (bandRight rightSpectrum bandSpectrum : ℝ × ℝ → ℂ)
                (piece : ℤ → ℝ × ℝ → ℂ) (localRight : ℤ × ℤ → ℝ × ℝ → ℂ),
                HasPlanarSpectrum right rightSpectrum ∧ HasPlanarSpectrum bandRight bandSpectrum ∧
                (∀ point,
                  shearBandCutoff rightAngular vertical 0 low point * bandSpectrum point =
                    shearBandCutoff rightAngular vertical 0 low point * rightSpectrum point) ∧
                (∀ index ∈ indices, MemLp (piece index) 2 volume ∧
                  HasPlanarSpectrum (piece index) (fun point ↦
                    (unitTranslateBump ((high / low) * (point.1 / point.2) - (index : ℝ)) : ℂ) *
                      bandSpectrum point)) ∧
                (bandRight =ᵐ[volume] fun line ↦ ∑ index ∈ indices, piece index line) ∧
                (bandSpectrum =ᵐ[volume] fun point ↦ ∑ index ∈ indices,
                  (unitTranslateBump ((high / low) * (point.1 / point.2) - (index : ℝ)) : ℂ) *
                    bandSpectrum point) ∧
                (∑ index ∈ indices, eLpNorm (piece index) 2 volume ^ (2 : ℕ)) ≤
                  angularConstant * eLpNorm right 2 volume ^ (2 : ℕ) ∧
                (∀ grid : Finset (ℤ × ℤ),
                  (∑ gridPoint ∈ grid, eLpNorm (localRight gridPoint) 2 volume ^ (2 : ℕ)) ≤
                    angularConstant * ENNReal.ofReal (high / low) *
                      eLpNorm right 2 volume ^ (2 : ℕ)) ∧
                ∀ gridPoint : ℤ × ℤ,
                  let localLeft := (shearedGridStrip 0 1 radius gridPoint).indicator left
                  let leftCutoff := shearBandCutoff leftAngular vertical 0 high
                  let rightCutoff := shearBandCutoff rightAngular vertical 0 low
                  let physical := fun line : ℝ × ℝ ↦
                    ∫ shift, phasedShearKernel phase leftCutoff rightCutoff shift *
                      localLeft (line - shift.1) * localRight gridPoint (line - shift.2)
                  ∃ (leftSpectrum : ℝ × ℝ → ℂ) (stripSpectrum : ℤ → ℝ × ℝ → ℂ)
                    (output : ℝ × ℝ → ℂ),
                    HasPlanarSpectrum localLeft leftSpectrum ∧
                    (∀ index ∈ indices, HasPlanarSpectrum
                      ((shearedGridStrip ((index : ℝ) / (high / low)) (high / low) radius
                        gridPoint).indicator (piece index)) (stripSpectrum index)) ∧
                    let recombined := fun point : ℝ × ℝ ↦ ∑ index ∈ indices,
                      (bump ((high / low) * (point.1 / point.2) - (index : ℝ)) : ℂ) *
                        stripSpectrum index point
                    HasPlanarSpectrum (localRight gridPoint) recombined ∧
                    HasPlanarSpectrum output (phasedShearConvolution phase
                      leftCutoff rightCutoff leftSpectrum recombined) ∧
                    (output =ᵐ[volume] physical) ∧
                    (∫⁻ line in unitSquare gridPoint, ‖physical line‖ₑ) ≤
                      outputConstant * ENNReal.ofReal (low ^ (5 / 6 : ℝ)) *
                        eLpNorm localLeft 2 volume * eLpNorm (localRight gridPoint) 2 volume := by
  obtain ⟨angularConstant, hangular, hlocal⟩ :=
    exists_angular_localization_square_sum upper radius hradius hbump hsupp
  obtain ⟨outputConstant, houtputConstant, houtputEstimate⟩ :=
    exists_hasPlanarSpectrum_phasedShearConvolution_shearBandCutoff upper
      hleft hright hvertical hleftSupp hrightSupp hverticalSupp
  refine ⟨angularConstant, outputConstant, hangular, houtputConstant,
    fun high low hlow hhigh hscale phase hphase ↦ ?_⟩
  obtain ⟨indices, hcard, hcenters, hpieces⟩ := hlocal (high / low) (by linarith)
  refine ⟨indices, hcard, hcenters, ?_, ?_⟩
  · intro index _ point hpoint
    exact hone (support_unitTranslateBump_subset hpoint)
  · intro left right hleftLp hrightLp
    obtain ⟨rightSpectrum, hrightSpec⟩ := exists_hasPlanarSpectrum hrightLp
    obtain ⟨bandRight, bandSpectrum, _, hbandSpec, hnorm, hsuppBand, hcutoff⟩ :=
      exists_hasPlanarSpectrum_indicator_shearBandCutoff upper hrightSpec hrightSupp
    obtain ⟨piece, localRight, hpiece, hsum, hsumSpectrum, hpieceEnergy, hlocalRight, henergy⟩ :=
      hpieces hbandSpec (ae_of_all _ hsuppBand)
    refine ⟨bandRight, rightSpectrum, bandSpectrum, piece, localRight, hrightSpec, hbandSpec,
      hcutoff low, hpiece, hsum, hsumSpectrum, hpieceEnergy.trans (by gcongr),
      fun grid ↦ (henergy grid).trans (by gcongr), fun gridPoint ↦ ?_⟩
    obtain ⟨leftSpectrum, hleftSpec⟩ := exists_hasPlanarSpectrum <| hleftLp.indicator
      (isClosed_shearedGridStrip 0 1 radius gridPoint).measurableSet
    obtain ⟨stripSpectrum, hstrip, hrecombined⟩ := hlocalRight gridPoint
    obtain ⟨output, houtput, hbound⟩ :=
      houtputEstimate high low hlow hhigh hscale phase hphase hleftSpec hrecombined
    have hidentify := HasPlanarSpectrum.ae_eq_phasedShearKernel_of_bandCutoffs phase
      (lt_of_lt_of_le zero_lt_one (hlow.trans hhigh)) (lt_of_lt_of_le zero_lt_one hlow)
      hleft hright hvertical hleftSupp hrightSupp hverticalSupp hleftSpec hrecombined houtput
    refine ⟨leftSpectrum, stripSpectrum, output, hleftSpec, hstrip, hrecombined, houtput,
      hidentify, ?_⟩
    refine le_trans ?_ ((lintegral_unitSquare_le_eLpNorm output
      houtput.memLp_input.aestronglyMeasurable gridPoint).trans hbound)
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hidentify] with line hline
    exact congrArg (fun value : ℂ ↦ ‖value‖ₑ) hline.symm

end Erdos352
