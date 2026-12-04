module

public import Erdos352.Analysis.Fourier.VerticalCutoff
public import Erdos352.Analysis.Integration.ProductReflection

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.Unique

public section

open scoped ENNReal
open MeasureTheory

namespace Erdos352

theorem verticalFourier_comp_horizontalReflection (input : ℝ × ℝ → ℂ) (point : ℝ × ℝ) :
    verticalFourier (input ∘ horizontalReflection) point =
      verticalFourier input (horizontalReflection point) :=
  rfl

theorem verticalEnergy_comp_horizontalReflection (shift scale : ℝ) (input : ℝ × ℝ → ℂ) :
    verticalEnergy shift scale (input ∘ horizontalReflection) =
      verticalEnergy shift scale input := by
  let integrand (point : ℝ × ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (verticalFrequencyWeight (shift * |point.2| / scale) *
      ‖verticalFourier input point‖ ^ 2)
  have hpoint (point : ℝ × ℝ) :
      ENNReal.ofReal (verticalFrequencyWeight (shift * |point.2| / scale) *
          ‖verticalFourier (input ∘ horizontalReflection) point‖ ^ 2) =
        integrand (horizontalReflection point) :=
    rfl
  unfold verticalEnergy
  simp_rw [hpoint]
  exact measurePreserving_horizontalReflection.lintegral_comp_emb
    measurableEmbedding_horizontalReflection integrand

theorem verticalFrequencyCutoff_comp_horizontalReflection (cutoff : ℝ → ℝ) (radius : ℝ)
    (input : ℝ × ℝ → ℂ) (point : ℝ × ℝ) :
    verticalFrequencyCutoff cutoff radius (input ∘ horizontalReflection) point =
      verticalFrequencyCutoff cutoff radius input (horizontalReflection point) := by
  simp only [verticalFrequencyCutoff, verticalFourier_comp_horizontalReflection]
  rfl

theorem HasVerticalSpectrum.comp_horizontalReflection {input spectrum : ℝ × ℝ → ℂ}
    (hspectrum : HasVerticalSpectrum input spectrum) :
    HasVerticalSpectrum (input ∘ horizontalReflection) (spectrum ∘ horizontalReflection) :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hspectrum

theorem VerticallyBandLimited.comp_horizontalReflection {input : ℝ × ℝ → ℂ} {radius : ℝ}
    (hband : VerticallyBandLimited input radius) :
    VerticallyBandLimited (input ∘ horizontalReflection) radius := by
  obtain ⟨spectrum, hspec, hrelation, hfreq⟩ := hband
  exact ⟨spectrum ∘ horizontalReflection,
    hspec.comp_measurePreserving measurePreserving_horizontalReflection,
    hrelation.comp_horizontalReflection,
    measurePreserving_horizontalReflection.quasiMeasurePreserving.ae hfreq⟩

theorem HorizontallySupported.comp_horizontalReflection {input : ℝ × ℝ → ℂ} {window : Set ℝ}
    (hsupport : HorizontallySupported input window) :
    HorizontallySupported (input ∘ horizontalReflection) {coord | -coord ∈ window} :=
  measurePreserving_horizontalReflection.quasiMeasurePreserving.ae hsupport

end Erdos352
