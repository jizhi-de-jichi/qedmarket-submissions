module

public import Erdos352.Analysis.Fourier.VerticalInversion

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Erdos352

@[expose] def VerticallyBandLimited (input : ℝ × ℝ → ℂ) (radius : ℝ) : Prop :=
  ∃ spectrum : ℝ × ℝ → ℂ, MemLp spectrum 2 volume ∧ HasVerticalSpectrum input spectrum ∧
    ∀ᵐ point : ℝ × ℝ ∂volume,
      |point.2| ∉ Icc (radius / 2) (2 * radius) → spectrum point = 0

theorem HasVerticalSpectrum.indicator_preimage_fst {input spectrum : ℝ × ℝ → ℂ}
    (hrelation : HasVerticalSpectrum input spectrum) (window : Set ℝ) :
    HasVerticalSpectrum ((Prod.fst ⁻¹' window).indicator input)
      ((Prod.fst ⁻¹' window).indicator spectrum) := by
  classical
  filter_upwards [hrelation] with coord hcoord
  by_cases hwin : coord ∈ window
  · have hsection (function : ℝ × ℝ → ℂ) :
        (fun ord : ℝ ↦ (Prod.fst ⁻¹' window).indicator function (coord, ord)) =
          fun ord : ℝ ↦ function (coord, ord) :=
      funext fun ord ↦ indicator_of_mem (show (coord, ord) ∈ Prod.fst ⁻¹' window from hwin) _
    simpa only [hsection] using hcoord
  · have hsection (function : ℝ × ℝ → ℂ) :
        (fun ord : ℝ ↦ (Prod.fst ⁻¹' window).indicator function (coord, ord)) = 0 :=
      funext fun ord ↦ indicator_of_notMem (show (coord, ord) ∉ Prod.fst ⁻¹' window from hwin) _
    simp only [hsection]
    exact ⟨MemLp.zero, MemLp.zero, by simp only [MemLp.toLp_zero, map_zero]⟩

theorem VerticallyBandLimited.indicator_preimage_fst {input : ℝ × ℝ → ℂ}
    {radius : ℝ} (hband : VerticallyBandLimited input radius) {window : Set ℝ}
    (hwindow : MeasurableSet window) :
    VerticallyBandLimited ((Prod.fst ⁻¹' window).indicator input) radius := by
  obtain ⟨spectrum, hspec, hrelation, hfreq⟩ := hband
  refine ⟨_, hspec.indicator (measurable_fst hwindow), hrelation.indicator_preimage_fst window, ?_⟩
  filter_upwards [hfreq] with point hp hout
  exact indicator_apply_eq_zero.2 (fun _ ↦ hp hout)

theorem VerticallyBandLimited.exists_measurable_spectrum {input : ℝ × ℝ → ℂ}
    {radius : ℝ} {window : Set ℝ} (hband : VerticallyBandLimited input radius)
    (hinput : AEStronglyMeasurable input volume) (hwindow : MeasurableSet window)
    (hbounded : Bornology.IsBounded window) (hsupport : HorizontallySupported input window) :
    ∃ spectrum : ℝ × ℝ → ℂ, Measurable spectrum ∧ Integrable spectrum ∧
      MemLp spectrum 2 volume ∧ HasVerticalSpectrum input spectrum ∧
      Function.support spectrum ⊆ {point | point.1 ∈ window ∧
        |point.2| ∈ Icc (radius / 2) (2 * radius)} ∧
      input =ᵐ[volume] verticalFourierInv spectrum := by
  obtain ⟨spectrum, hspec, hrelation, hzero⟩ := hband
  have hspecSupport := hrelation.horizontallySupported hwindow hsupport hspec.aemeasurable
  let bandWindow : Set (ℝ × ℝ) := {point | point.1 ∈ window ∧
    |point.2| ∈ Icc (radius / 2) (2 * radius)}
  have hbandWindow : MeasurableSet bandWindow :=
    (measurable_fst hwindow).inter
      ((continuous_abs.measurable.comp measurable_snd) measurableSet_Icc)
  let representative := bandWindow.indicator (hspec.aemeasurable.mk spectrum)
  have hrep : Measurable representative := hspec.aemeasurable.measurable_mk.indicator hbandWindow
  have hrepSupport : Function.support representative ⊆ bandWindow :=
    support_indicator_subset
  have heq : spectrum =ᵐ[volume] representative := by
    filter_upwards [hzero, hspecSupport, hspec.aemeasurable.ae_eq_mk] with point hfreq hcoord hp
    by_cases hpoint : point ∈ bandWindow
    · simpa only [representative, indicator_of_mem hpoint] using hp
    · rw [show representative point = 0 from indicator_of_notMem hpoint _]
      by_contra hnonzero
      exact hpoint ⟨by_contra fun hout ↦ hnonzero (hcoord hout),
        by_contra fun hout ↦ hnonzero (hfreq hout)⟩
  have hrepL2 := hspec.ae_eq heq
  obtain ⟨bound, hbound⟩ := hbounded.subset_closedBall (0 : ℝ)
  let rectangle : Set (ℝ × ℝ) := Icc (-bound, -(2 * radius)) (bound, 2 * radius)
  have hrectangle : IsCompact rectangle := isCompact_Icc
  have hcover : bandWindow ⊆ rectangle := by
    intro point hp
    have hfirst : |point.1| ≤ bound := by simpa [Real.dist_eq] using hbound hp.1
    have hsecond : |point.2| ≤ 2 * radius := hp.2.2
    exact ⟨⟨(abs_le.mp hfirst).1, (abs_le.mp hsecond).1⟩,
      ⟨(abs_le.mp hfirst).2, (abs_le.mp hsecond).2⟩⟩
  let : IsFiniteMeasure (volume.restrict rectangle) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hrectangle.measure_lt_top⟩
  have hrepInt : Integrable representative := by
    have hl : IntegrableOn representative rectangle :=
      (hrepL2.restrict rectangle).integrable (by norm_num)
    have he : rectangle.indicator representative = representative :=
      indicator_eq_self.2 (hrepSupport.trans hcover)
    simpa only [he] using hl.integrable_indicator hrectangle.measurableSet
  have hrepRel := hrelation.congr_ae EventuallyEq.rfl heq
  exact ⟨representative, hrep, hrepInt, hrepL2, hrepRel, hrepSupport,
    hrepRel.ae_eq_fourierInv hrepInt hinput.aemeasurable⟩

end Erdos352
