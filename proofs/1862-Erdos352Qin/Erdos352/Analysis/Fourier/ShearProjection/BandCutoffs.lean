/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.ShearProjection.PhasedDecomposition

import Erdos352.Analysis.Fourier.ShearProjection.FrequencyCoordinates
import Erdos352.Analysis.Fourier.ShearProjection.KernelFourier
import Erdos352.Analysis.Calculus.SmoothCutoff
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Bornology

public section

open Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace Erdos352

theorem exists_subset_preimage_sub_Icc_of_isSeparated
    {left right : Set ℝ} {upper : ℝ} (hrightBounded : BddBelow right)
    (hleft : left.Nonempty) (hright : right.Nonempty) (hsep : IsSeparated left right 1 upper) :
    ∃ center : ℝ, left ⊆ (fun coord ↦ coord - center) ⁻¹' Icc (-upper) (-1) ∧
      right ⊆ (fun coord ↦ coord - center) ⁻¹' Icc 0 (upper - 1) := by
  have hlower : ∀ first ∈ left, first + 1 ≤ sInf right := fun first hfirst ↦
    le_csInf hright fun second hsecond ↦ by linarith [(hsep hfirst hsecond).1]
  obtain ⟨first, hfirst⟩ := hleft
  refine ⟨sInf right, ?_, ?_⟩
  · intro coord hcoord
    have hupper : sInf right ≤ coord + upper := by
      obtain ⟨second, hsecond⟩ := hright
      exact (csInf_le hrightBounded hsecond).trans (by linarith [(hsep hcoord hsecond).2])
    exact ⟨by linarith, by linarith [hlower coord hcoord]⟩
  · intro coord hcoord
    exact ⟨sub_nonneg.mpr (csInf_le hrightBounded hcoord),
      by linarith [hlower first hfirst, (hsep hfirst hcoord).2]⟩

theorem exists_contDiff_shearBandCutoffs (upper : ℝ) :
    ∃ leftAngular rightAngular vertical : ℝ → ℝ,
      ContDiff ℝ ∞ leftAngular ∧ ContDiff ℝ ∞ rightAngular ∧ ContDiff ℝ ∞ vertical ∧
      EqOn leftAngular 1 (Icc (-upper) (-1)) ∧
      EqOn rightAngular 1 (Icc 0 (upper - 1)) ∧
      EqOn vertical 1 {freq | |freq| ∈ Icc (1 / 2) 2} ∧
      tsupport leftAngular ⊆ Icc (-upper - 1 / 4) (-3 / 4) ∧
      tsupport rightAngular ⊆ Icc (-1 / 4) (upper - 3 / 4) ∧
      tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4} := by
  obtain ⟨leftAngular, hleft, -, hleftSupp, hleftOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤)
      (s := Ioo (-upper - 1 / 4) (-3 / 4)) (t := Icc (-upper) (-1))
      isOpen_Ioo isClosed_Icc (fun coord hcoord ↦ ⟨by linarith [hcoord.1], by linarith [hcoord.2]⟩)
  obtain ⟨rightAngular, hright, -, hrightSupp, hrightOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤)
      (s := Ioo (-1 / 4) (upper - 3 / 4)) (t := Icc 0 (upper - 1))
      isOpen_Ioo isClosed_Icc (fun coord hcoord ↦ ⟨by linarith [hcoord.1], by linarith [hcoord.2]⟩)
  obtain ⟨vertical, hvertical, -, hverticalSupp, hverticalOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤)
      (s := (fun freq : ℝ ↦ |freq|) ⁻¹' Ioo (1 / 4) 4)
      (t := (fun freq : ℝ ↦ |freq|) ⁻¹' Icc (1 / 2) 2)
      (isOpen_Ioo.preimage continuous_abs) (isClosed_Icc.preimage continuous_abs)
      (fun freq hfreq ↦ ⟨by linarith [hfreq.1], by linarith [hfreq.2]⟩)
  refine ⟨leftAngular, rightAngular, vertical, hleft, hright, hvertical,
    fun _ h ↦ (hleftOne _).mp h, fun _ h ↦ (hrightOne _).mp h,
    fun _ h ↦ (hverticalOne _).mp h, ?_, ?_, ?_⟩
  · exact closure_minimal (hleftSupp ▸ Ioo_subset_Icc_self) isClosed_Icc
  · exact closure_minimal (hrightSupp ▸ Ioo_subset_Icc_self) isClosed_Icc
  · exact closure_minimal (hverticalSupp ▸ preimage_mono Ioo_subset_Icc_self)
      (isClosed_Icc.preimage continuous_abs)

@[expose] noncomputable def shearBandCutoff (angular vertical : ℝ → ℝ) (center radius : ℝ)
    (freq : ℝ × ℝ) : ℂ :=
  angular (freq.1 / freq.2 - center) * vertical (freq.2 / radius)

theorem shearBandCutoff_eq_one {angular vertical : ℝ → ℝ} {window : Set ℝ} {center radius : ℝ}
    (hangular : EqOn angular 1 window) (hvertical : EqOn vertical 1 {freq | |freq| ∈ Icc (1 / 2) 2})
    (hradius : 0 < radius) {coord freq : ℝ} (hcoord : coord - center ∈ window)
    (hfreq : |freq| ∈ Icc (radius / 2) (2 * radius)) :
    shearBandCutoff angular vertical center radius (freq * coord, freq) = 1 := by
  have hne : freq ≠ 0 := fun hz ↦ by have := hfreq.1; simp [hz] at this; linarith
  have hmem : |freq / radius| ∈ Icc (1 / 2) 2 := by
    rw [abs_div, abs_of_pos hradius]
    exact ⟨(le_div_iff₀ hradius).2 (by linarith [hfreq.1]),
      (div_le_iff₀ hradius).2 hfreq.2⟩
  have hratio : freq * coord / freq = coord := by rw [mul_comm, mul_div_cancel_right₀ _ hne]
  simp [shearBandCutoff, hratio, hangular hcoord, hvertical hmem]

theorem hasCompactSupport_contDiff_shearBandCutoff {angular vertical : ℝ → ℝ}
    {center radius lower upper : ℝ} (hradius : 0 < radius)
    (hangular : ContDiff ℝ ∞ angular) (hvertical : ContDiff ℝ ∞ vertical)
    (hangularSupp : tsupport angular ⊆ Icc lower upper)
    (hverticalSupp : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4}) :
    HasCompactSupport (shearBandCutoff angular vertical center radius) ∧
      ContDiff ℝ ∞ (shearBandCutoff angular vertical center radius) ∧
      ∀ freq ∈ tsupport (shearBandCutoff angular vertical center radius),
        |freq.2| ∈ Icc (radius / 4) (4 * radius) ∧ freq.1 / freq.2 - center ∈ Icc lower upper := by
  let domain := Icc lower upper ×ˢ ((fun freq : ℝ ↦ |freq|) ⁻¹' Icc (radius / 4) (4 * radius))
  let scale (point : ℝ × ℝ) := (point.2 * (point.1 + center), point.2)
  have hdomain : IsCompact domain := isCompact_Icc.prod <|
    (isCompact_Icc (a := -(4 * radius)) (b := 4 * radius)).of_isClosed_subset
      (isClosed_Icc.preimage continuous_abs) (fun _ hfreq ↦ abs_le.mp hfreq.2)
  have himage := hdomain.image (show Continuous scale by unfold scale; fun_prop)
  have hsupport : support (shearBandCutoff angular vertical center radius) ⊆ scale '' domain := by
    intro freq hfreq
    have hfirst : angular (freq.1 / freq.2 - center) ≠ 0 :=
      fun hz ↦ hfreq (by simp [shearBandCutoff, hz])
    have hsecond : vertical (freq.2 / radius) ≠ 0 := fun hz ↦ hfreq (by simp [shearBandCutoff, hz])
    have hmem := hverticalSupp (subset_tsupport _ hsecond)
    change |freq.2 / radius| ∈ Icc (1 / 4) 4 at hmem
    rw [abs_div, abs_of_pos hradius] at hmem
    have hband : |freq.2| ∈ Icc (radius / 4) (4 * radius) :=
      ⟨by linarith [(le_div_iff₀ hradius).mp hmem.1], (div_le_iff₀ hradius).mp hmem.2⟩
    have hne : freq.2 ≠ 0 := fun hz ↦ by have := hband.1; simp [hz] at this; linarith
    refine ⟨(freq.1 / freq.2 - center, freq.2),
      ⟨hangularSupp (subset_tsupport _ hfirst), hband⟩, ?_⟩
    simp [scale, mul_comm freq.2, div_mul_cancel₀ _ hne]
  have hsubset := closure_minimal hsupport himage.isClosed
  have hbounds : ∀ freq ∈ tsupport (shearBandCutoff angular vertical center radius),
      |freq.2| ∈ Icc (radius / 4) (4 * radius) ∧ freq.1 / freq.2 - center ∈ Icc lower upper := by
    intro freq hfreq
    obtain ⟨point, ⟨hangle, hband⟩, rfl⟩ := hsubset hfreq
    have hne : point.2 ≠ 0 := fun hz ↦ by
      have hpos : radius / 4 ≤ |point.2| := hband.1
      simp [hz] at hpos
      linarith
    refine ⟨hband, ?_⟩
    simpa only [scale, mul_comm point.2, mul_div_cancel_right₀ _ hne,
      add_sub_cancel_right] using hangle
  refine ⟨himage.of_isClosed_subset isClosed_closure hsubset, ?_, hbounds⟩
  apply contDiff_iff_contDiffAt.mpr
  intro freq
  by_cases hfreq : freq ∈ tsupport (shearBandCutoff angular vertical center radius)
  · have hne : freq.2 ≠ 0 := fun hz ↦ by
      have := (hbounds freq hfreq).1.1
      simp [hz] at this
      linarith
    unfold shearBandCutoff
    have hratio : ContDiffAt ℝ ∞ (fun point : ℝ × ℝ ↦ point.1 / point.2 - center) freq := by
      fun_prop (disch := exact hne)
    have hvert : ContDiff ℝ ∞ (fun point : ℝ × ℝ ↦ point.2 / radius) := by fun_prop
    have hangle := hangular.contDiffAt.comp freq hratio
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp freq hangle).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp freq (hvertical.comp hvert).contDiffAt)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hfreq)

theorem hasCompactSupport_contDiff_phasedShearSymbol_of_bandCutoffs (phase : Fin 3)
    {leftAngular rightAngular vertical : ℝ → ℝ} {center high low upper : ℝ}
    (hhigh : 0 < high) (hlow : 0 < low)
    (hleft : ContDiff ℝ ∞ leftAngular) (hright : ContDiff ℝ ∞ rightAngular)
    (hvertical : ContDiff ℝ ∞ vertical)
    (hleftSupp : tsupport leftAngular ⊆ Icc (-upper - 1 / 4) (-3 / 4))
    (hrightSupp : tsupport rightAngular ⊆ Icc (-1 / 4) (upper - 3 / 4))
    (hverticalSupp : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4}) :
    let symbol := phasedShearSymbol phase (shearBandCutoff leftAngular vertical center high)
      (shearBandCutoff rightAngular vertical center low)
    HasCompactSupport symbol ∧ ContDiff ℝ ∞ symbol := by
  obtain ⟨hleftCompact, hleftSmooth, hleftBounds⟩ :=
    hasCompactSupport_contDiff_shearBandCutoff (center := center) hhigh hleft hvertical
      hleftSupp hverticalSupp
  obtain ⟨hrightCompact, hrightSmooth, hrightBounds⟩ :=
    hasCompactSupport_contDiff_shearBandCutoff (center := center) hlow hright hvertical
      hrightSupp hverticalSupp
  refine hasCompactSupport_contDiff_phasedShearSymbol phase hleftCompact hrightCompact
    hleftSmooth hrightSmooth ?_ ?_ ?_
  · intro freq hfreq hzero
    have hpos := (hleftBounds freq hfreq).1.1
    simp [hzero] at hpos
    linarith
  · intro freq hfreq hzero
    have hpos := (hrightBounds freq hfreq).1.1
    simp [hzero] at hpos
    linarith
  · intro first hfirst second hsecond
    have hupper := (hleftBounds first hfirst).2.2
    have hlower := (hrightBounds second hsecond).2.1
    exact ne_of_gt (by linarith)

theorem integral_shearSpectrum_phase_eq_kernel_of_bandCutoffs (phase : Fin 3)
    {left right : ℝ × ℝ → ℂ} {leftAngular rightAngular vertical : ℝ → ℝ}
    {center high low upper : ℝ} (hhigh : 0 < high) (hlow : 0 < low)
    (hleftMeas : Measurable left) (hrightMeas : Measurable right)
    (hleftInt : Integrable left) (hrightInt : Integrable right)
    (hleft : ContDiff ℝ ∞ leftAngular) (hright : ContDiff ℝ ∞ rightAngular)
    (hvertical : ContDiff ℝ ∞ vertical)
    (hleftOne : EqOn leftAngular 1 (Icc (-upper) (-1)))
    (hrightOne : EqOn rightAngular 1 (Icc 0 (upper - 1)))
    (hverticalOne : EqOn vertical 1 {freq | |freq| ∈ Icc (1 / 2) 2})
    (hleftSupp : tsupport leftAngular ⊆ Icc (-upper - 1 / 4) (-3 / 4))
    (hrightSupp : tsupport rightAngular ⊆ Icc (-1 / 4) (upper - 3 / 4))
    (hverticalSupp : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4})
    (hleftBand : support left ⊆ {point | point.1 - center ∈ Icc (-upper) (-1) ∧
      |point.2| ∈ Icc (high / 2) (2 * high)})
    (hrightBand : support right ⊆ {point | point.1 - center ∈ Icc 0 (upper - 1) ∧
      |point.2| ∈ Icc (low / 2) (2 * low)}) (line : ℝ × ℝ) :
    (∫ pair : (ℝ × ℝ) × (ℝ × ℝ), ((pair.2.1 - pair.1.1 : ℝ) : ℂ) *
      reciprocalShearPhase (![pair.1.2 + pair.2.2, pair.1.2, pair.2.2] phase)
        (pair.2.1 - pair.1.1) *
      inverseShearPhase line
        ((pair.1.2 * pair.1.1, pair.1.2) + (pair.2.2 * pair.2.1, pair.2.2)) *
      (left pair.1 * right pair.2)) =
    ∫ shift : (ℝ × ℝ) × (ℝ × ℝ), phasedShearKernel phase
      (shearBandCutoff leftAngular vertical center high)
      (shearBandCutoff rightAngular vertical center low) shift *
      (∫ freq : ℝ × ℝ, shearProjectionSpectrum left freq *
        inverseShearPhase (line - shift.1) freq) *
      (∫ freq : ℝ × ℝ, shearProjectionSpectrum right freq *
        inverseShearPhase (line - shift.2) freq) := by
  obtain ⟨hcompact, hsmooth⟩ := hasCompactSupport_contDiff_phasedShearSymbol_of_bandCutoffs
    (center := center) phase hhigh hlow hleft hright hvertical hleftSupp hrightSupp hverticalSupp
  rw [← integral_inverseShearPhase_mul_phasedShearConvolution_eq_of_cutoffs phase hleftMeas
    hrightMeas hleftInt hrightInt
    (fun _ hmem ↦ shearBandCutoff_eq_one hleftOne hverticalOne hhigh
      (hleftBand hmem).1 (hleftBand hmem).2)
    (fun _ hmem ↦ shearBandCutoff_eq_one hrightOne hverticalOne hlow
      (hrightBand hmem).1 (hrightBand hmem).2) hcompact hsmooth.continuous line]
  obtain ⟨hkernel, hinv⟩ := integrable_phasedShearKernel_and_inversion phase _ _ hcompact hsmooth
  exact integral_inverseShearPhase_mul_phasedShearConvolution_eq_kernel phase _ _
    ((integrable_shearProjectionSpectrum_iff hleftMeas).mpr hleftInt)
    ((integrable_shearProjectionSpectrum_iff hrightMeas).mpr hrightInt) line hkernel hinv

theorem ae_shearProjectionDoubleDifference_eq_kernelCombination
    {left right : ℝ × ℝ → ℂ} {leftAngular rightAngular vertical : ℝ → ℝ}
    {high low upper : ℝ} (hhigh : 0 < high) (hlow : 0 < low)
    (hleft : ContDiff ℝ ∞ leftAngular) (hright : ContDiff ℝ ∞ rightAngular)
    (hvertical : ContDiff ℝ ∞ vertical)
    (hleftOne : EqOn leftAngular 1 (Icc (-upper) (-1)))
    (hrightOne : EqOn rightAngular 1 (Icc 0 (upper - 1)))
    (hverticalOne : EqOn vertical 1 {freq | |freq| ∈ Icc (1 / 2) 2})
    (hleftSupp : tsupport leftAngular ⊆ Icc (-upper - 1 / 4) (-3 / 4))
    (hrightSupp : tsupport rightAngular ⊆ Icc (-1 / 4) (upper - 3 / 4))
    (hverticalSupp : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4})
    (hleftSupport : HorizontallySupported left (Icc (-upper) (-1)))
    (hrightSupport : HorizontallySupported right (Icc 0 (upper - 1)))
    (hleftLp : MemLp left 2 volume) (hrightLp : MemLp right 2 volume)
    (hleftBand : VerticallyBandLimited left high) (hrightBand : VerticallyBandLimited right low) :
    ∃ leftSpectrum rightSpectrum : ℝ × ℝ → ℂ,
      Measurable leftSpectrum ∧ Measurable rightSpectrum ∧
      Integrable leftSpectrum ∧ Integrable rightSpectrum ∧
      support leftSpectrum ⊆ {point | point.1 ∈ Icc (-upper) (-1) ∧
        |point.2| ∈ Icc (high / 2) (2 * high)} ∧
      support rightSpectrum ⊆ {point | point.1 ∈ Icc 0 (upper - 1) ∧
        |point.2| ∈ Icc (low / 2) (2 * low)} ∧
      HasPlanarSpectrum (shearProjection left) (shearProjectionSpectrum leftSpectrum) ∧
      HasPlanarSpectrum (shearProjection right) (shearProjectionSpectrum rightSpectrum) ∧
      ∀ᵐ line : ℝ × ℝ ∂volume,
        let term := fun phase : Fin 3 ↦ ∫ shift : (ℝ × ℝ) × (ℝ × ℝ), phasedShearKernel phase
          (shearBandCutoff leftAngular vertical 0 high)
          (shearBandCutoff rightAngular vertical 0 low) shift *
          (∫ freq : ℝ × ℝ, shearProjectionSpectrum leftSpectrum freq *
            inverseShearPhase (line - shift.1) freq) *
          (∫ freq : ℝ × ℝ, shearProjectionSpectrum rightSpectrum freq *
            inverseShearPhase (line - shift.2) freq)
        shearProjectionDoubleDifference 1 left right line = term 0 - term 1 - term 2 +
          (shearSpectrumInverse leftSpectrum line *
            shearSpectrumInverse (fun point ↦ (point.1 : ℂ) * rightSpectrum point) line -
          shearSpectrumInverse (fun point ↦ (point.1 : ℂ) * leftSpectrum point) line *
            shearSpectrumInverse rightSpectrum line) := by
  have hsep : IsSeparated (Icc (-upper) (-1)) (Icc 0 (upper - 1)) 1 (2 * upper) := by
    intro first second hfirst hsecond
    exact ⟨by linarith [hfirst.2, hsecond.1], by linarith [hfirst.1, hsecond.2]⟩
  obtain ⟨leftSpectrum, rightSpectrum, hlMeas, hrMeas, hlInt, hrInt, hlSupport,
    hrSupport, hlPlanar, hrPlanar, heq⟩ :=
    ae_shearProjectionDoubleDifference_eq_spectralIntegral (Metric.isBounded_Icc _ _)
      (Metric.isBounded_Icc _ _) hsep hleftSupport hrightSupport hleftLp hrightLp
      hhigh hlow hleftBand hrightBand
  rw [isClosed_Icc.closure_eq] at hlSupport hrSupport
  refine ⟨leftSpectrum, rightSpectrum, hlMeas, hrMeas, hlInt, hrInt, hlSupport,
    hrSupport, hlPlanar, hrPlanar, ?_⟩
  have hweighted {input : ℝ × ℝ → ℂ} (hinput : Integrable input) {lower upper : ℝ}
      (hsupp : support input ⊆ Prod.fst ⁻¹' Icc lower upper) :
      Integrable (fun point : ℝ × ℝ ↦ (point.1 : ℂ) * input point) := by
    let weight (point : ℝ × ℝ) : ℂ := (Prod.fst ⁻¹' Icc lower upper).indicator
      (fun point : ℝ × ℝ ↦ (point.1 : ℂ)) point
    have hw : Measurable weight := by
      exact (Complex.continuous_ofReal.measurable.comp measurable_fst).indicator
        (measurableSet_Icc.preimage measurable_fst)
    have hnorm (point : ℝ × ℝ) : ‖weight point‖ ≤ max |lower| |upper| := by
      by_cases hpoint : point ∈ Prod.fst ⁻¹' Icc lower upper
      · dsimp only [weight]
        rw [indicator_of_mem hpoint, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [hpoint.1, neg_abs_le lower, le_max_left |lower| |upper|],
          by linarith [hpoint.2, le_abs_self upper, le_max_right |lower| |upper|]⟩
      · dsimp only [weight]
        rw [indicator_of_notMem hpoint, norm_zero]
        exact (abs_nonneg lower).trans (le_max_left _ _)
    refine (hinput.bdd_mul hw.aestronglyMeasurable (ae_of_all _ hnorm)).congr ?_
    filter_upwards with point
    by_cases hp : point ∈ Prod.fst ⁻¹' Icc lower upper
    · simp only [weight, indicator_of_mem hp]
    · have hz : input point = 0 := not_not.mp fun hn ↦ hp (hsupp hn)
      simp only [hz, mul_zero]
  have hlWeighted := hweighted hlInt (fun _ hp ↦ (hlSupport hp).1)
  have hrWeighted := hweighted hrInt (fun _ hp ↦ (hrSupport hp).1)
  have hkernel (phase : Fin 3) (line : ℝ × ℝ) :=
    integral_shearSpectrum_phase_eq_kernel_of_bandCutoffs (center := 0) phase hhigh hlow
      hlMeas hrMeas hlInt hrInt hleft hright hvertical hleftOne hrightOne hverticalOne
      hleftSupp hrightSupp hverticalSupp (by simpa only [sub_zero] using hlSupport)
      (by simpa only [sub_zero] using hrSupport) line
  filter_upwards [heq] with line hline
  dsimp only
  rw [hline, integral_shearDifferenceWeight_eq hlInt hrInt hlWeighted hrWeighted
    (leftWindow := Icc (-upper) (-1)) (rightWindow := Icc 0 (upper - 1))
    (fun _ hp ↦ (hlSupport hp).1) (fun _ hp ↦ (hrSupport hp).1) hsep]
  unfold phasedShearSpectrumIntegral
  rw [hkernel 0 line, hkernel 1 line, hkernel 2 line]

theorem eLpNorm_phasedShearConvolution_shearBandCutoff_le
    (upper : ℝ) {leftAngular rightAngular vertical : ℝ → ℝ}
    (hleft : ContDiff ℝ ∞ leftAngular) (hright : ContDiff ℝ ∞ rightAngular)
    (hvertical : ContDiff ℝ ∞ vertical)
    (hleftSupp : tsupport leftAngular ⊆ Icc (-upper - 1 / 4) (-3 / 4))
    (hrightSupp : tsupport rightAngular ⊆ Icc (-1 / 4) (upper - 3 / 4))
    (hverticalSupp : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4}) :
    ∃ constant : ℝ≥0∞, constant < (∞ : ℝ≥0∞) ∧
      ∀ (high low : ℝ), 1 ≤ low → low ≤ high → ∀ (phase : Fin 3),
        ∀ (left right : ℝ × ℝ → ℂ), MemLp left 2 volume → MemLp right 2 volume →
          let bound := if high / low ≤ 64 then low ^ (9 / 10 : ℝ) else
            if phase = 2 then low * min 1 ((low / (high / low)) ^ (-1 / 6 : ℝ)) else
              low ^ (5 / 6 : ℝ)
          eLpNorm (phasedShearConvolution phase (shearBandCutoff leftAngular vertical 0 high)
            (shearBandCutoff rightAngular vertical 0 low) left right) 2 volume ≤
              constant * ENNReal.ofReal bound * eLpNorm left 2 volume *
                eLpNorm right 2 volume := by
  let extent := max upper 1 + 1
  have hextent : upper ≤ extent ∧ 2 ≤ extent :=
    ⟨by dsimp [extent]; linarith [le_max_left upper 1],
      by dsimp [extent]; linarith [le_max_right upper 1]⟩
  have hleft' : support leftAngular ⊆ Icc (-extent) extent := by
    intro coord hcoord
    obtain ⟨hlower, hupper⟩ := hleftSupp (subset_tsupport _ hcoord)
    have hbound : upper + 1 / 4 ≤ extent := by dsimp [extent]; linarith [le_max_left upper 1]
    exact ⟨by linarith, by linarith [hextent.2]⟩
  have hright' : support rightAngular ⊆ Icc (-extent) extent := by
    intro coord hcoord
    obtain ⟨hlower, hupper⟩ := hrightSupp (subset_tsupport _ hcoord)
    exact ⟨by linarith [hextent.2], by linarith [hextent.1]⟩
  have hgap : IsSeparated (support leftAngular) (support rightAngular) (1 / 2) (2 * extent) := by
    intro first second hfirst hsecond
    exact ⟨by linarith [(hleftSupp (subset_tsupport _ hfirst)).2,
      (hrightSupp (subset_tsupport _ hsecond)).1],
      by linarith [(hleft' hfirst).1, (hright' hsecond).2]⟩
  obtain ⟨constant, hconstant, hbound⟩ := eLpNorm_phasedShearConvolution_le
    extent (1 / 2) (2 * extent) (by norm_num) leftAngular rightAngular vertical
    hleft hright hvertical hleft' hright' ((subset_tsupport vertical).trans hverticalSupp) hgap
  refine ⟨constant, hconstant, fun high low hlow hhigh phase left right hleftLp hrightLp ↦ ?_⟩
  have hcutoff (angular : ℝ → ℝ) (radius : ℝ) :
      shearBandCutoff angular vertical 0 radius = fun freq : ℝ × ℝ ↦
        (angular (freq.1 / freq.2) : ℂ) * (vertical (freq.2 / radius) : ℂ) := by
    funext freq
    rw [shearBandCutoff, sub_zero]
  dsimp only
  rw [hcutoff, hcutoff]
  exact hbound high low hlow hhigh phase left right hleftLp hrightLp

end Erdos352
