module

public import Erdos352.Analysis.Fourier.ShearProjection.Defs
public import Erdos352.Analysis.Fourier.ShearProjection.Kernel
public import Erdos352.Analysis.Fourier.VerticalEnergy
public import Erdos352.Analysis.Fourier.VerticalSmoothing
public import Erdos352.Analysis.Fourier.VerticalSpectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Erdos352.Analysis.Fourier.Inversion
import Erdos352.Analysis.Fourier.ProjectionWeight
import Erdos352.Analysis.Fourier.ShearProjection.Congruence
import Erdos352.Analysis.Fourier.ShearProjection.Slice
import Erdos352.Analysis.Fourier.VerticalPlancherel
import Erdos352.Analysis.GeometricMeasure.PlaneCoordinates
import Erdos352.Analysis.Integration.FiberScaling
import Erdos352.Analysis.Integration.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

public section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace Erdos352

@[expose] def HasPlanarSpectrum (input spectrum : ℝ × ℝ → ℂ) : Prop :=
  ∃ (input_mem : MemLp
      (fun point : EuclideanSpace ℝ (Fin 2) ↦ input (point 0, point 1)) 2 volume)
    (spectrum_mem : MemLp
      (fun point : EuclideanSpace ℝ (Fin 2) ↦ spectrum (point 0, point 1)) 2 volume),
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 2)) ℂ) (input_mem.toLp _) =
      spectrum_mem.toLp _

@[expose] noncomputable def shearProjectionSpectrum (spectrum : ℝ × ℝ → ℂ)
    (point : ℝ × ℝ) : ℂ :=
  spectrum (point.1 / point.2, point.2) / |point.2|

private lemma ae_frequency_ne_zero : ∀ᵐ freq : ℝ ∂volume, freq ≠ 0 := by
  simp [ae_iff]

private lemma measurable_shearProjectionSpectrum {spectrum : ℝ × ℝ → ℂ}
    (hspectrum : Measurable spectrum) : Measurable (shearProjectionSpectrum spectrum) := by
  unfold shearProjectionSpectrum
  exact (hspectrum.comp ((measurable_fst.div measurable_snd).prodMk measurable_snd)).div
    (Complex.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp measurable_snd))

private lemma shearProjectionSpectrum_congr_ae {left right : ℝ × ℝ → ℂ}
    (heq : left =ᵐ[volume] right) :
    shearProjectionSpectrum left =ᵐ[volume] shearProjectionSpectrum right := by
  have hpull := (quasiMeasurePreserving_mul_fst (scale := Inv.inv)
      measurable_inv (ae_frequency_ne_zero.mono fun _ h ↦ inv_ne_zero h)).ae heq
  filter_upwards [hpull] with point hpoint
  simpa only [shearProjectionSpectrum, div_eq_mul_inv, mul_comm point.1] using
    congrArg (fun value : ℂ ↦ value / ((|point.2| : ℝ) : ℂ)) hpoint

private lemma shearProjectionSpectrum_lintegral {spectrum : ℝ × ℝ → ℂ}
    (hmeas : Measurable spectrum) (power : ℕ) :
    (∫⁻ point : ℝ × ℝ, ENNReal.ofReal (‖shearProjectionSpectrum spectrum point‖ ^ power)) =
      ∫⁻ point : ℝ × ℝ, ENNReal.ofReal (|point.2| * (‖spectrum point‖ / |point.2|) ^ power) := by
  let weighted (point : ℝ × ℝ) := ENNReal.ofReal ((‖spectrum point‖ / |point.2|) ^ power)
  have hweighted : Measurable weighted := by fun_prop
  have hchange := lintegral_prod_comp_mul_fst hweighted (scale := Inv.inv)
    measurable_inv (ae_frequency_ne_zero.mono fun _ h ↦ inv_ne_zero h)
  simp only [shearProjectionSpectrum, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_abs]
  simpa only [weighted, div_eq_mul_inv, inv_inv, mul_comm _ (_⁻¹ : ℝ),
    ← ENNReal.ofReal_mul (abs_nonneg _)] using hchange

private lemma integrable_of_bounded_band {spectrum : ℝ × ℝ → ℂ}
    (hspectrum : MemLp spectrum 2 volume) {bound radius : ℝ}
    (hsupport : HorizontallySupported spectrum (Icc (-bound) bound))
    (hband : ∀ᵐ point : ℝ × ℝ ∂volume,
      |point.2| ∉ Icc (radius / 2) (2 * radius) → spectrum point = 0) :
    Integrable spectrum := by
  let rectangle := Icc ((-bound, -(2 * radius)) : ℝ × ℝ) (bound, 2 * radius)
  have hcompact : IsCompact rectangle := isCompact_Icc
  let : IsFiniteMeasure (volume.restrict rectangle) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcompact.measure_lt_top⟩
  have hzero : rectangle.indicator spectrum =ᵐ[volume] spectrum := by
    filter_upwards [hsupport, hband] with point hhorizontal hvertical
    by_cases hpoint : point ∈ rectangle
    · exact indicator_of_mem hpoint _
    · rw [indicator_of_notMem hpoint]
      by_contra hne
      have hfirst : point.1 ∈ Icc (-bound) bound := by
        by_contra h; exact hne (hhorizontal h).symm
      have hsecond : |point.2| ∈ Icc (radius / 2) (2 * radius) := by
        by_contra h; exact hne (hvertical h).symm
      exact hpoint ⟨⟨hfirst.1, (abs_le.mp hsecond.2).1⟩, ⟨hfirst.2, (abs_le.mp hsecond.2).2⟩⟩
  have hlocal : IntegrableOn spectrum rectangle := (hspectrum.restrict rectangle).integrable
    (by norm_num)
  exact (hlocal.integrable_indicator hcompact.measurableSet).congr hzero

private lemma shearProjectionSpectrum_norm {spectrum : ℝ × ℝ → ℂ}
    (hmeas : Measurable spectrum) :
    (∫⁻ point : ℝ × ℝ, ‖shearProjectionSpectrum spectrum point‖ₑ ^ 2) =
      ∫⁻ point : ℝ × ℝ, ENNReal.ofReal (‖spectrum point‖ ^ 2 / |point.2|) := by
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [shearProjectionSpectrum_lintegral hmeas]
  apply lintegral_congr_ae
  filter_upwards [quasiMeasurePreserving_snd.ae ae_frequency_ne_zero] with point hp
  congr 1
  field_simp [abs_ne_zero.mpr hp]

private lemma integrable_shearProjectionSpectrum {spectrum : ℝ × ℝ → ℂ}
    (hmeas : Measurable spectrum) (hintegrable : Integrable spectrum) :
    Integrable (shearProjectionSpectrum spectrum) := by
  refine ⟨(measurable_shearProjectionSpectrum hmeas).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  calc
    _ = ∫⁻ point : ℝ × ℝ, ENNReal.ofReal (|point.2| * (‖spectrum point‖ / |point.2|)) := by
      simpa only [pow_one] using shearProjectionSpectrum_lintegral hmeas 1
    _ = ∫⁻ point, ENNReal.ofReal ‖spectrum point‖ := by
      apply lintegral_congr_ae
      filter_upwards [quasiMeasurePreserving_snd.ae ae_frequency_ne_zero] with point hp
      congr 1
      field_simp [abs_ne_zero.mpr hp]
    _ < ∞ := (hasFiniteIntegral_iff_norm spectrum).mp hintegrable.2

private lemma memLp_shearProjectionSpectrum {spectrum : ℝ × ℝ → ℂ}
    (hmeas : Measurable spectrum) (hspectrum : MemLp spectrum 2 volume) {radius : ℝ}
    (hradius : 0 < radius) (hband : ∀ᵐ point : ℝ × ℝ ∂volume,
      |point.2| ∉ Icc (radius / 2) (2 * radius) → spectrum point = 0) :
    MemLp (shearProjectionSpectrum spectrum) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (measurable_shearProjectionSpectrum hmeas).aestronglyMeasurable).mpr ?_
  refine ⟨((measurable_shearProjectionSpectrum hmeas).norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [shearProjectionSpectrum_norm hmeas]
  have hfinite := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).mp
    ((memLp_two_iff_integrable_sq_norm hspectrum.aestronglyMeasurable).mp hspectrum).2
  calc
    _ ≤ ∫⁻ point : ℝ × ℝ, ENNReal.ofReal ((radius / 2)⁻¹) *
        ENNReal.ofReal (‖spectrum point‖ ^ 2) := by
      apply lintegral_mono_ae
      filter_upwards [hband] with point hp
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      by_cases hmem : |point.2| ∈ Icc (radius / 2) (2 * radius)
      · rw [div_eq_inv_mul]
        have hr : 0 < radius / 2 := by positivity
        exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hr.trans_le hmem.1) hr).2 hmem.1)
          (sq_nonneg _)
      · simp [hp hmem]
    _ < ∞ := by
      rw [lintegral_const_mul _ (by fun_prop)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite

private lemma real_inner_planeEquiv (left right : ℝ × ℝ) :
    ⟪planeEquiv left, planeEquiv right⟫ = left.1 * right.1 + left.2 * right.2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [planeEquiv_apply, planePoint, mul_comm]

private lemma shearProjection_eq_fourierInv {spectrum : ℝ × ℝ → ℂ}
    (hmeas : Measurable spectrum) (hintegrable : Integrable spectrum) (line : ℝ × ℝ) :
    shearProjection (fun point ↦ 𝓕⁻ (fun freq : ℝ ↦ spectrum (point.1, freq)) point.2) line =
      (𝓕⁻ (shearProjectionSpectrum spectrum ∘ planeEquiv.symm)) (planeEquiv line) := by
  let phase (point : ℝ × ℝ) := Real.fourierChar (point.1 * line.1 + point.2 * line.2)
  let phase' (point : ℝ × ℝ) := Real.fourierChar (point.2 * (line.2 + line.1 * point.1))
  have hphase : Measurable (fun point ↦ (phase point : ℂ)) :=
    (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))).measurable
  have hphase' : Measurable (fun point ↦ (phase' point : ℂ)) :=
    (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))).measurable
  have hfirst : Integrable (fun point ↦ phase' point • spectrum point) := by
    exact hintegrable.mono ((hphase'.mul hmeas).aestronglyMeasurable)
      (ae_of_all _ fun point ↦ le_of_eq (Circle.norm_smul _ _))
  have hsecond : Integrable (fun point ↦ phase point • shearProjectionSpectrum spectrum point) :=
    (integrable_shearProjectionSpectrum hmeas hintegrable).mono
      ((hphase.mul (measurable_shearProjectionSpectrum hmeas)).aestronglyMeasurable)
      (ae_of_all _ fun point ↦ le_of_eq (Circle.norm_smul _ _))
  rw [Real.fourierInv_eq,
    ← measurePreserving_planeEquiv.integral_comp planeEquiv.measurableEmbedding]
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply, real_inner_planeEquiv]
  have hleft : shearProjection
      (fun point ↦ 𝓕⁻ (fun freq : ℝ ↦ spectrum (point.1, freq)) point.2) line =
      ∫ point : ℝ × ℝ, phase' point • spectrum point := by
    simp only [shearProjection, Real.fourierInv_eq, Real.inner_apply]
    change (∫ coord : ℝ, ∫ freq : ℝ,
      Real.fourierChar (freq * (line.2 + line.1 * coord)) • spectrum (coord, freq)) =
      ∫ point : ℝ × ℝ, phase' point • spectrum point ∂(volume : Measure ℝ).prod volume
    exact (integral_prod _ hfirst).symm
  rw [hleft]
  change (∫ point, phase' point • spectrum point ∂(volume : Measure ℝ).prod volume) =
    ∫ point, phase point • shearProjectionSpectrum spectrum point ∂(volume : Measure ℝ).prod volume
  rw [integral_prod_symm _ hfirst, integral_prod_symm _ hsecond]
  apply integral_congr_ae
  filter_upwards [ae_frequency_ne_zero] with freq hfreq
  let integrand (coord : ℝ) := phase' (coord, freq) • spectrum (coord, freq)
  have hphaseEq (coord : ℝ) : phase (coord, freq) = phase' (coord / freq, freq) := by
    unfold phase phase'
    congr 1
    dsimp only
    field_simp
    ring
  have hrewrite (coord : ℝ) :
      phase (coord, freq) • shearProjectionSpectrum spectrum (coord, freq) =
        |freq|⁻¹ • integrand (coord / freq) := by
    rw [hphaseEq]
    simp only [shearProjectionSpectrum, integrand, Circle.smul_def, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_inv, div_eq_mul_inv]
    ac_rfl
  change (∫ coord : ℝ, integrand coord) =
    ∫ coord : ℝ, phase (coord, freq) • shearProjectionSpectrum spectrum (coord, freq)
  simp_rw [hrewrite]
  rw [integral_smul, Measure.integral_comp_div, smul_smul,
    inv_mul_cancel₀ (abs_ne_zero.mpr hfreq), one_smul]

theorem hasPlanarSpectrum_shearProjection {input spectrum : ℝ × ℝ → ℂ}
    (inputL2 : MemLp input 2 volume) (spectrumL2 : MemLp spectrum 2 volume)
    (hspectrum : HasVerticalSpectrum input spectrum) (radius : ℝ) (hradius : 0 < radius)
    (hband : ∀ᵐ point : ℝ × ℝ ∂volume,
      |point.2| ∉ Icc (radius / 2) (2 * radius) → spectrum point = 0)
    (window : Set ℝ) (hbounded : Bornology.IsBounded window)
    (hsupport : HorizontallySupported input window) :
    HasPlanarSpectrum (shearProjection input) (shearProjectionSpectrum spectrum) ∧
      (∫⁻ line : ℝ × ℝ, ‖shearProjection input line‖ₑ ^ 2) =
        ∫⁻ point : ℝ × ℝ, ENNReal.ofReal (‖spectrum point‖ ^ 2 / |point.2|) := by
  let representative := spectrumL2.aemeasurable.mk spectrum
  have hmeas : Measurable representative := spectrumL2.aemeasurable.measurable_mk
  have heq : spectrum =ᵐ[volume] representative := spectrumL2.aemeasurable.ae_eq_mk
  have hrepL2 := spectrumL2.ae_eq heq
  have hrepBand : ∀ᵐ point : ℝ × ℝ ∂volume,
      |point.2| ∉ Icc (radius / 2) (2 * radius) → representative point = 0 := by
    filter_upwards [heq, hband] with point hp hb hout
    exact hp.symm.trans (hb hout)
  obtain ⟨bound, hbound⟩ := hbounded.subset_closedBall (0 : ℝ)
  have hsupport' : HorizontallySupported input (Icc (-bound) bound) := by
    filter_upwards [hsupport] with point hpoint hout
    apply hpoint
    intro hmem
    exact hout (abs_le.mp (by simpa [Real.dist_eq] using hbound hmem))
  have hspectral := hspectrum.congr_ae EventuallyEq.rfl heq
  have hrepSupport := hspectral.horizontallySupported measurableSet_Icc hsupport' hmeas.aemeasurable
  have hrepInt := integrable_of_bounded_band hrepL2 hrepSupport hrepBand
  have hdensityInt := integrable_shearProjectionSpectrum hmeas hrepInt
  have hdensityL2 := memLp_shearProjectionSpectrum hmeas hrepL2 hradius hrepBand
  let coordinates := planeEquiv.symm
  have hcoord : MeasurePreserving coordinates := measurePreserving_planeEquiv.symm
  have hspec := hdensityL2.comp_measurePreserving hcoord
  let spectralLp := hspec.toLp (shearProjectionSpectrum representative ∘ coordinates)
  let projectionLp : Lp (α := EuclideanSpace ℝ (Fin 2)) ℂ 2 volume := 𝓕⁻ spectralLp
  have hproject : (projectionLp : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      shearProjection input ∘ coordinates := by
    refine (hspec.fourierInv_toLp_ae_eq
      (hcoord.integrable_comp_of_integrable hdensityInt)).trans ?_
    have hlines := shearProjection_congr_ae
      (hspectral.ae_eq_fourierInv hrepInt inputL2.aemeasurable)
    filter_upwards [hcoord.quasiMeasurePreserving.ae hlines] with point hp
    simpa only [coordinates, Function.comp_apply, MeasurableEquiv.apply_symm_apply] using
      (shearProjection_eq_fourierInv hmeas hrepInt (coordinates point)).symm.trans hp.symm
  have hprojectMem := (Lp.memLp projectionLp).ae_eq hproject
  have hspecEq := shearProjectionSpectrum_congr_ae heq
  have hspecEq' : (shearProjectionSpectrum representative ∘ coordinates) =ᵐ[volume]
      (shearProjectionSpectrum spectrum ∘ coordinates) :=
    hcoord.quasiMeasurePreserving.ae hspecEq.symm
  have hspecInput := hspec.ae_eq hspecEq'
  have hprojectToLp : hprojectMem.toLp _ = projectionLp := by
    rw [← (Lp.memLp projectionLp).toLp_congr hprojectMem hproject, Lp.toLp_coeFn]
  refine ⟨⟨hprojectMem, hspecInput, ?_⟩, ?_⟩
  · change (Lp.fourierTransformₗᵢ _ ℂ) (hprojectMem.toLp _) = hspecInput.toLp _
    rw [hprojectToLp, ← hspec.toLp_congr hspecInput hspecEq']
    exact LinearIsometryEquiv.apply_symm_apply _ _
  · have hnorm : ‖projectionLp‖ₑ = ‖spectralLp‖ₑ := by
      simp only [projectionLp, ← ofReal_norm]
      exact congrArg ENNReal.ofReal ((Lp.fourierTransformₗᵢ _ ℂ).symm.norm_map _)
    calc
      (∫⁻ line : ℝ × ℝ, ‖shearProjection input line‖ₑ ^ 2) =
          ∫⁻ line : EuclideanSpace ℝ (Fin 2), ‖shearProjection input (coordinates line)‖ₑ ^ 2 :=
        (hcoord.lintegral_comp_emb coordinates.measurableEmbedding _).symm
      _ = ∫⁻ line, ‖projectionLp line‖ₑ ^ 2 :=
        lintegral_congr_ae (hproject.symm.mono fun _ h ↦ by
          simp only [Function.comp_apply] at h
          simp only [h])
      _ = ‖projectionLp‖ₑ ^ 2 := by
        rw [lintegral_sq_enorm_eq_eLpNorm_sq (Lp.aestronglyMeasurable _), Lp.enorm_def]
      _ = ‖spectralLp‖ₑ ^ 2 := by rw [hnorm]
      _ = ∫⁻ point : EuclideanSpace ℝ (Fin 2),
          ‖shearProjectionSpectrum representative (coordinates point)‖ₑ ^ 2 := by
        change ‖spectralLp‖ₑ ^ 2 =
          ∫⁻ point, ‖(shearProjectionSpectrum representative ∘ coordinates) point‖ₑ ^ 2
        rw [lintegral_sq_enorm_eq_eLpNorm_sq hspec.aestronglyMeasurable, Lp.enorm_toLp hspec]
      _ = ∫⁻ point : ℝ × ℝ, ‖shearProjectionSpectrum representative point‖ₑ ^ 2 :=
        hcoord.lintegral_comp ((measurable_shearProjectionSpectrum hmeas).enorm.pow_const 2)
      _ = ∫⁻ point : ℝ × ℝ, ENNReal.ofReal (‖spectrum point‖ ^ 2 / |point.2|) := by
        rw [shearProjectionSpectrum_norm hmeas]
        exact lintegral_congr_ae (heq.symm.mono fun _ hp ↦ by simp only [hp])

private lemma verticalFrequencyWeight_abs_le_one (freq : ℝ) :
    verticalFrequencyWeight |freq| ≤ 1 := by
  unfold verticalFrequencyWeight
  split_ifs with hfreq
  · norm_num
  · rcases le_or_gt |freq| 1 with hle | hgt
    · exact (min_le_left _ _).trans (Real.rpow_le_one (abs_nonneg _) hle (by norm_num))
    · exact (min_le_right _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos hgt.le (by norm_num))

private lemma verticalEnergy_one_one_lt_top {input : ℝ × ℝ → ℂ}
    (hinput : MemLp input 2 volume) (hint : Integrable input) : verticalEnergy 1 1 input < ∞ := by
  have hfinite := ((memLp_two_iff_integrable_sq_norm hinput.aestronglyMeasurable).1 hinput).2
  have hnonneg : ∀ᵐ point : ℝ × ℝ ∂volume, 0 ≤ ‖input point‖ ^ 2 :=
    ae_of_all _ fun _ ↦ sq_nonneg _
  have htop := (hasFiniteIntegral_iff_ofReal hnonneg).1 hfinite
  calc
    _ ≤ ∫⁻ point : ℝ × ℝ, ‖verticalFourier input point‖ₑ ^ 2 := by
      unfold verticalEnergy
      apply lintegral_mono
      intro point
      simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), one_mul, div_one]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_left (sq_nonneg _) (verticalFrequencyWeight_abs_le_one _))
    _ < ∞ := by
      rw [lintegral_sq_enorm_verticalFourier_eq hinput hint]
      simpa only [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)] using htop

private lemma verticalFourier_sub_of_integrable {left right : ℝ × ℝ → ℂ}
    (hleft : Integrable left) (hright : Integrable right) :
    verticalFourier (left - right) =ᵐ[volume] verticalFourier left - verticalFourier right := by
  have hleft' : ∀ᵐ point : ℝ × ℝ ∂volume, Integrable (fun ord : ℝ ↦ left (point.1, ord)) :=
    quasiMeasurePreserving_fst.ae hleft.prod_right_ae
  have hright' : ∀ᵐ point : ℝ × ℝ ∂volume, Integrable (fun ord : ℝ ↦ right (point.1, ord)) :=
    quasiMeasurePreserving_fst.ae hright.prod_right_ae
  filter_upwards [hleft', hright'] with point hl hr
  simp only [verticalFourier, Pi.sub_apply, Real.fourier_real_eq, smul_sub]
  apply integral_sub
  · exact (Real.fourierIntegral_convergent_iff' (L := (ContinuousLinearMap.mul ℝ ℝ))
      point.2).2 hl
  · exact (Real.fourierIntegral_convergent_iff' (L := (ContinuousLinearMap.mul ℝ ℝ))
      point.2).2 hr

theorem lintegral_norm_shearProjection_verticalSmoothing_sub_sq_le :
    ∃ constant : ℝ≥0∞, constant < ∞ ∧ ∀ input : ℝ × ℝ → ℂ,
      MemLp input 1 volume → MemLp input 2 volume →
      (∫⁻ line : ℝ × ℝ,
        ‖shearProjection (verticalSmoothing coarseProjectionKernel input - input) line‖ₑ ^ 2) ≤
        constant * verticalEnergy 1 1 input := by
  let kernel (ord : ℝ) := (coarseProjectionKernel ord : ℂ)
  let constant := max ((2 * ∫ ord, ‖kernel ord‖) ^ 2)
    ((2 * Real.pi * ∫ ord, |ord| * ‖kernel ord‖) ^ 2)
  have hconstant : 0 ≤ constant := (sq_nonneg _).trans (le_max_left _ _)
  have hkernel : Integrable kernel :=
    Complex.ofRealCLM.integrable_comp integrable_coarseProjectionKernel
  have hmoment : Integrable (fun ord : ℝ ↦ |ord| * ‖kernel ord‖) := by
    simpa only [kernel, Complex.norm_real] using integrable_abs_mul_norm_coarseProjectionKernel
  have hmass : (∫ ord, kernel ord) = 1 := by
    simp only [kernel, integral_complex_ofReal, integral_coarseProjectionKernel, Complex.ofReal_one]
  refine ⟨ENNReal.ofReal constant, ENNReal.ofReal_lt_top, ?_⟩
  intro input hinputL1 hinputL2
  let representative := hinputL2.aemeasurable.mk input
  have hm : Measurable representative := hinputL2.aemeasurable.measurable_mk
  have heq := hinputL2.aemeasurable.ae_eq_mk
  have hL2 := hinputL2.ae_eq heq
  have hint := (memLp_one_iff_integrable.mp hinputL1).congr heq
  let smoothed := verticalSmoothing coarseProjectionKernel representative
  let difference := smoothed - representative
  have hsmooth := integrable_verticalSmoothing continuous_coarseProjectionKernel.measurable
    integrable_coarseProjectionKernel hm hint
  have hdiff : Integrable difference := hsmooth.sub hint
  have hdm : Measurable difference :=
    (measurable_verticalSmoothing continuous_coarseProjectionKernel.measurable hm).sub hm
  have hphaseEq : verticalFourier difference =ᵐ[volume] fun point ↦
      (𝓕 kernel point.2 - 1) * verticalFourier representative point := by
    filter_upwards [verticalFourier_sub_of_integrable hsmooth hint,
      verticalFourier_verticalSmoothing integrable_coarseProjectionKernel hint] with point hsub hmul
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hmul]
    ring
  have hbound : (∫⁻ point : ℝ × ℝ,
      ENNReal.ofReal (‖verticalFourier difference point‖ ^ 2 / |point.2|)) ≤
      ENNReal.ofReal constant * verticalEnergy 1 1 representative := by
    unfold verticalEnergy
    rw [← lintegral_const_mul _]
    · apply lintegral_mono_ae
      filter_upwards [hphaseEq] with point hp
      simp only [hp, norm_mul, mul_pow, one_mul, div_one, ← ENNReal.ofReal_mul hconstant]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_div_right_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa only [hmass, constant] using
        norm_fourier_sub_integral_sq_div_le_verticalFrequencyWeight hkernel hmoment point.2
    · simp only [one_mul, div_one]
      have hweight : Measurable (fun point : ℝ × ℝ ↦ verticalFrequencyWeight |point.2|) :=
        measurable_verticalFrequencyWeight.comp (continuous_abs.measurable.comp measurable_snd)
      exact (hweight.mul ((measurable_verticalFourier hm).norm.pow_const 2)).ennreal_ofReal
  have hweighted := hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (verticalEnergy_one_one_lt_top hL2 hint))
  have hproj := lintegral_sq_enorm_shearProjection_eq hdm hdiff hweighted
  have hlines : shearProjection (verticalSmoothing coarseProjectionKernel input - input) =ᵐ[volume]
      shearProjection difference :=
    shearProjection_congr_ae ((verticalSmoothing_congr_ae _ heq).sub heq)
  have henergy : verticalEnergy 1 1 input = verticalEnergy 1 1 representative := by
    unfold verticalEnergy
    have hvertical : verticalFourier input =ᵐ[volume] verticalFourier representative :=
      verticalFourier_congr_ae heq
    exact lintegral_congr_ae (hvertical.mono fun _ hp ↦ by simp only [hp])
  calc
    _ = ∫⁻ line : ℝ × ℝ, ‖shearProjection difference line‖ₑ ^ 2 :=
      lintegral_congr_ae (hlines.mono fun _ hp ↦ by simp only [hp])
    _ ≤ _ := hproj.trans_le (henergy ▸ hbound)

end Erdos352
