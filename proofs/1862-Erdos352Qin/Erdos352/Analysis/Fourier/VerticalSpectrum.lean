module

public import Erdos352.Analysis.Fourier.VerticalFourier
public import Mathlib.Analysis.Fourier.LpSpace

import Erdos352.Analysis.Fourier.Inversion
import Erdos352.Analysis.Fourier.Plancherel
import Erdos352.Analysis.Fourier.VerticalPlancherel
import Erdos352.Analysis.Integration.LpNorm
import Erdos352.Analysis.Integration.LpSections
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod

public section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace Erdos352

@[expose] def HorizontallySupported (input : ℝ × ℝ → ℂ) (window : Set ℝ) : Prop :=
  ∀ᵐ point : ℝ × ℝ ∂volume, point.1 ∉ window → input point = 0

theorem HorizontallySupported.sub {left right : ℝ × ℝ → ℂ} {window : Set ℝ}
    (hleft : HorizontallySupported left window) (hright : HorizontallySupported right window) :
    HorizontallySupported (left - right) window := by
  filter_upwards [hleft, hright] with point hl hr hnot
  simp only [Pi.sub_apply, hl hnot, hr hnot, sub_zero]

theorem HorizontallySupported.mono {input : ℝ × ℝ → ℂ} {window larger : Set ℝ}
    (hsupport : HorizontallySupported input window) (hsubset : window ⊆ larger) :
    HorizontallySupported input larger := by
  filter_upwards [hsupport] with point hpoint houtside
  exact hpoint fun hmem ↦ houtside (hsubset hmem)

theorem HorizontallySupported.ae_eq_indicator {input : ℝ × ℝ → ℂ} {window : Set ℝ}
    (hsupport : HorizontallySupported input window) :
    input =ᵐ[volume] (Prod.fst ⁻¹' window).indicator input := by
  filter_upwards [hsupport] with point hpoint
  by_cases hmem : point.1 ∈ window
  · rw [indicator_of_mem (mem_preimage.mpr hmem)]
  · rw [indicator_of_notMem (mem_preimage.not.mpr hmem)]
    exact hpoint hmem

theorem HorizontallySupported.finsetSum {ι : Type*} (indices : Finset ι)
    {inputs : ι → ℝ × ℝ → ℂ} {window : Set ℝ}
    (hsupport : ∀ i ∈ indices, HorizontallySupported (inputs i) window) :
    HorizontallySupported (∑ i ∈ indices, inputs i) window := by
  have hall : ∀ᵐ point : ℝ × ℝ ∂volume,
      ∀ i ∈ indices, point.1 ∉ window → inputs i point = 0 :=
    (ae_ball_iff indices.finite_toSet.countable).mpr hsupport
  filter_upwards [hall] with point hpoint houtside
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ hpoint i hi houtside

@[expose] def HasVerticalSpectrum (input spectrum : ℝ × ℝ → ℂ) : Prop :=
  ∀ᵐ coord : ℝ ∂volume,
    ∃ (input_mem : MemLp (fun ord : ℝ ↦ input (coord, ord)) 2 volume)
      (spectrum_mem : MemLp (fun freq : ℝ ↦ spectrum (coord, freq)) 2 volume),
      (Lp.fourierTransformₗᵢ ℝ ℂ) (input_mem.toLp _) = spectrum_mem.toLp _

theorem HasVerticalSpectrum.congr_ae {input spectrum input' spectrum' : ℝ × ℝ → ℂ}
    (hspectrum : HasVerticalSpectrum input spectrum) (hinput : input =ᵐ[volume] input')
    (heq : spectrum =ᵐ[volume] spectrum') : HasVerticalSpectrum input' spectrum' := by
  filter_upwards [hspectrum, ae_ae_of_ae_prod hinput, ae_ae_of_ae_prod heq] with
    coord hspec hin hout
  obtain ⟨hinMem, houtMem, hspec⟩ := hspec
  have hinMem' := hinMem.ae_eq hin
  have houtMem' := houtMem.ae_eq hout
  exact ⟨hinMem', houtMem', by
    rwa [← hinMem.toLp_congr hinMem' hin, ← houtMem.toLp_congr houtMem' hout]⟩

theorem HasVerticalSpectrum.ae_eq {input left right : ℝ × ℝ → ℂ}
    (hleft : HasVerticalSpectrum input left) (hright : HasVerticalSpectrum input right)
    (hleftMeas : AEMeasurable left volume) (hrightMeas : AEMeasurable right volume) :
    left =ᵐ[volume] right := by
  have hsections := (hleft.congr_ae EventuallyEq.rfl hleftMeas.ae_eq_mk).and
    (hright.congr_ae EventuallyEq.rfl hrightMeas.ae_eq_mk)
  have hrep : hleftMeas.mk left =ᵐ[volume] hrightMeas.mk right := by
    apply (ae_prod_iff_ae_ae
      (measurableSet_eq_fun hleftMeas.measurable_mk hrightMeas.measurable_mk)).2
    filter_upwards [hsections] with coord hcoord
    obtain ⟨⟨_, hl, hleftEq⟩, ⟨_, hr, hrightEq⟩⟩ := hcoord
    have heq := hleftEq.symm.trans hrightEq
    exact hl.coeFn_toLp.symm.trans (heq.symm ▸ hr.coeFn_toLp)
  exact hleftMeas.ae_eq_mk.trans (hrep.trans hrightMeas.ae_eq_mk.symm)

theorem HasVerticalSpectrum.horizontallySupported {input spectrum : ℝ × ℝ → ℂ}
    {window : Set ℝ} (hspectrum : HasVerticalSpectrum input spectrum)
    (hmeas : MeasurableSet window) (hsupport : HorizontallySupported input window)
    (hspecMeas : AEMeasurable spectrum volume) : HorizontallySupported spectrum window := by
  let representative := hspecMeas.mk spectrum
  have hrep : Measurable representative := hspecMeas.measurable_mk
  have hsections := hspectrum.congr_ae (EventuallyEq.rfl) hspecMeas.ae_eq_mk
  have hzero : HorizontallySupported representative window := by
    refine (ae_prod_iff_ae_ae (p := fun point : ℝ × ℝ ↦
      point.1 ∉ window → representative point = 0) ?_).2 ?_
    · have heq := measurableSet_eq_fun hrep measurable_const (g := fun _ ↦ (0 : ℂ))
      convert (measurable_fst hmeas).union heq using 1
      ext point
      by_cases hpoint : point.1 ∈ window <;> simp [hpoint]
    · filter_upwards [hsections, ae_ae_of_ae_prod hsupport] with coord hspec hinput
      obtain ⟨hin, hout, hfourier⟩ := hspec
      by_cases hmem : coord ∈ window
      · exact ae_of_all _ fun _ houtside ↦ (houtside hmem).elim
      · have hz : hin.toLp _ = 0 := by
          apply Lp.ext
          filter_upwards [hin.coeFn_toLp, hinput, Lp.coeFn_zero (E := ℂ) (p := 2)
            (μ := (volume : Measure ℝ))] with ord hinOrd hinputOrd hzeroOrd
          rw [hinOrd, hinputOrd hmem, hzeroOrd]
          rfl
        rw [hz, map_zero] at hfourier
        filter_upwards [hout.coeFn_toLp, Lp.coeFn_zero (E := ℂ) (p := 2)
          (μ := (volume : Measure ℝ))] with freq hpoint hzeroFreq _
        dsimp only [representative]
        rw [← hpoint, ← hfourier, hzeroFreq]
        rfl
  filter_upwards [hzero, hspecMeas.ae_eq_mk] with point hpoint heq houtside
  exact heq.trans (hpoint houtside)

theorem HasVerticalSpectrum.ae_eq_fourierInv {input spectrum : ℝ × ℝ → ℂ}
    (hspectrum : HasVerticalSpectrum input spectrum) (hintegrable : Integrable spectrum)
    (hmeas : AEMeasurable input volume) :
    input =ᵐ[volume] fun point ↦
      𝓕⁻ (fun freq : ℝ ↦ spectrum (point.1, freq)) point.2 := by
  let inverse (point : ℝ × ℝ) := 𝓕⁻ (fun freq : ℝ ↦ spectrum (point.1, freq)) point.2
  have hmrep : Measurable (fun point : ℝ × ℝ ↦
      𝓕⁻ (fun freq : ℝ ↦ hintegrable.aemeasurable.mk spectrum (point.1, freq)) point.2) := by
    simp_rw [Real.fourierInv_eq_fourier_neg]
    exact (measurable_verticalFourier hintegrable.aemeasurable.measurable_mk).comp
      (measurable_fst.prodMk measurable_snd.neg)
  have hmeq : inverse =ᵐ[volume] fun point ↦
      𝓕⁻ (fun freq : ℝ ↦ hintegrable.aemeasurable.mk spectrum (point.1, freq)) point.2 := by
    have hcoord := ae_ae_of_ae_prod hintegrable.aemeasurable.ae_eq_mk
    have hforall : ∀ᵐ point : ℝ × ℝ ∂volume,
        ∀ᵐ freq : ℝ ∂volume,
          spectrum (point.1, freq) = hintegrable.aemeasurable.mk spectrum (point.1, freq) :=
      (quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).ae hcoord
    filter_upwards [hforall] with point hpoint
    exact (Real.fourierInv_eq_fourier_neg _ _).trans
      ((Real.fourier_congr_ae hpoint _).trans (Real.fourierInv_eq_fourier_neg _ _).symm)
  have hminverse : AEMeasurable inverse volume := hmrep.aemeasurable.congr hmeq.symm
  have hsections : ∀ᵐ coord : ℝ ∂volume,
      (fun ord ↦ input (coord, ord)) =ᵐ[volume] fun ord ↦ inverse (coord, ord) := by
    filter_upwards [hspectrum, hintegrable.prod_right_ae] with coord hcoord hcoordInt
    obtain ⟨hin, hspec, hcoord⟩ := hcoord
    have heq := hspec.fourierInv_toLp_ae_eq hcoordInt
    change ((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hspec.toLp _) : ℝ → ℂ) =ᵐ[volume] _ at heq
    rw [← hcoord, LinearIsometryEquiv.symm_apply_apply] at heq
    exact hin.coeFn_toLp.symm.trans heq
  have hmk : hmeas.mk input =ᵐ[volume] hminverse.mk inverse := by
    apply (ae_prod_iff_ae_ae (p := fun point ↦
        hmeas.mk input point = hminverse.mk inverse point)
      (measurableSet_eq_fun hmeas.measurable_mk hminverse.measurable_mk)).2
    filter_upwards [hsections, ae_ae_of_ae_prod hmeas.ae_eq_mk,
      ae_ae_of_ae_prod hminverse.ae_eq_mk] with coord hcoord hin hout
    filter_upwards [hin, hcoord, hout] with ord hleft hsection hright
    exact hleft.symm.trans (hsection.trans hright)
  exact hmeas.ae_eq_mk.trans (hmk.trans hminverse.ae_eq_mk.symm)

theorem hasVerticalSpectrum_verticalFourier {input : ℝ × ℝ → ℂ}
    (hinput : MemLp input 2 volume) (hintegrable : Integrable input) :
    HasVerticalSpectrum input (verticalFourier input) := by
  have hsq := (memLp_two_iff_integrable_sq_norm hinput.aestronglyMeasurable).1 hinput
  filter_upwards [hintegrable.prod_right_ae, hsq.prod_right_ae] with coord hint hsqCoord
  have hmem := (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).2 hsqCoord
  have heq := hmem.fourier_toLp_ae_eq hint
  let spectrum : Lp (α := ℝ) ℂ 2 volume := 𝓕 (hmem.toLp _)
  have hspectrum := (Lp.memLp spectrum).ae_eq heq
  refine ⟨hmem, hspectrum, ?_⟩
  change spectrum = hspectrum.toLp _
  rw [← (Lp.memLp spectrum).toLp_congr hspectrum heq, Lp.toLp_coeFn]

theorem memLp_verticalFourier {input : ℝ × ℝ → ℂ} (hinput : MemLp input 2 volume)
    (hintegrable : Integrable input) : MemLp (verticalFourier input) 2 volume := by
  have hsq := (memLp_two_iff_integrable_sq_norm hinput.aestronglyMeasurable).1 hinput
  have hmeas := aemeasurable_verticalFourier hinput.aemeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2
    ⟨(hmeas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [lintegral_sq_enorm_verticalFourier_eq hinput hintegrable]
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).1 hsq.2

theorem HasVerticalSpectrum.sub {left right first second : ℝ × ℝ → ℂ}
    (hleft : HasVerticalSpectrum left first) (hright : HasVerticalSpectrum right second) :
    HasVerticalSpectrum (left - right) (first - second) := by
  filter_upwards [hleft, hright] with coord hl hr
  obtain ⟨hleftMem, hfirstMem, hl⟩ := hl
  obtain ⟨hrightMem, hsecondMem, hr⟩ := hr
  refine ⟨hleftMem.sub hrightMem, hfirstMem.sub hsecondMem, ?_⟩
  change (Lp.fourierTransformₗᵢ ℝ ℂ) ((hleftMem.sub hrightMem).toLp
      ((fun ord ↦ left (coord, ord)) - (fun ord ↦ right (coord, ord)))) =
    (hfirstMem.sub hsecondMem).toLp
      ((fun freq ↦ first (coord, freq)) - (fun freq ↦ second (coord, freq)))
  rw [MemLp.toLp_sub hleftMem hrightMem, MemLp.toLp_sub hfirstMem hsecondMem, map_sub, hl, hr]

theorem HasVerticalSpectrum.eLpNorm_eq {input spectrum : ℝ × ℝ → ℂ}
    (hspectrum : HasVerticalSpectrum input spectrum) (hin : AEStronglyMeasurable input volume)
    (hout : AEStronglyMeasurable spectrum volume) :
    eLpNorm spectrum 2 volume = eLpNorm input 2 volume := by
  have hnorm : (∫⁻ point, ‖spectrum point‖ₑ ^ 2) = ∫⁻ point, ‖input point‖ₑ ^ 2 := by
    change (∫⁻ point, ‖spectrum point‖ₑ ^ 2 ∂(volume : Measure ℝ).prod volume) =
      ∫⁻ point, ‖input point‖ₑ ^ 2 ∂(volume : Measure ℝ).prod volume
    rw [lintegral_prod _ (hout.aemeasurable.enorm.pow_const 2),
      lintegral_prod _ (hin.aemeasurable.enorm.pow_const 2)]
    apply lintegral_congr_ae
    filter_upwards [hspectrum] with coord hcoord
    obtain ⟨hinMem, houtMem, hcoord⟩ := hcoord
    rw [lintegral_sq_enorm_eq_eLpNorm_sq houtMem.aestronglyMeasurable,
      lintegral_sq_enorm_eq_eLpNorm_sq hinMem.aestronglyMeasurable,
      ← Lp.enorm_toLp houtMem, ← Lp.enorm_toLp hinMem, ← hcoord, ← ofReal_norm,
      (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map, ofReal_norm]
  rw [lintegral_sq_enorm_eq_eLpNorm_sq hout, lintegral_sq_enorm_eq_eLpNorm_sq hin] at hnorm
  have h := congrArg (fun value : ℝ≥0∞ ↦ value ^ (1 / 2 : ℝ)) hnorm
  have hsqrt (value : ℝ≥0∞) : (value ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = value := by
    rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    norm_num
  simpa only [hsqrt] using h

private lemma hasVerticalSpectrum_of_tendsto {inputs spectra : ℕ → Lp (α := ℝ × ℝ) ℂ 2 volume}
    {input spectrum : Lp (α := ℝ × ℝ) ℂ 2 volume}
    (hinputs : Tendsto inputs atTop (𝓝 input)) (hspectra : Tendsto spectra atTop (𝓝 spectrum))
    (hrel : ∀ index, HasVerticalSpectrum (inputs index) (spectra index)) :
    HasVerticalSpectrum input spectrum := by
  have hinLimit := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hinputs
  have houtLimit := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hspectra
  obtain ⟨first, hfirst, hinSections⟩ := exists_subseq_ae_tendsto_eLpNorm_prod_right
    (fun index ↦ Lp.memLp (inputs index)) (Lp.memLp input) hinLimit
  obtain ⟨second, hsecond, houtSections⟩ := exists_subseq_ae_tendsto_eLpNorm_prod_right
    (fun index ↦ Lp.memLp (spectra (first index))) (Lp.memLp spectrum)
    (houtLimit.comp hfirst.tendsto_atTop)
  have hrels : ∀ᵐ coord : ℝ ∂volume, ∀ index,
      ∃ (hin : MemLp (fun ord : ℝ ↦ inputs (first (second index)) (coord, ord)) 2 volume)
        (hout : MemLp (fun freq : ℝ ↦ spectra (first (second index)) (coord, freq)) 2 volume),
        (Lp.fourierTransformₗᵢ ℝ ℂ) (hin.toLp _) = hout.toLp _ := by
    rw [ae_all_iff]
    exact fun index ↦ hrel (first (second index))
  filter_upwards [hinSections, houtSections, hrels, (Lp.memLp input).prod_right_ae_two,
    (Lp.memLp spectrum).prod_right_ae_two] with coord hinlim houtlim hcoord hin hout
  choose hinSeq houtSeq hseq using hcoord
  let firstSections (index : ℕ) := (hinSeq index).toLp _
  let secondSections (index : ℕ) := (houtSeq index).toLp _
  have hfirstLim : Tendsto firstSections atTop (𝓝 (hin.toLp _)) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    simpa only [firstSections, Lp.edist_toLp_toLp, Pi.sub_def, Function.comp_def] using
      hinlim.comp hsecond.tendsto_atTop
  have hsecondLim : Tendsto secondSections atTop (𝓝 (hout.toLp _)) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    simpa only [secondSections, Lp.edist_toLp_toLp, Pi.sub_def] using houtlim
  refine ⟨hin, hout, tendsto_nhds_unique ?_ hsecondLim⟩
  have hlim := (Lp.fourierTransformₗᵢ ℝ ℂ).continuous.continuousAt.tendsto.comp hfirstLim
  exact hlim.congr hseq

theorem exists_hasVerticalSpectrum {input : ℝ × ℝ → ℂ} (hinput : MemLp input 2 volume) :
    ∃ spectrum : ℝ × ℝ → ℂ, MemLp spectrum 2 volume ∧ HasVerticalSpectrum input spectrum := by
  let inputLp := hinput.toLp input
  have hdense := Lp.simpleFunc.dense (E := ℂ) (μ := (volume : Measure (ℝ × ℝ)))
    (p := 2) ENNReal.ofNat_ne_top inputLp
  obtain ⟨approx, happrox, hconv⟩ := mem_closure_iff_seq_limit.mp hdense
  let functions (index : ℕ) := (⟨approx index, happrox index⟩ : Lp.simpleFunc ℂ 2 volume)
  let representatives (index : ℕ) := Lp.simpleFunc.toSimpleFunc (functions index)
  have hmem (index : ℕ) := Lp.simpleFunc.memLp (functions index)
  have hint (index : ℕ) : Integrable (representatives index) :=
    SimpleFunc.integrable_iff_finMeasSupp.mpr
      ((SimpleFunc.memLp_iff_finMeasSupp two_ne_zero ENNReal.ofNat_ne_top).mp (hmem index))
  have htransMem (index : ℕ) := memLp_verticalFourier (hmem index) (hint index)
  let spectra (index : ℕ) := (htransMem index).toLp (verticalFourier (representatives index))
  have hrep (index : ℕ) : (representatives index : ℝ × ℝ → ℂ) =ᵐ[volume] approx index :=
    Lp.simpleFunc.toSimpleFunc_eq_toFun (functions index)
  have hrel (index : ℕ) : HasVerticalSpectrum (approx index) (spectra index) :=
    (hasVerticalSpectrum_verticalFourier (hmem index) (hint index)).congr_ae (hrep index)
      (htransMem index).coeFn_toLp.symm
  have hedist (left right : ℕ) : edist (spectra left) (spectra right) =
      edist (approx left) (approx right) := by
    rw [Lp.edist_def, Lp.edist_def]
    exact ((hrel left).sub (hrel right)).eLpNorm_eq
      ((Lp.memLp (approx left)).sub (Lp.memLp (approx right))).aestronglyMeasurable
      ((Lp.memLp (spectra left)).sub (Lp.memLp (spectra right))).aestronglyMeasurable
  have hcauchy : CauchySeq spectra := by
    rw [EMetric.cauchySeq_iff]
    intro bound hbound
    obtain ⟨index, hindex⟩ := EMetric.cauchySeq_iff.mp hconv.cauchySeq bound hbound
    exact ⟨index, fun left hl right hr ↦ (hedist left right).trans_lt (hindex left hl right hr)⟩
  obtain ⟨spectrum, hlimit⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨spectrum, Lp.memLp spectrum, ?_⟩
  exact (hasVerticalSpectrum_of_tendsto hconv hlimit hrel).congr_ae hinput.coeFn_toLp
    EventuallyEq.rfl

end Erdos352
