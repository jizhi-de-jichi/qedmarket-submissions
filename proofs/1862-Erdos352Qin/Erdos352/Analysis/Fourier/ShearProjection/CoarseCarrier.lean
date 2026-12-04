module

public import Erdos352.Analysis.Fourier.CutoffDecomposition
public import Erdos352.Analysis.Fourier.ShearProjection.CoarseCoefficients

import Erdos352.Analysis.Fourier.IntervalCoefficients
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Ring

public section

open Filter MeasureTheory Real Set
open scoped ContDiff Convolution FourierTransform

namespace Erdos352

@[expose] noncomputable def verticalFrequencyEnvelope (cutoff : ℝ → ℝ) (coarse carrier : ℝ)
    (input : ℝ × ℝ → ℂ) (point : ℝ × ℝ) : ℂ :=
  ∫ ordinate : ℝ,
    (𝓕⁻ (fun freq : ℝ ↦ (frequencyBlockSymbol cutoff unitTranslateBump coarse carrier freq : ℂ)))
      (point.2 - ordinate) * (𝐞 (-(carrier * ordinate)) • input (point.1, ordinate))

theorem ae_verticalFrequencyCutoff_eq_sum_envelope {cutoff : ℝ → ℝ} (hcont : Continuous cutoff)
    (hsupp : Function.support cutoff ⊆ Icc (-2) 2) {coarse : ℝ} (hcoarse : 0 < coarse)
    {input : ℝ × ℝ → ℂ} (hinput : Integrable input) :
    ∀ᵐ coord : ℝ ∂volume, ∀ ordinate : ℝ,
      verticalFrequencyCutoff cutoff coarse input (coord, ordinate) =
        ∑ carrier ∈ Finset.Icc (-⌊2 * coarse + 1⌋) ⌊2 * coarse + 1⌋,
          𝐞 ((carrier : ℝ) * ordinate) •
            verticalFrequencyEnvelope cutoff coarse carrier input (coord, ordinate) := by
  filter_upwards [ae_verticalFrequencyCutoff_eq_sum hcont hsupp hcoarse hinput] with coord heq
  intro ordinate
  rw [heq ordinate]
  refine Finset.sum_congr rfl fun carrier _ ↦ ?_
  rw [convolution_eq_swap]
  simp only [verticalFrequencyEnvelope, frequencyBlockSymbol_apply, Complex.ofReal_mul,
    ContinuousLinearMap.mul_apply']

private theorem continuous_fourierInv_frequencyBlockSymbol {cutoff : ℝ → ℝ}
    (hcutoff : Continuous cutoff) (coarse carrier : ℝ) :
    Continuous (𝓕⁻ (fun freq : ℝ ↦
      (frequencyBlockSymbol cutoff unitTranslateBump coarse carrier freq : ℂ))) := by
  let symbol (freq : ℝ) : ℂ := frequencyBlockSymbol cutoff unitTranslateBump coarse carrier freq
  have hsymbol : Integrable symbol := by
    simpa only [symbol, frequencyBlockSymbol_apply, Complex.ofReal_mul] using
      integrable_unitTranslateBump_mul_cutoff hcutoff coarse carrier
  have htransform : Continuous (𝓕 symbol) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hsymbol
  convert htransform.comp continuous_neg using 1
  funext ord
  exact Real.fourierInv_eq_fourier_neg symbol ord

theorem measurable_verticalFrequencyEnvelope {cutoff : ℝ → ℝ} (hcutoff : Continuous cutoff)
    (coarse carrier : ℝ) {input : ℝ × ℝ → ℂ} (hinput : Measurable input) :
    Measurable (verticalFrequencyEnvelope cutoff coarse carrier input) := by
  have hkernel := (continuous_fourierInv_frequencyBlockSymbol hcutoff coarse carrier).measurable
  have hphase : Measurable (fun ordinate : ℝ ↦ (𝐞 (-(carrier * ordinate)) : ℂ)) :=
    (continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp (by fun_prop)
  have hmeas : Measurable (fun pair : (ℝ × ℝ) × ℝ ↦
      (𝓕⁻ (fun freq : ℝ ↦ (frequencyBlockSymbol cutoff unitTranslateBump coarse carrier freq : ℂ)))
        (pair.1.2 - pair.2) * ((𝐞 (-(carrier * pair.2)) : ℂ) * input (pair.1.1, pair.2))) :=
    (hkernel.comp (measurable_fst.snd.sub measurable_snd)).mul
      ((hphase.comp measurable_snd).mul (hinput.comp (measurable_fst.fst.prodMk measurable_snd)))
  unfold verticalFrequencyEnvelope
  simp only [Circle.smul_def, smul_eq_mul]
  exact hmeas.stronglyMeasurable.integral_prod_right'.measurable

private theorem continuous_verticalFrequencyEnvelope {cutoff : ℝ → ℝ} (hcutoff : Continuous cutoff)
    (coarse carrier : ℝ) {input : ℝ × ℝ → ℂ} {coord : ℝ}
    (hint : Integrable (fun ordinate : ℝ ↦ input (coord, ordinate))) :
    Continuous (fun ordinate : ℝ ↦ verticalFrequencyEnvelope cutoff coarse carrier input
      (coord, ordinate)) := by
  let symbol (freq : ℝ) : ℂ := frequencyBlockSymbol cutoff unitTranslateBump coarse carrier freq
  let phase (ord : ℝ) : ℂ := 𝐞 (-(carrier * ord)) • input (coord, ord)
  have hsymbol : Integrable symbol := by
    simpa only [symbol, frequencyBlockSymbol_apply, Complex.ofReal_mul] using
      integrable_unitTranslateBump_mul_cutoff hcutoff coarse carrier
  have hkernel : Continuous (𝓕⁻ symbol) := by
    exact continuous_fourierInv_frequencyBlockSymbol hcutoff coarse carrier
  have hbdd : BddAbove (range fun ord : ℝ ↦ ‖𝓕⁻ symbol ord‖) := by
    refine ⟨∫ freq, ‖symbol freq‖, ?_⟩
    rintro _ ⟨ord, rfl⟩
    change ‖𝓕⁻ symbol ord‖ ≤ _
    rw [Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [Circle.norm_smul]
  have hphase : Integrable phase := by
    simpa only [phase, neg_mul] using integrable_fourierChar_smul hint (-carrier)
  have heq (ord : ℝ) : verticalFrequencyEnvelope cutoff coarse carrier input (coord, ord) =
      ((𝓕⁻ symbol) ⋆[ContinuousLinearMap.mul ℂ ℂ] phase) ord := by
    rw [convolution_eq_swap]
    simp only [verticalFrequencyEnvelope, symbol, phase, ContinuousLinearMap.mul_apply']
  simpa only [heq] using hbdd.continuous_convolution_left_of_integrable
    (ContinuousLinearMap.mul ℂ ℂ) hkernel hphase

@[expose] noncomputable def verticalFrequencyEnvelopeCoefficient (window cutoff : ℝ → ℝ)
    (coarse carrier coord center width shift ordinate : ℝ) (input : ℝ × ℝ → ℝ)
    (index : ℤ) : ℂ :=
  fourierCoeffOn (by norm_num : (-2 : ℝ) < 2) (fun parameter ↦ (window parameter : ℂ) *
    verticalFrequencyEnvelope cutoff coarse carrier (fun point ↦ (input point : ℂ))
      (coord, ordinate - shift / (coord - (center + width * parameter)))) index

theorem measurable_verticalFrequencyEnvelopeCoefficient {window cutoff : ℝ → ℝ}
    (hwindow : Measurable window) (hcutoff : Continuous cutoff) {input : ℝ × ℝ → ℝ}
    (hinput : Measurable input) (coarse carrier center width shift : ℝ) (index : ℤ) :
    Measurable (fun point : ℝ × ℝ ↦ verticalFrequencyEnvelopeCoefficient window cutoff
      coarse carrier point.1 center width shift point.2 input index) := by
  have henv := measurable_verticalFrequencyEnvelope hcutoff coarse carrier
    (Complex.continuous_ofReal.measurable.comp hinput)
  have hcoords : Measurable (fun pair : (ℝ × ℝ) × ℝ ↦
      (pair.1.1, pair.1.2 - shift / (pair.1.1 - (center + width * pair.2)))) := by fun_prop
  have hchar : Measurable (fun param : ℝ ↦ fourier (-index) (param : AddCircle ((2 : ℝ) - (-2)))) :=
    ((fourier (-index)).continuous.comp (AddCircle.continuous_mk' _)).measurable
  have hmeas : Measurable (fun pair : (ℝ × ℝ) × ℝ ↦
      fourier (-index) (pair.2 : AddCircle ((2 : ℝ) - (-2))) •
        ((window pair.2 : ℂ) * verticalFrequencyEnvelope cutoff coarse carrier
          (fun point ↦ (input point : ℂ))
          (pair.1.1, pair.1.2 - shift / (pair.1.1 - (center + width * pair.2))))) :=
    (hchar.comp measurable_snd).smul
      ((Complex.continuous_ofReal.measurable.comp (hwindow.comp measurable_snd)).mul
        (henv.comp hcoords))
  simp only [verticalFrequencyEnvelopeCoefficient,
    fourierCoeffOn_eq_integral _ _ (by norm_num : (-2 : ℝ) < 2),
    intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  exact (measurable_const (a := (1 / (2 - (-2)) : ℝ))).smul
    (hmeas.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (-2 : ℝ) 2))).measurable

private theorem verticalFrequencyEnvelope_eq_integral_exp (cutoff : ℝ → ℝ) (coarse carrier : ℝ)
    (input : ℝ × ℝ → ℝ) (coord ordinate : ℝ) :
    verticalFrequencyEnvelope cutoff coarse carrier (fun point ↦ (input point : ℂ))
      (coord, ordinate) = ∫ ord : ℝ,
        (𝓕⁻ (fun freq : ℝ ↦
          (frequencyBlockSymbol cutoff unitTranslateBump coarse carrier freq : ℂ)))
            (ordinate - ord) *
          (Complex.exp (-2 * Real.pi * Complex.I * carrier * ord) * (input (coord, ord) : ℂ)) := by
  unfold verticalFrequencyEnvelope
  refine integral_congr_ae (ae_of_all _ fun ord ↦ ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  congr 3
  push_cast
  ring

theorem exists_norm_verticalFrequencyEnvelopeCoefficient_le {window cutoff : ℝ → ℝ}
    (hwindow : ContDiff ℝ ∞ window) (hsupp : tsupport window ⊆ Ioo (-2) 2)
    (hcutoff : ContDiff ℝ ∞ cutoff) (hcompact : HasCompactSupport cutoff) :
    ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ (coarse carrier coord center width shift ordinate : ℝ) (input : ℝ × ℝ → ℝ)
        (index : ℤ), 1 ≤ coarse → 0 ≤ width → width ≤ 1 / 16 →
        (∀ parameter ∈ Icc (-2 : ℝ) 2, 1 / 2 ≤ coord - (center + width * parameter)) →
        shift ∈ Icc (0 : ℝ) 1 → Integrable (fun ord : ℝ ↦ input (coord, ord)) →
        (∀ᵐ ord : ℝ ∂volume, 0 ≤ input (coord, ord)) →
        ‖verticalFrequencyEnvelopeCoefficient window cutoff coarse carrier coord center width shift
          ordinate input index‖ ≤
          constant * (∫ ord : ℝ, coarseProjectionKernel (ordinate - ord) * input (coord, ord)) /
            (1 + |(index : ℝ)|) ^ 2 := by
  have hbump : HasCompactSupport unitTranslateBump :=
    isCompact_Icc.of_isClosed_subset isClosed_closure tsupport_unitTranslateBump_subset
  obtain ⟨constant, hconstant, hbound⟩ :=
    norm_fourierCoeffOn_window_mul_integral_fourierInv_frequencyBlockSymbol_le
      hwindow (subset_closure.trans hsupp) hcutoff contDiff_unitTranslateBump hcompact hbump
  refine ⟨constant, hconstant, ?_⟩
  intro coarse carrier coord center width shift ordinate input index hc hw hwidth hgap ht hi hn
  simpa only [verticalFrequencyEnvelopeCoefficient, verticalFrequencyEnvelope_eq_integral_exp]
    using hbound coarse carrier coord center width shift ordinate (fun ord ↦ input (coord, ord))
      index hc hw hwidth hgap ht hi hn

theorem hasSum_verticalFrequencyEnvelopeCoefficient {window cutoff : ℝ → ℝ}
    (hwindow : ContDiff ℝ ∞ window) (hsupp : tsupport window ⊆ Ioo (-2) 2)
    (hone : EqOn window (fun _ ↦ 1) (Icc (-(1 / 2 : ℝ)) (1 / 2)))
    (hcutoff : ContDiff ℝ ∞ cutoff) (hcompact : HasCompactSupport cutoff) :
    ∀ (coarse carrier coord center width shift ordinate : ℝ) (input : ℝ × ℝ → ℝ)
      {parameter : ℝ}, 1 ≤ coarse → 0 ≤ width → width ≤ 1 / 16 →
      (∀ pos ∈ Icc (-2 : ℝ) 2, 1 / 2 ≤ coord - (center + width * pos)) →
      shift ∈ Icc (0 : ℝ) 1 → Integrable (fun ord : ℝ ↦ input (coord, ord)) →
      (∀ᵐ ord : ℝ ∂volume, 0 ≤ input (coord, ord)) →
      parameter ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) →
      HasSum (fun index : ℤ ↦ verticalFrequencyEnvelopeCoefficient window cutoff coarse carrier
        coord center width shift ordinate input index *
        fourier index (parameter : AddCircle ((2 : ℝ) - (-2))))
        (verticalFrequencyEnvelope cutoff coarse carrier (fun point ↦ (input point : ℂ))
          (coord, ordinate - shift / (coord - (center + width * parameter)))) := by
  obtain ⟨constant, _, hbound⟩ :=
    exists_norm_verticalFrequencyEnvelopeCoefficient_le hwindow hsupp hcutoff hcompact
  intro coarse carrier coord center width shift ordinate input parameter hc hw hwidth hgap ht hi
    hn hp
  let envelope (pos : ℝ) : ℂ := verticalFrequencyEnvelope cutoff coarse carrier
    (fun point ↦ (input point : ℂ)) (coord, ordinate - shift / (coord - (center + width * pos)))
  let windowed (pos : ℝ) : ℂ := (window pos : ℂ) * envelope pos
  have hsection := continuous_verticalFrequencyEnvelope hcutoff.continuous coarse carrier
    (input := fun point ↦ (input point : ℂ)) (coord := coord) (Complex.ofRealCLM.integrable_comp hi)
  have hgap' : ∀ pos ∈ Icc (-2 : ℝ) 2, coord - (center + width * pos) ≠ 0 :=
    fun pos hpos ↦ ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hgap pos hpos))
  have hcont : ContinuousOn windowed (Icc (-2 : ℝ) 2) := by
    have harg : ContinuousOn (fun pos : ℝ ↦
        ordinate - shift / (coord - (center + width * pos))) (Icc (-2 : ℝ) 2) := by
      refine continuousOn_const.sub (continuousOn_const.div ?_ hgap')
      fun_prop
    exact (Complex.continuous_ofReal.comp hwindow.continuous).continuousOn.mul
      (hsection.comp_continuousOn harg)
  have hzero (pos : ℝ) (hpos : pos ∉ Ioo (-2 : ℝ) 2) : window pos = 0 :=
    Function.notMem_support.mp (fun hs ↦ hpos (hsupp (subset_closure hs)))
  have hperiod : windowed (-2) = windowed 2 := by
    simp only [windowed, hzero (-2) (by simp), hzero 2 (by simp), Complex.ofReal_zero, zero_mul]
  let period : ℝ := 2 - (-2)
  let : Fact (0 < period) := ⟨by norm_num [period]⟩
  have hend : (-2 : ℝ) + period = 2 := by norm_num [period]
  let lifted : C(AddCircle period, ℂ) :=
    ⟨AddCircle.liftIoc period (-2) windowed,
      AddCircle.liftIoc_continuous (hend.symm ▸ hperiod) (hend.symm ▸ hcont)⟩
  have hcoeff (index : ℤ) : fourierCoeff lifted index =
      verticalFrequencyEnvelopeCoefficient window cutoff coarse carrier coord center width shift
        ordinate input index := rfl
  have hsum : Summable (fourierCoeff lifted) := by
    apply Summable.of_norm
    have hmajorant : Summable (fun index : ℤ ↦
        (constant * ∫ ord : ℝ, coarseProjectionKernel (ordinate - ord) * input (coord, ord)) /
          (1 + |(index : ℝ)|) ^ 2) := by
      simpa only [mul_one_div] using summable_one_div_one_add_abs_sq.mul_left
        (constant * ∫ ord : ℝ, coarseProjectionKernel (ordinate - ord) * input (coord, ord))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun index ↦ ?_) hmajorant
    rw [hcoeff]
    exact hbound coarse carrier coord center width shift ordinate input index hc hw hwidth hgap
      ht hi hn
  have hp' : parameter ∈ Ioc (-2 : ℝ) ((-2 : ℝ) + period) := by
    rw [hend]
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have heq : lifted (parameter : AddCircle period) = envelope parameter := by
    change AddCircle.liftIoc period (-2) windowed (parameter : AddCircle period) = _
    rw [AddCircle.liftIoc_coe_apply hp']
    simp [windowed, hone hp]
  simpa only [heq, hcoeff, smul_eq_mul] using
    has_pointwise_sum_fourier_series_of_summable hsum (parameter : AddCircle period)

theorem hasSum_verticalFrequencyEnvelopeCoefficient_carrier_sub {window cutoff : ℝ → ℝ}
    (hwindow : ContDiff ℝ ∞ window) (hsupp : tsupport window ⊆ Ioo (-2) 2)
    (hone : EqOn window (fun _ ↦ 1) (Icc (-(1 / 2 : ℝ)) (1 / 2)))
    (hcutoff : ContDiff ℝ ∞ cutoff) (hcompact : HasCompactSupport cutoff)
    (coarse carrier coord center width ordinate : ℝ) (input : ℝ × ℝ → ℝ) {parameter : ℝ}
    (hc : 1 ≤ coarse) (hw : 0 ≤ width) (hwidth : width ≤ 1 / 16)
    (hgap : ∀ pos ∈ Icc (-2 : ℝ) 2, 1 / 2 ≤ coord - (center + width * pos))
    (hi : Integrable (fun ord : ℝ ↦ input (coord, ord)))
    (hn : ∀ᵐ ord : ℝ ∂volume, 0 ≤ input (coord, ord))
    (hp : parameter ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    let lift := 1 / (coord - (center + width * parameter))
    let envelope := verticalFrequencyEnvelope cutoff coarse carrier (fun point ↦ (input point : ℂ))
    HasSum (fun index : ℤ ↦
      𝐞 (carrier * ordinate) •
        ((Complex.exp (-2 * Real.pi * Complex.I * carrier * lift) *
            verticalFrequencyEnvelopeCoefficient window cutoff coarse carrier coord center width 1
              ordinate input index -
            verticalFrequencyEnvelopeCoefficient window cutoff coarse carrier coord center width 0
              ordinate input index) * fourier index (parameter : AddCircle ((2 : ℝ) - (-2)))))
      (𝐞 (carrier * (ordinate - lift)) • envelope (coord, ordinate - lift) -
        𝐞 (carrier * ordinate) • envelope (coord, ordinate)) := by
  dsimp only
  let lift := 1 / (coord - (center + width * parameter))
  let phase := Complex.exp (-2 * Real.pi * Complex.I * carrier * lift)
  have hphase : ((𝐞 (carrier * (ordinate - lift)) : Circle) : ℂ) =
      (𝐞 (carrier * ordinate) : ℂ) * phase := by
    have heq : carrier * (ordinate - lift) = carrier * ordinate + -(carrier * lift) := by ring
    rw [heq, Real.fourierChar.map_add_eq_mul, Circle.coe_mul]
    congr 1
    rw [Real.fourierChar_apply]
    unfold phase
    congr 1
    push_cast
    ring
  have hs := hasSum_verticalFrequencyEnvelopeCoefficient hwindow hsupp hone hcutoff hcompact
    coarse carrier coord center width 1 ordinate input (parameter := parameter)
    hc hw hwidth hgap (by simp) hi hn hp
  have hu := hasSum_verticalFrequencyEnvelopeCoefficient hwindow hsupp hone hcutoff hcompact
    coarse carrier coord center width 0 ordinate input (parameter := parameter)
    hc hw hwidth hgap (by simp) hi hn hp
  simp only [zero_div, sub_zero] at hu
  change HasSum _ (𝐞 (carrier * (ordinate - lift)) • _ - 𝐞 (carrier * ordinate) • _)
  simp only [Circle.smul_def, smul_eq_mul, hphase, mul_assoc]
  rw [← mul_sub]
  apply (((hs.mul_left phase).sub hu).mul_left (𝐞 (carrier * ordinate) : ℂ)).congr_fun
  intro index
  unfold phase lift
  ring_nf

end Erdos352
