module

public import Erdos352.Analysis.Fourier.ShearProjection.Plancherel
public import Erdos352.Analysis.Fourier.VerticalBand
public import Erdos352.Analysis.Integration.DyadicIntervals

import Erdos352.Analysis.Fourier.ShearProjection.Congruence
import Erdos352.Analysis.Integration.FiberScaling
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

public section

open Filter Function MeasureTheory MeasureTheory.Measure Set

namespace Erdos352

@[expose] noncomputable def inverseShearPhase (line point : ℝ × ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * (point.1 * line.1 + point.2 * line.2) : ℝ) * Complex.I)

@[expose] noncomputable def reciprocalShearPhase (frequency gap : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * frequency / gap)

private theorem norm_reciprocalShearPhase (frequency gap : ℝ) :
    ‖reciprocalShearPhase frequency gap‖ = 1 := by
  unfold reciprocalShearPhase
  rw [show (-2 * Real.pi * Complex.I * frequency / gap : ℂ) =
    ((-(2 * Real.pi * frequency) / gap : ℝ) : ℂ) * Complex.I by push_cast; ring1]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem norm_inverseShearPhase (line point : ℝ × ℝ) :
    ‖inverseShearPhase line point‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem inverseShearPhase_add (line left right : ℝ × ℝ) :
    inverseShearPhase line (left + right) =
      inverseShearPhase line left * inverseShearPhase line right := by
  unfold inverseShearPhase
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, Complex.ofReal_mul, Complex.ofReal_add]
  ring1

private theorem inverseShearPhase_mul_fst (line point : ℝ × ℝ) :
    inverseShearPhase line (point.2 * point.1, point.2) =
      Complex.exp (Complex.ofReal (2 * Real.pi * point.2 * (line.2 + line.1 * point.1)) *
        Complex.I) := by
  unfold inverseShearPhase
  congr 2
  push_cast
  ring1

private theorem sub_mul_sub_reciprocalShearPhase (first second gap : ℝ) :
    (reciprocalShearPhase first gap - 1) * (reciprocalShearPhase second gap - 1) =
      reciprocalShearPhase (first + second) gap - reciprocalShearPhase first gap -
        reciprocalShearPhase second gap + 1 := by
  have hadd : reciprocalShearPhase first gap * reciprocalShearPhase second gap =
      reciprocalShearPhase (first + second) gap := by
    unfold reciprocalShearPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring1
  calc
    _ = reciprocalShearPhase first gap * reciprocalShearPhase second gap -
        reciprocalShearPhase first gap - reciprocalShearPhase second gap + 1 := by ring1
    _ = _ := by rw [hadd]

private theorem integrable_mul_of_norm_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {weight input : α → ℂ} (hmeas : Measurable weight)
    (hinput : Integrable input μ) {bound : ℝ} (hbound : ∀ᵐ point ∂μ, ‖weight point‖ ≤ bound) :
    Integrable (fun point ↦ weight point * input point) μ := by
  refine (hinput.norm.const_mul bound).mono' (hmeas.aestronglyMeasurable.mul hinput.1) ?_
  filter_upwards [hbound] with point hp
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

private theorem verticalFourierInv_sub_eq_integral {spectrum : ℝ × ℝ → ℂ}
    {coord : ℝ} (hsection : Integrable (fun freq : ℝ ↦ spectrum (coord, freq)))
    (ordinate gap : ℝ) :
    verticalFourierInv spectrum (coord, ordinate - 1 / gap) -
        verticalFourierInv spectrum (coord, ordinate) = ∫ freq : ℝ,
      Complex.exp (Complex.ofReal (2 * Real.pi * freq * ordinate) * Complex.I) *
        (reciprocalShearPhase freq gap - 1) * spectrum (coord, freq) := by
  have hint (height : ℝ) : Integrable (fun freq : ℝ ↦
      Complex.exp (Complex.ofReal (2 * Real.pi * freq * height) * Complex.I) *
        spectrum (coord, freq)) :=
    integrable_mul_of_norm_le (by fun_prop) hsection
      (ae_of_all _ fun _ ↦ le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  rw [verticalFourierInv_eq_integral, verticalFourierInv_eq_integral,
    ← integral_sub (hint (ordinate - 1 / gap)) (hint ordinate)]
  apply integral_congr_ae
  filter_upwards with freq
  have hexp : Complex.ofReal (2 * Real.pi * freq * (ordinate - 1 / gap)) * Complex.I =
      Complex.ofReal (2 * Real.pi * freq * ordinate) * Complex.I +
        (-2 * Real.pi * Complex.I * freq / gap) := by push_cast; ring1
  rw [hexp, Complex.exp_add, reciprocalShearPhase]
  ring1

private def spectralRegroup : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) :=
  MeasurableEquiv.prodAssoc.trans <|
    ((MeasurableEquiv.refl ℝ).prodCongr <|
      MeasurableEquiv.prodAssoc.symm.trans <|
        (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).trans
          MeasurableEquiv.prodAssoc).trans MeasurableEquiv.prodAssoc.symm

private theorem spectralRegroup_preserving : MeasurePreserving spectralRegroup := by
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) :=
    Measure.measurePreserving_swap
  have hassoc : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ) :=
    volume_preserving_prodAssoc
  have hassoc' : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ ℝ × ℝ × (ℝ × ℝ)) :=
    volume_preserving_prodAssoc
  have hinner := (hassoc.comp (hswap.prod (MeasurePreserving.id volume))).comp
    (hassoc.symm MeasurableEquiv.prodAssoc)
  exact (hassoc'.symm MeasurableEquiv.prodAssoc).comp <|
    ((MeasurePreserving.id volume).prod hinner).comp hassoc'

private theorem integrable_shearProduct {left right : ℝ × ℝ → ℂ}
    {leftWindow rightWindow : Set ℝ} {upper : ℝ}
    (hleft : Integrable left) (hright : Integrable right)
    (hleftSupport : support left ⊆ Prod.fst ⁻¹' leftWindow)
    (hrightSupport : support right ⊆ Prod.fst ⁻¹' rightWindow)
    (hsep : IsSeparated leftWindow rightWindow 1 upper)
    {weight : ((ℝ × ℝ) × (ℝ × ℝ)) → ℂ} (hweight : Measurable weight)
    {bound : ℝ} (hbound : ∀ pair, ‖weight pair‖ ≤ bound) :
    Integrable (fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ((pair.2.1 - pair.1.1 : ℝ) : ℂ) * weight pair * (left pair.1 * right pair.2)) := by
  let allowed : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {pair | pair.2.1 - pair.1.1 ∈ Icc 1 upper}
  have hallowed : MeasurableSet allowed :=
    measurableSet_Icc.preimage (measurable_snd.fst.sub measurable_fst.fst)
  let multiplier : ((ℝ × ℝ) × (ℝ × ℝ)) → ℂ :=
    allowed.indicator fun pair ↦ ((pair.2.1 - pair.1.1 : ℝ) : ℂ) * weight pair
  have hmultiplier : Measurable multiplier := by
    refine ((Complex.continuous_ofReal.measurable.comp
      (measurable_snd.fst.sub measurable_fst.fst)).mul hweight).indicator hallowed
  have hprod : Integrable (fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦ left pair.1 * right pair.2) :=
    hleft.mul_prod hright
  have hnorm (pair : (ℝ × ℝ) × (ℝ × ℝ)) : ‖multiplier pair‖ ≤ max upper 0 * max bound 0 := by
    by_cases hmem : pair ∈ allowed
    · have hgap : pair.2.1 - pair.1.1 ∈ Icc 1 upper := hmem
      have hgap0 : 0 ≤ pair.2.1 - pair.1.1 :=
        (zero_le_one : (0 : ℝ) ≤ 1).trans hgap.1
      simp only [multiplier, indicator_of_mem hmem, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hgap0]
      exact mul_le_mul (hgap.2.trans (le_max_left _ _)) ((hbound pair).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
    · simp only [multiplier, indicator_of_notMem hmem, norm_zero]
      positivity
  refine (integrable_mul_of_norm_le hmultiplier hprod (ae_of_all _ hnorm)).congr ?_
  filter_upwards with pair
  by_cases hmem : pair ∈ allowed
  · simp only [multiplier, indicator_of_mem hmem]
  · by_cases hne : left pair.1 = 0
    · simp [hne]
    · have hrightZero : right pair.2 = 0 := by
        by_contra hrne
        exact hmem (hsep (hleftSupport hne) (hrightSupport hrne))
      simp [hrightZero]

private theorem norm_reciprocalShearPhase_sub_one_le (frequency gap : ℝ) :
    ‖reciprocalShearPhase frequency gap - 1‖ ≤ 2 := by
  simpa only [norm_reciprocalShearPhase, norm_one, one_add_one_eq_two] using
    norm_sub_le (reciprocalShearPhase frequency gap) (1 : ℂ)

@[expose] noncomputable def shearDifferenceWeight (line : ℝ × ℝ)
    (pair : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  inverseShearPhase line ((pair.1.2 * pair.1.1, pair.1.2) + (pair.2.2 * pair.2.1, pair.2.2)) *
    ((reciprocalShearPhase pair.1.2 (pair.2.1 - pair.1.1) - 1) *
      (reciprocalShearPhase pair.2.2 (pair.2.1 - pair.1.1) - 1))

theorem shearDifferenceWeight_eq (line : ℝ × ℝ) (pair : (ℝ × ℝ) × (ℝ × ℝ)) :
    shearDifferenceWeight line pair =
      let gap := pair.2.1 - pair.1.1
      inverseShearPhase line
        ((pair.1.2 * pair.1.1, pair.1.2) + (pair.2.2 * pair.2.1, pair.2.2)) *
        (reciprocalShearPhase (pair.1.2 + pair.2.2) gap - reciprocalShearPhase pair.1.2 gap -
          reciprocalShearPhase pair.2.2 gap + 1) := by
  unfold shearDifferenceWeight
  rw [sub_mul_sub_reciprocalShearPhase]

private theorem measurable_shearDifferenceWeight (line : ℝ × ℝ) :
    Measurable (shearDifferenceWeight line) := by
  unfold shearDifferenceWeight inverseShearPhase reciprocalShearPhase
  fun_prop

private theorem norm_shearDifferenceWeight_le (line : ℝ × ℝ)
    (pair : (ℝ × ℝ) × (ℝ × ℝ)) : ‖shearDifferenceWeight line pair‖ ≤ 4 := by
  rw [shearDifferenceWeight, norm_mul, norm_inverseShearPhase, one_mul, norm_mul]
  calc
    _ ≤ 2 * 2 := mul_le_mul (norm_reciprocalShearPhase_sub_one_le _ _)
      (norm_reciprocalShearPhase_sub_one_le _ _) (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num

@[expose] noncomputable def shearSpectrumInverse (spectrum : ℝ × ℝ → ℂ)
    (line : ℝ × ℝ) : ℂ :=
  ∫ point : ℝ × ℝ, inverseShearPhase line (point.2 * point.1, point.2) * spectrum point

@[expose] noncomputable def phasedShearSpectrumIntegral (phase : Fin 3)
    (left right : ℝ × ℝ → ℂ) (line : ℝ × ℝ) : ℂ :=
  ∫ pair : (ℝ × ℝ) × (ℝ × ℝ), ((pair.2.1 - pair.1.1 : ℝ) : ℂ) *
    reciprocalShearPhase (![pair.1.2 + pair.2.2, pair.1.2, pair.2.2] phase)
      (pair.2.1 - pair.1.1) *
    inverseShearPhase line
      ((pair.1.2 * pair.1.1, pair.1.2) + (pair.2.2 * pair.2.1, pair.2.2)) *
    (left pair.1 * right pair.2)

theorem integral_shearDifferenceWeight_eq {left right : ℝ × ℝ → ℂ}
    {leftWindow rightWindow : Set ℝ} {upper : ℝ}
    (hleft : Integrable left) (hright : Integrable right)
    (hleftWeighted : Integrable (fun point : ℝ × ℝ ↦ (point.1 : ℂ) * left point))
    (hrightWeighted : Integrable (fun point : ℝ × ℝ ↦ (point.1 : ℂ) * right point))
    (hleftSupport : support left ⊆ Prod.fst ⁻¹' leftWindow)
    (hrightSupport : support right ⊆ Prod.fst ⁻¹' rightWindow)
    (hsep : IsSeparated leftWindow rightWindow 1 upper) (line : ℝ × ℝ) :
    (∫ pair : (ℝ × ℝ) × (ℝ × ℝ), ((pair.2.1 - pair.1.1 : ℝ) : ℂ) *
      shearDifferenceWeight line pair * (left pair.1 * right pair.2)) =
    phasedShearSpectrumIntegral 0 left right line - phasedShearSpectrumIntegral 1 left right line -
      phasedShearSpectrumIntegral 2 left right line +
      (shearSpectrumInverse left line *
        shearSpectrumInverse (fun point ↦ (point.1 : ℂ) * right point) line -
      shearSpectrumInverse (fun point ↦ (point.1 : ℂ) * left point) line *
        shearSpectrumInverse right line) := by
  let freqSum (pair : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
    (pair.1.2 * pair.1.1, pair.1.2) + (pair.2.2 * pair.2.1, pair.2.2)
  let numerator (phase : Fin 3) (pair : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
    ![pair.1.2 + pair.2.2, pair.1.2, pair.2.2] phase
  let gap (pair : (ℝ × ℝ) × (ℝ × ℝ)) := pair.2.1 - pair.1.1
  let phased (phase : Fin 3) (pair : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
    (gap pair : ℂ) * reciprocalShearPhase (numerator phase pair) (gap pair) *
      inverseShearPhase line (freqSum pair) * (left pair.1 * right pair.2)
  let wave (input : ℝ × ℝ → ℂ) (point : ℝ × ℝ) :=
    inverseShearPhase line (point.2 * point.1, point.2) * input point
  let weighted (input : ℝ × ℝ → ℂ) (point : ℝ × ℝ) := (point.1 : ℂ) * input point
  let rightTerm (pair : (ℝ × ℝ) × (ℝ × ℝ)) := wave left pair.1 * wave (weighted right) pair.2
  let leftTerm (pair : (ℝ × ℝ) × (ℝ × ℝ)) := wave (weighted left) pair.1 * wave right pair.2
  have hint (phase : Fin 3) : Integrable (phased phase) := by
    have hm : Measurable (fun pair ↦ reciprocalShearPhase (numerator phase pair) (gap pair) *
        inverseShearPhase line (freqSum pair)) := by
      have hphase :
          Measurable (fun pair ↦ reciprocalShearPhase (numerator phase pair) (gap pair)) := by
        have hnum : Measurable (numerator phase) := by
          fin_cases phase
          · exact measurable_fst.snd.add measurable_snd.snd
          · exact measurable_fst.snd
          · exact measurable_snd.snd
        unfold reciprocalShearPhase gap
        fun_prop
      refine hphase.mul ?_
      unfold inverseShearPhase freqSum
      fun_prop
    have h := integrable_shearProduct hleft hright hleftSupport hrightSupport hsep hm
      (fun _ ↦ by rw [norm_mul, norm_reciprocalShearPhase, norm_inverseShearPhase, one_mul])
    simpa only [phased, mul_assoc] using h
  have hwave {input : ℝ × ℝ → ℂ} (hinput : Integrable input) : Integrable (wave input) :=
    integrable_mul_of_norm_le (by unfold inverseShearPhase; fun_prop) hinput
      (ae_of_all _ fun point ↦ (norm_inverseShearPhase line (point.2 * point.1, point.2)).le)
  have hrightTerm : Integrable rightTerm := (hwave hleft).mul_prod (hwave hrightWeighted)
  have hleftTerm : Integrable leftTerm := (hwave hleftWeighted).mul_prod (hwave hright)
  change _ = (∫ pair, phased 0 pair) - (∫ pair, phased 1 pair) - (∫ pair, phased 2 pair) + _
  have hdecomp : (fun pair ↦ ((pair.2.1 - pair.1.1 : ℝ) : ℂ) * shearDifferenceWeight line pair *
      (left pair.1 * right pair.2)) = fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦
      phased 0 pair - phased 1 pair - phased 2 pair + (rightTerm pair - leftTerm pair) := by
    funext pair
    simp only [shearDifferenceWeight_eq, phased, freqSum, gap, numerator, rightTerm, leftTerm,
      wave, weighted, Complex.ofReal_sub, inverseShearPhase_add]
    have hzero : ![pair.1.2 + pair.2.2, pair.1.2, pair.2.2] (0 : Fin 3) = _ := rfl
    have hone : ![pair.1.2 + pair.2.2, pair.1.2, pair.2.2] (1 : Fin 3) = _ := rfl
    have htwo : ![pair.1.2 + pair.2.2, pair.1.2, pair.2.2] (2 : Fin 3) = _ := rfl
    change _ = pair.1.2 + pair.2.2 at hzero
    change _ = pair.1.2 at hone
    change _ = pair.2.2 at htwo
    rw [hzero, hone, htwo]
    ring
  rw [hdecomp]
  change (∫ pair, ((phased 0 - phased 1 - phased 2) + (rightTerm - leftTerm)) pair) = _
  rw [integral_add' (((hint 0).sub (hint 1)).sub (hint 2)) (hrightTerm.sub hleftTerm),
    integral_sub' ((hint 0).sub (hint 1)) (hint 2), integral_sub' (hint 0) (hint 1),
    integral_sub' hrightTerm hleftTerm]
  congr 1
  change (∫ pair : (ℝ × ℝ) × (ℝ × ℝ), wave left pair.1 * wave (weighted right) pair.2) -
    (∫ pair : (ℝ × ℝ) × (ℝ × ℝ), wave (weighted left) pair.1 * wave right pair.2) = _
  rw [volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), integral_prod_mul, integral_prod_mul]
  rfl

theorem shearProjectionDoubleDifference_verticalFourierInv {left right : ℝ × ℝ → ℂ}
    (hleft : Integrable left) (hright : Integrable right)
    {leftWindow rightWindow : Set ℝ} {upper : ℝ}
    (hleftSupport : support left ⊆ Prod.fst ⁻¹' leftWindow)
    (hrightSupport : support right ⊆ Prod.fst ⁻¹' rightWindow)
    (hsep : IsSeparated leftWindow rightWindow 1 upper) (line : ℝ × ℝ) :
    shearProjectionDoubleDifference 1 (verticalFourierInv left) (verticalFourierInv right) line =
      ∫ pair : (ℝ × ℝ) × (ℝ × ℝ), ((pair.2.1 - pair.1.1 : ℝ) : ℂ) *
        shearDifferenceWeight line pair * (left pair.1 * right pair.2) := by
  let integrand (pair : (ℝ × ℝ) × (ℝ × ℝ)) :=
    ((pair.2.1 - pair.1.1 : ℝ) : ℂ) * shearDifferenceWeight line pair *
      (left pair.1 * right pair.2)
  have hint : Integrable integrand := integrable_shearProduct hleft hright hleftSupport
    hrightSupport hsep (measurable_shearDifferenceWeight line) (norm_shearDifferenceWeight_le line)
  have hregroup := spectralRegroup_preserving.integrable_comp_of_integrable hint
  change _ = ∫ pair, integrand pair
  rw [← spectralRegroup_preserving.integral_comp spectralRegroup.measurableEmbedding]
  change _ = ∫ pair, (integrand ∘ spectralRegroup) pair ∂(volume : Measure (ℝ × ℝ)).prod volume
  rw [integral_prod _ hregroup, shearProjectionDoubleDifference]
  have hl := (quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).ae
    hleft.prod_right_ae
  have hr := (quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).ae
    hright.prod_right_ae
  apply integral_congr_ae
  filter_upwards [hl, hr] with coords hx hz
  dsimp only
  rw [verticalFourierInv_sub_eq_integral hx, verticalFourierInv_sub_eq_integral hz,
    mul_assoc, ← integral_prod_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with freqs
  change _ = integrand ((coords.1, freqs.1), (coords.2, freqs.2))
  simp only [integrand, shearDifferenceWeight, inverseShearPhase_add, inverseShearPhase_mul_fst]
  ring

private theorem exists_shearProjectionSpectrum_of_band {input : ℝ × ℝ → ℂ}
    {radius : ℝ} (hradius : 0 < radius) {window : Set ℝ}
    (hbound : Bornology.IsBounded window) (hsupport : HorizontallySupported input window)
    (hinput : MemLp input 2 volume) (hband : VerticallyBandLimited input radius) :
    ∃ spectrum : ℝ × ℝ → ℂ, Measurable spectrum ∧ Integrable spectrum ∧
      support spectrum ⊆ {point | point.1 ∈ closure window ∧
        |point.2| ∈ Icc (radius / 2) (2 * radius)} ∧
      HasPlanarSpectrum (shearProjection input) (shearProjectionSpectrum spectrum) ∧
      input =ᵐ[volume] verticalFourierInv spectrum := by
  have hsupport' : HorizontallySupported input (closure window) := by
    filter_upwards [hsupport] with point hpoint hout
    exact hpoint fun hmem ↦ hout (subset_closure hmem)
  have hbounded := hbound.closure
  obtain ⟨spectrum, hmeas, hint, hLp, hvertical, hsupportSpectrum, heq⟩ :=
    hband.exists_measurable_spectrum hinput.aestronglyMeasurable isClosed_closure.measurableSet
      hbounded hsupport'
  have hzero : ∀ᵐ point : ℝ × ℝ ∂volume,
      |point.2| ∉ Icc (radius / 2) (2 * radius) → spectrum point = 0 :=
    ae_of_all _ fun _ hout ↦ not_not.mp fun hne ↦ hout (hsupportSpectrum hne).2
  have hplanar := (hasPlanarSpectrum_shearProjection hinput hLp hvertical radius hradius
    hzero (closure window) hbounded hsupport').1
  exact ⟨spectrum, hmeas, hint, hsupportSpectrum, hplanar, heq⟩

theorem ae_shearProjectionDoubleDifference_eq_spectralIntegral
    {left right : ℝ × ℝ → ℂ} {leftWindow rightWindow : Set ℝ} {upper : ℝ}
    (hleftWindow : Bornology.IsBounded leftWindow) (hrightWindow : Bornology.IsBounded rightWindow)
    (hsep : IsSeparated leftWindow rightWindow 1 upper)
    (hleftSupport : HorizontallySupported left leftWindow)
    (hrightSupport : HorizontallySupported right rightWindow)
    (hleftLp : MemLp left 2 volume) (hrightLp : MemLp right 2 volume)
    {leftRadius rightRadius : ℝ} (hleftRadius : 0 < leftRadius) (hrightRadius : 0 < rightRadius)
    (hleftBand : VerticallyBandLimited left leftRadius)
    (hrightBand : VerticallyBandLimited right rightRadius) :
    ∃ leftSpectrum rightSpectrum : ℝ × ℝ → ℂ,
      Measurable leftSpectrum ∧ Measurable rightSpectrum ∧
      Integrable leftSpectrum ∧ Integrable rightSpectrum ∧
      support leftSpectrum ⊆ {point | point.1 ∈ closure leftWindow ∧
        |point.2| ∈ Icc (leftRadius / 2) (2 * leftRadius)} ∧
      support rightSpectrum ⊆ {point | point.1 ∈ closure rightWindow ∧
        |point.2| ∈ Icc (rightRadius / 2) (2 * rightRadius)} ∧
      HasPlanarSpectrum (shearProjection left) (shearProjectionSpectrum leftSpectrum) ∧
      HasPlanarSpectrum (shearProjection right) (shearProjectionSpectrum rightSpectrum) ∧
      ∀ᵐ line : ℝ × ℝ ∂volume, shearProjectionDoubleDifference 1 left right line =
        ∫ pair : (ℝ × ℝ) × (ℝ × ℝ), ((pair.2.1 - pair.1.1 : ℝ) : ℂ) *
          shearDifferenceWeight line pair * (leftSpectrum pair.1 * rightSpectrum pair.2) := by
  obtain ⟨leftSpectrum, hleftMeas, hleftInt, hleftSpectralSupport, hleftPlanar, hleftEq⟩ :=
    exists_shearProjectionSpectrum_of_band hleftRadius hleftWindow hleftSupport hleftLp hleftBand
  obtain ⟨rightSpectrum, hrightMeas, hrightInt, hrightSpectralSupport, hrightPlanar, hrightEq⟩ :=
    exists_shearProjectionSpectrum_of_band hrightRadius hrightWindow hrightSupport hrightLp
      hrightBand
  refine ⟨leftSpectrum, rightSpectrum, hleftMeas, hrightMeas, hleftInt, hrightInt,
    hleftSpectralSupport, hrightSpectralSupport, hleftPlanar, hrightPlanar, ?_⟩
  filter_upwards [shearProjectionDoubleDifference_congr_ae 1 hleftEq hrightEq] with line hline
  rw [hline]
  exact shearProjectionDoubleDifference_verticalFourierInv (leftWindow := closure leftWindow)
    (rightWindow := closure rightWindow) hleftInt hrightInt
    (fun _ hpoint ↦ (hleftSpectralSupport hpoint).1)
    (fun _ hpoint ↦ (hrightSpectralSupport hpoint).1) hsep.closure line

end Erdos352
