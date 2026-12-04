module

public import Erdos352.Analysis.Fourier.ShearProjection.Plancherel
public import Erdos352.Analysis.Fourier.VerticalBand
public import Erdos352.Analysis.Integration.DyadicIntervals

import Erdos352.Analysis.Fourier.ShearProjection.Congruence
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Group.Measure

public section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace Erdos352

@[expose] noncomputable def modulatedShearProjection (coord carrier : ℝ)
    (input : ℝ × ℝ → ℂ) (line : ℝ × ℝ) : ℂ :=
  ∫ abscissa : ℝ,
    let lift := 1 / (coord - abscissa)
    let ordinate := line.2 + line.1 * abscissa
    Complex.exp (-2 * Real.pi * Complex.I * carrier * lift) *
      (input (abscissa, ordinate - lift) - input (abscissa, ordinate))

@[expose] def unitSquare (index : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Ico (index.1 : ℝ) ((index.1 : ℝ) + 1) ×ˢ Ico (index.2 : ℝ) ((index.2 : ℝ) + 1)

@[expose] noncomputable def modulatedShearProjectionMultiplier (coord carrier : ℝ)
    (point : ℝ × ℝ) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * (point.2 + carrier) / (coord - point.1 / point.2)) : ℂ) *
    Complex.I) -
  Complex.exp ((↑(-2 * Real.pi * carrier / (coord - point.1 / point.2)) : ℂ) * Complex.I)

private noncomputable def verticalModulatedDifference (coord carrier : ℝ)
    (input : ℝ × ℝ → ℂ) (point : ℝ × ℝ) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * carrier / (coord - point.1)) : ℂ) * Complex.I) *
    (input (point.1, point.2 - 1 / (coord - point.1)) - input point)

private noncomputable def verticalModulationMultiplier (coord carrier : ℝ)
    (point : ℝ × ℝ) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * (point.2 + carrier) / (coord - point.1)) : ℂ) * Complex.I) -
  Complex.exp ((↑(-2 * Real.pi * carrier / (coord - point.1)) : ℂ) * Complex.I)

private lemma norm_verticalModulationMultiplier_le (coord carrier : ℝ) (point : ℝ × ℝ) :
    ‖verticalModulationMultiplier coord carrier point‖ ≤ 2 := by
  unfold verticalModulationMultiplier
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
  norm_num

private lemma measurable_verticalModulationMultiplier (coord carrier : ℝ) :
    Measurable (verticalModulationMultiplier coord carrier) := by
  unfold verticalModulationMultiplier
  fun_prop

private lemma modulatedShearProjection_eq_shearProjection (coord carrier : ℝ)
    (input : ℝ × ℝ → ℂ) :
    modulatedShearProjection coord carrier input =
      shearProjection (verticalModulatedDifference coord carrier input) := by
  funext line
  unfold modulatedShearProjection shearProjection
  congr 1
  funext abscissa
  unfold verticalModulatedDifference
  dsimp only
  congr 2
  push_cast
  simp only [div_eq_mul_inv, one_mul]
  ring

private lemma measurePreserving_verticalTranslation {offset : ℝ → ℝ}
    (hoffset : Measurable offset) :
    MeasurePreserving (fun point : ℝ × ℝ ↦ (point.1, point.2 + offset point.1)) volume volume := by
  exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun coord ordinate ↦ ordinate + offset coord)
    (measurable_snd.add (hoffset.comp measurable_fst))
    (Eventually.of_forall fun coord ↦ (measurePreserving_add_right volume (offset coord)).map_eq)

private lemma verticalModulatedDifference_congr_ae (coord carrier : ℝ)
    {input other : ℝ × ℝ → ℂ} (h : input =ᵐ[volume] other) :
    verticalModulatedDifference coord carrier input =ᵐ[volume]
      verticalModulatedDifference coord carrier other := by
  have hmeas : Measurable (fun abscissa : ℝ ↦ -(1 / (coord - abscissa))) :=
    (measurable_const.div (measurable_const.sub measurable_id)).neg
  have hshift := (measurePreserving_verticalTranslation hmeas).quasiMeasurePreserving.ae h
  filter_upwards [h, hshift] with point horig htrans
  simpa only [verticalModulatedDifference, sub_eq_add_neg point.2] using
    congrArg₂ (fun shifted orig ↦
      Complex.exp ((↑(-2 * Real.pi * carrier / (coord - point.1)) : ℂ) * Complex.I) *
        (shifted - orig)) htrans horig

private lemma phase_mul_shift_sub (coord carrier abscissa ordinate freq : ℝ) :
    Complex.exp ((↑(-2 * Real.pi * carrier / (coord - abscissa)) : ℂ) * Complex.I) *
      (Complex.exp ((↑(2 * Real.pi * freq * (ordinate - 1 / (coord - abscissa))) : ℂ) *
        Complex.I) - Complex.exp ((↑(2 * Real.pi * freq * ordinate) : ℂ) * Complex.I)) =
    Complex.exp ((↑(2 * Real.pi * freq * ordinate) : ℂ) * Complex.I) *
      verticalModulationMultiplier coord carrier (abscissa, freq) := by
  simp only [verticalModulationMultiplier, mul_sub, ← Complex.exp_add]
  congr 2 <;> push_cast <;> simp only [div_eq_mul_inv, one_mul] <;> ring

private lemma verticalModulatedDifference_verticalFourierInv (coord carrier : ℝ)
    {spectrum : ℝ × ℝ → ℂ} (hint : Integrable spectrum) :
    verticalModulatedDifference coord carrier (verticalFourierInv spectrum) =ᵐ[volume]
      verticalFourierInv (verticalModulationMultiplier coord carrier * spectrum) := by
  filter_upwards [quasiMeasurePreserving_fst.ae hint.prod_right_ae] with point hsection
  unfold verticalModulatedDifference
  simp only [verticalFourierInv_eq_integral, Pi.mul_apply]
  have hphase (ordinate : ℝ) : Integrable (fun freq : ℝ ↦
      Complex.exp ((↑(2 * Real.pi * freq * ordinate) : ℂ) * Complex.I) *
        spectrum (point.1, freq)) := by
    refine hsection.mono ?_ (Eventually.of_forall fun freq ↦ ?_)
    · exact (by fun_prop : Measurable (fun freq : ℝ ↦
        Complex.exp ((↑(2 * Real.pi * freq * ordinate) : ℂ) * Complex.I))).aestronglyMeasurable.mul
        hsection.aestronglyMeasurable
    · simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  rw [← integral_sub (hphase _) (hphase _), ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun freq ↦ ?_
  dsimp only
  rw [← sub_mul, ← mul_assoc, phase_mul_shift_sub, mul_assoc]

theorem hasPlanarSpectrum_modulatedShearProjection {input spectrum : ℝ × ℝ → ℂ}
    (hinput : MemLp input 2 volume) (hspectrum : MemLp spectrum 2 volume)
    (hspecInt : Integrable spectrum) (hvertical : HasVerticalSpectrum input spectrum)
    {radius : ℝ} (hradius : 0 < radius)
    (hband : ∀ᵐ point : ℝ × ℝ ∂volume,
      |point.2| ∉ Icc (radius / 2) (2 * radius) → spectrum point = 0)
    {window : Set ℝ} (hbounded : Bornology.IsBounded window)
    (hsupport : HorizontallySupported input window) (coord carrier : ℝ) :
    HasPlanarSpectrum (modulatedShearProjection coord carrier input)
      (modulatedShearProjectionMultiplier coord carrier * shearProjectionSpectrum spectrum) := by
  let multiplier := verticalModulationMultiplier coord carrier
  let difference := verticalModulatedDifference coord carrier input
  have hmeas : AEStronglyMeasurable (multiplier * spectrum) volume :=
    (measurable_verticalModulationMultiplier coord carrier).aestronglyMeasurable.mul
      hspectrum.aestronglyMeasurable
  have hbound : ∀ᵐ point : ℝ × ℝ ∂volume,
      ‖(multiplier * spectrum) point‖ ≤ (2 : ℝ) • ‖spectrum point‖ := by
    refine Eventually.of_forall fun point ↦ ?_
    simp only [Pi.mul_apply, norm_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (norm_verticalModulationMultiplier_le coord carrier point)
      (norm_nonneg _)
  have hweighted : MemLp (multiplier * spectrum) 2 volume :=
    (hspectrum.norm.const_smul (2 : ℝ)).mono' hmeas hbound
  have hweightedInt : Integrable (multiplier * spectrum) :=
    (hspecInt.norm.smul (2 : ℝ)).mono' hmeas hbound
  have heq : difference =ᵐ[volume] verticalFourierInv (multiplier * spectrum) :=
    (verticalModulatedDifference_congr_ae coord carrier
      (hvertical.ae_eq_fourierInv hspecInt hinput.aemeasurable)).trans
      (verticalModulatedDifference_verticalFourierInv coord carrier hspecInt)
  have hdifference : MemLp difference 2 volume :=
    (memLp_verticalFourierInv hweighted hweightedInt).ae_eq heq.symm
  have hdiffVertical : HasVerticalSpectrum difference (multiplier * spectrum) :=
    (hasVerticalSpectrum_verticalFourierInv hweighted hweightedInt).congr_ae
      heq.symm EventuallyEq.rfl
  have hdiffSupport : HorizontallySupported difference window := by
    have hmeasShift : Measurable (fun abscissa : ℝ ↦ -(1 / (coord - abscissa))) :=
      (measurable_const.div (measurable_const.sub measurable_id)).neg
    have hshift := (measurePreserving_verticalTranslation hmeasShift).quasiMeasurePreserving.ae
      hsupport
    filter_upwards [hsupport, hshift] with point horig htrans hout
    simp only [difference, verticalModulatedDifference, sub_eq_add_neg point.2, horig hout,
      htrans hout, sub_zero, mul_zero]
  have hdiffBand : ∀ᵐ point : ℝ × ℝ ∂volume,
      |point.2| ∉ Icc (radius / 2) (2 * radius) → (multiplier * spectrum) point = 0 := by
    filter_upwards [hband] with point hp hout
    simp only [Pi.mul_apply, hp hout, mul_zero]
  rw [modulatedShearProjection_eq_shearProjection]
  have hm := (hasPlanarSpectrum_shearProjection hdifference hweighted hdiffVertical radius
    hradius hdiffBand window hbounded hdiffSupport).1
  convert hm using 2
  funext point
  simp only [Pi.mul_apply, shearProjectionSpectrum, modulatedShearProjectionMultiplier,
    multiplier, verticalModulationMultiplier, mul_div_assoc]

theorem exists_hasPlanarSpectrum_modulatedShearProjection_of_isSeparated
    {input : ℝ × ℝ → ℂ} (hinput : MemLp input 2 volume) {radius : ℝ} (hradius : 0 < radius)
    (hband : VerticallyBandLimited input radius) {upper : ℝ} {left right : Set ℝ}
    (hleft : left ⊆ Icc (-upper) upper) (hsep : IsSeparated left right 1 upper)
    (hsupport : HorizontallySupported input left) {coord : ℝ} (hcoord : coord ∈ right)
    (carrier : ℝ) :
    ∃ spectrum : ℝ × ℝ → ℂ,
      HasPlanarSpectrum (shearProjection input) spectrum ∧
      HasPlanarSpectrum (modulatedShearProjection coord carrier input)
        (modulatedShearProjectionMultiplier coord carrier * spectrum) ∧
      Function.support spectrum ⊆ {point | point.1 / point.2 ∈ Icc (-upper) upper ∧
        |point.2| ∈ Icc (radius / 2) (2 * radius) ∧
        coord - point.1 / point.2 ∈ Icc 1 upper} := by
  let window := Icc (-upper) upper ∩ (fun abscissa : ℝ ↦ coord - abscissa) ⁻¹' Icc 1 upper
  have hwmeas : MeasurableSet window := measurableSet_Icc.inter
    ((measurable_const.sub measurable_id) measurableSet_Icc)
  have hwbound : Bornology.IsBounded window := (Metric.isBounded_Icc _ _).subset inter_subset_left
  have hsubset : left ⊆ window := fun abscissa ha ↦ ⟨hleft ha, hsep ha hcoord⟩
  have hwindow : HorizontallySupported input window := by
    filter_upwards [hsupport] with point hp hout
    exact hp (fun ha ↦ hout (hsubset ha))
  obtain ⟨vertical, -, hvint, hvlp, hv, hvsupp, -⟩ :=
    hband.exists_measurable_spectrum hinput.aestronglyMeasurable hwmeas hwbound hwindow
  have hvband : ∀ᵐ point : ℝ × ℝ ∂volume,
      |point.2| ∉ Icc (radius / 2) (2 * radius) → vertical point = 0 := by
    refine Eventually.of_forall fun point hpoint ↦ ?_
    by_contra hne
    exact hpoint (hvsupp hne).2
  refine ⟨shearProjectionSpectrum vertical,
    (hasPlanarSpectrum_shearProjection hinput hvlp hv radius hradius hvband window
      hwbound hwindow).1,
    hasPlanarSpectrum_modulatedShearProjection hinput hvlp hvint hv hradius hvband
      hwbound hwindow coord carrier, ?_⟩
  intro point hpoint
  have hnonzero : vertical (point.1 / point.2, point.2) ≠ 0 := by
    intro hz
    exact hpoint (by simp only [shearProjectionSpectrum, hz, zero_div])
  have hmem := hvsupp hnonzero
  exact ⟨hmem.1.1, hmem.2, hmem.1.2⟩

end Erdos352
