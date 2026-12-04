/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.ShearProjection.CoarseCarrier
public import Erdos352.Analysis.Fourier.ShearProjection.CellGeometry
public import Erdos352.Analysis.Fourier.ShearProjection.Modulation

import Erdos352.Analysis.Fourier.IntervalCoefficients
import Erdos352.Analysis.Fourier.ShearProjection.Congruence
import Erdos352.Analysis.Fourier.ShearProjection.ModulationEstimate
import Erdos352.Analysis.Fourier.ShearProjection.ModulationWeight
import Erdos352.Analysis.Fourier.ShearProjection.SquarePartition
import Erdos352.Analysis.Fourier.ShearProjection.ZeroSetScaling
import Erdos352.Analysis.Fourier.VerticalInversion
import Erdos352.Analysis.Fourier.VerticalScaling
import Erdos352.Analysis.Integration.LpNorm
import Erdos352.Analysis.Integration.AffineMaps
import Erdos352.Analysis.Integration.PartitionCauchySchwarz
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

public section

open Filter MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal FourierTransform NNReal

namespace Erdos352

private theorem ae_integrable_shearProjection_integrand {input : ℝ × ℝ → ℂ}
    (hinput : Measurable input) (hinputInt : Integrable input) :
    ∀ᵐ line : ℝ × ℝ ∂volume,
      Integrable (fun coord : ℝ ↦ input (coord, line.2 + line.1 * coord)) := by
  have hmeas : Measurable (fun pair : (ℝ × ℝ) × ℝ ↦
      input (pair.2, pair.1.2 + pair.1.1 * pair.2)) :=
    hinput.comp (measurable_snd.prodMk
      (measurable_fst.snd.add (measurable_fst.fst.mul measurable_snd)))
  have hsection (line : ℝ × ℝ) :
      Integrable (fun coord : ℝ ↦ input (coord, line.2 + line.1 * coord)) ↔
        (∫⁻ coord : ℝ, ‖input (coord, line.2 + line.1 * coord)‖ₑ) < ∞ :=
    and_iff_right ((hmeas.comp measurable_prodMk_left).aestronglyMeasurable :
      AEStronglyMeasurable (fun coord : ℝ ↦ input (coord, line.2 + line.1 * coord)) volume) |>.trans
      hasFiniteIntegral_iff_enorm
  simp_rw [hsection]
  refine (ae_prod_iff_ae_ae (measurableSet_lt hmeas.enorm.lintegral_prod_right'
    measurable_const)).2 (ae_of_all _ fun slope ↦ ?_)
  have hshear : MeasurePreserving (fun point : ℝ × ℝ ↦ (point.1, point.2 + slope * point.1)) :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun coord ordinate ↦ ordinate + slope * coord)
      (measurable_snd.add (measurable_const.mul measurable_fst))
      (ae_of_all _ fun coord ↦ map_add_right_eq_self (volume : Measure ℝ) (slope * coord))
  filter_upwards [(hshear.integrable_comp_of_integrable hinputInt).prod_left_ae] with intercept hi
  exact (hsection (slope, intercept)).mp hi

theorem shearProjection_verticalSmoothing_ae_eq_sub_of_shearProjection_eq_zero
    {kernel : ℝ → ℝ} (hkernel : Measurable kernel) (hkernelInt : Integrable kernel)
    {input : ℝ × ℝ → ℂ} (hinput : Measurable input) (hinputInt : Integrable input) :
    shearProjection (verticalSmoothing kernel input) =ᵐ[
      volume.restrict {line | shearProjection input line = 0}]
      shearProjection (verticalSmoothing kernel input - input) := by
  have hsmooth := integrable_verticalSmoothing hkernel hkernelInt hinput hinputInt
  have hzero : MeasurableSet {line | shearProjection input line = 0} :=
    (measurable_shearProjection hinput) (measurableSet_singleton 0)
  filter_upwards [(ae_integrable_shearProjection_integrand
    (measurable_verticalSmoothing hkernel hinput) hsmooth).filter_mono ae_restrict_le,
    (ae_integrable_shearProjection_integrand hinput hinputInt).filter_mono ae_restrict_le,
    ae_restrict_mem hzero] with line hsmoothLine hinputLine hline
  have hsub : shearProjection (verticalSmoothing kernel input - input) line =
      shearProjection (verticalSmoothing kernel input) line - shearProjection input line :=
    integral_sub hsmoothLine hinputLine
  exact (hsub.trans (sub_eq_self.mpr hline)).symm

theorem lintegral_norm_shearProjection_verticalSmoothing_sq_le_of_shearProjection_eq_zero :
    ∃ constant : ℝ≥0∞, constant < ∞ ∧ ∀ input : ℝ × ℝ → ℂ,
      Measurable input → MemLp input 1 volume → MemLp input 2 volume →
      (∫⁻ line in {line | shearProjection input line = 0},
        ‖shearProjection (verticalSmoothing coarseProjectionKernel input) line‖ₑ ^ 2) ≤
        constant * verticalEnergy 1 1 input := by
  obtain ⟨constant, hconstant, hbound⟩ := lintegral_norm_shearProjection_verticalSmoothing_sub_sq_le
  refine ⟨constant, hconstant, fun input hinput hinputOne hinputTwo ↦ ?_⟩
  have heq := shearProjection_verticalSmoothing_ae_eq_sub_of_shearProjection_eq_zero
    continuous_coarseProjectionKernel.measurable integrable_coarseProjectionKernel hinput
    (memLp_one_iff_integrable.mp hinputOne)
  have hnorm : (fun line ↦
      ‖shearProjection (verticalSmoothing coarseProjectionKernel input) line‖ₑ ^ 2) =ᵐ[
        volume.restrict {line | shearProjection input line = 0}]
      fun line ↦ ‖shearProjection (verticalSmoothing coarseProjectionKernel input - input) line‖ₑ ^
        2 := heq.fun_comp fun value ↦ ‖value‖ₑ ^ 2
  rw [lintegral_congr_ae hnorm]
  exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hbound input hinputOne hinputTwo)

private theorem norm_verticalFourierInv_le_integral_norm (spectrum : ℝ × ℝ → ℂ)
    (coord ordinate : ℝ) :
    ‖verticalFourierInv spectrum (coord, ordinate)‖ ≤ ∫ freq, ‖spectrum (coord, freq)‖ := by
  rw [verticalFourierInv_eq_integral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem norm_verticalSmoothing_coarseProjectionKernel_ofReal
    {input : ℝ × ℝ → ℝ} {coord ordinate : ℝ}
    (hnonneg : ∀ᵐ ord : ℝ ∂volume, 0 ≤ input (coord, ord)) :
    ‖verticalSmoothing coarseProjectionKernel (fun point ↦ (input point : ℂ))
      (coord, ordinate)‖ =
        ∫ ord : ℝ, coarseProjectionKernel (ordinate - ord) * input (coord, ord) := by
  simp only [verticalSmoothing, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.norm_real,
    Real.norm_eq_abs]
  exact abs_of_nonneg (integral_nonneg_of_ae (hnonneg.mono fun ord hord ↦
    mul_nonneg (coarseProjectionKernel_nonneg _) hord))

@[expose] noncomputable def shearCarrierSeriesInput (center : ℝ) (index : ℤ)
    (input : ℝ × ℝ → ℂ) (point : ℝ × ℝ) : ℂ :=
  fourier index (shearCellRescale center point.1 : AddCircle ((2 : ℝ) - (-2))) * input point

private theorem measurable_shearCarrierSeriesInput (center : ℝ) (index : ℤ)
    {input : ℝ × ℝ → ℂ} (hinput : Measurable input) :
    Measurable (shearCarrierSeriesInput center index input) :=
  (((fourier index).continuous.comp (AddCircle.continuous_mk' _)).measurable.comp
    (show Measurable (fun point : ℝ × ℝ ↦ (point.1 - center) / (1 / 16)) by fun_prop)).mul hinput

private theorem norm_shearCarrierSeriesInput (center : ℝ) (index : ℤ)
    (input : ℝ × ℝ → ℂ) (point : ℝ × ℝ) :
    ‖shearCarrierSeriesInput center index input point‖ = ‖input point‖ := by
  rw [shearCarrierSeriesInput, norm_mul, fourier_apply, Circle.norm_coe, one_mul]

@[expose] noncomputable def shearCarrierCoefficientTerm (window cutoff : ℝ → ℝ)
    (coarse carrier center : ℝ) (left : ℝ × ℝ → ℂ) (right : ℝ × ℝ → ℝ)
    (index : ℤ) (line coords : ℝ × ℝ) : ℂ :=
  let gap := coords.2 - coords.1
  let lift := 1 / gap
  let leftOrd := line.2 + line.1 * coords.1
  let rightOrd := line.2 + line.1 * coords.2
  let coeff (shift : ℝ) := verticalFrequencyEnvelopeCoefficient window cutoff coarse carrier
    coords.2 center (1 / 16) shift rightOrd right index
  let input := shearCarrierSeriesInput center index left
  (𝐞 (carrier * rightOrd) : ℂ) *
    (coeff 1 * Complex.exp (-2 * Real.pi * Complex.I * carrier * lift) - coeff 0) *
    ((gap : ℂ) * (input (coords.1, leftOrd - lift) - input (coords.1, leftOrd)))

private theorem measurable_shearCarrierCoefficientTerm {window cutoff : ℝ → ℝ}
    (hwindow : Measurable window) (hcutoff : Continuous cutoff) (coarse carrier center : ℝ)
    {left : ℝ × ℝ → ℂ} {right : ℝ × ℝ → ℝ} (hleft : Measurable left)
    (hright : Measurable right) (index : ℤ) (line : ℝ × ℝ) :
    Measurable
      (shearCarrierCoefficientTerm window cutoff coarse carrier center left right index line) := by
  have hinput := measurable_shearCarrierSeriesInput center index hleft
  have hcoeff (shift : ℝ) :=
    (measurable_verticalFrequencyEnvelopeCoefficient hwindow hcutoff hright
      coarse carrier center (1 / 16) shift index).comp
      (show Measurable (fun coords : ℝ × ℝ ↦ (coords.2, line.2 + line.1 * coords.2)) by fun_prop)
  have hchar : Measurable (fun coords : ℝ × ℝ ↦
      (𝐞 (carrier * (line.2 + line.1 * coords.2)) : ℂ)) :=
    (continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp (by fun_prop)
  unfold shearCarrierCoefficientTerm
  dsimp only
  exact (hchar.mul (((hcoeff 1).mul (by fun_prop)).sub (hcoeff 0))).mul
    ((by fun_prop : Measurable (fun coords : ℝ × ℝ ↦ ((coords.2 - coords.1 : ℝ) : ℂ))).mul
      ((hinput.comp (by fun_prop)).sub (hinput.comp (by fun_prop))))

private theorem norm_exp_shearCarrier (carrier lift : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * carrier * lift)‖ = 1 := by
  rw [show (-2 * Real.pi * Complex.I * carrier * lift : ℂ) =
    ((-2 * Real.pi * carrier * lift : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem integral_shearCarrierCoefficientTerm {window cutoff : ℝ → ℝ}
    (coarse carrier center : ℝ) {spectrum : ℝ × ℝ → ℂ}
    (hspec : Measurable spectrum) (hspecInt : Integrable spectrum)
    (hcell : Function.support spectrum ⊆ Prod.fst ⁻¹' Ico (center - 1 / 32) (center + 1 / 32))
    (right : ℝ × ℝ → ℝ) (index : ℤ) (line : ℝ × ℝ)
    (hterm : Integrable (shearCarrierCoefficientTerm window cutoff coarse carrier center
      (verticalFourierInv spectrum) right index line)) :
    let input := shearCarrierSeriesInput center index (verticalFourierInv spectrum)
    let weighted (point : ℝ × ℝ) := (point.1 : ℂ) * input point
    (∫ coords : ℝ × ℝ, shearCarrierCoefficientTerm window cutoff coarse carrier center
      (verticalFourierInv spectrum) right index line coords) =
      ∫ coord : ℝ,
        let ordinate := line.2 + line.1 * coord
        let coeff (shift : ℝ) := verticalFrequencyEnvelopeCoefficient window cutoff coarse carrier
          coord center (1 / 16) shift ordinate right index
        (𝐞 (carrier * ordinate) : ℂ) *
          (coeff 1 * ((coord : ℂ) * modulatedShearProjection coord carrier input line -
            modulatedShearProjection coord carrier weighted line) -
          coeff 0 * ((coord : ℂ) * modulatedShearProjection coord 0 input line -
            modulatedShearProjection coord 0 weighted line)) := by
  dsimp only
  rw [Measure.volume_eq_prod ℝ ℝ, integral_prod_symm _ hterm]
  refine integral_congr_ae (ae_of_all _ fun coord ↦ ?_)
  let input := shearCarrierSeriesInput center index (verticalFourierInv spectrum)
  let mass (abscissa : ℝ) := ∫ freq : ℝ, ‖spectrum (abscissa, freq)‖
  have hmass : Integrable mass := hspecInt.norm.integral_prod_left
  have hm := measurable_shearCarrierSeriesInput center index (measurable_verticalFourierInv hspec)
  let diff (frequency abscissa : ℝ) : ℂ :=
    let lift := 1 / (coord - abscissa)
    let ordinate := line.2 + line.1 * abscissa
    Complex.exp (-2 * Real.pi * Complex.I * frequency * lift) *
      (input (abscissa, ordinate - lift) - input (abscissa, ordinate))
  have hdiffMeas (frequency : ℝ) : Measurable (diff frequency) := by
    unfold diff
    dsimp only
    exact (by fun_prop : Measurable (fun abscissa : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * frequency * (1 / (coord - abscissa) : ℝ)))).mul
      ((hm.comp (by fun_prop)).sub (hm.comp (by fun_prop)))
  have hdiffBound (frequency abscissa : ℝ) : ‖diff frequency abscissa‖ ≤ 2 * mass abscissa := by
    simp only [diff, norm_mul, norm_exp_shearCarrier, one_mul, two_mul]
    exact (norm_sub_le _ _).trans (by
      simp only [input, norm_shearCarrierSeriesInput]
      exact add_le_add (norm_verticalFourierInv_le_integral_norm _ _ _)
        (norm_verticalFourierInv_le_integral_norm _ _ _))
  have hint (frequency : ℝ) : Integrable (diff frequency) :=
    (hmass.const_mul 2).mono' (hdiffMeas frequency).aestronglyMeasurable
      (ae_of_all _ (hdiffBound frequency))
  have hweight (frequency : ℝ) :
      Integrable (fun abscissa : ℝ ↦ (abscissa : ℂ) * diff frequency abscissa) := by
    refine (hmass.const_mul ((|center| + 1) * 2)).mono'
      ((by fun_prop : Measurable (fun abscissa : ℝ ↦ (abscissa : ℂ))).mul
        (hdiffMeas frequency)).aestronglyMeasurable (ae_of_all _ fun abscissa ↦ ?_)
    by_cases habs : abscissa ∈ Ico (center - 1 / 32) (center + 1 / 32)
    · have habound : |abscissa| ≤ |center| + 1 := by
        have hdist : |abscissa - center| ≤ 1 / 32 := abs_le.mpr
          ⟨by linarith [habs.1], by linarith [habs.2]⟩
        calc
          |abscissa| = |abscissa - center + center| := by rw [sub_add_cancel]
          _ ≤ |abscissa - center| + |center| := abs_add_le _ _
          _ ≤ |center| + 1 := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul habound (hdiffBound frequency abscissa) (norm_nonneg _) (by positivity)
    · have hzero (freq : ℝ) : spectrum (abscissa, freq) = 0 := by
        by_contra hnonzero
        exact habs (hcell hnonzero)
      simp [diff, input, shearCarrierSeriesInput, verticalFourierInv_eq_integral, hzero, mass]
  let gapDiff (frequency abscissa : ℝ) := ((coord - abscissa : ℝ) : ℂ) * diff frequency abscissa
  have hgapInt (frequency : ℝ) : Integrable (gapDiff frequency) := by
    apply (((hint frequency).const_mul (coord : ℂ)).sub (hweight frequency)).congr
    exact ae_of_all _ fun abscissa ↦ by
      change (coord : ℂ) * diff frequency abscissa - (abscissa : ℂ) * diff frequency abscissa = _
      dsimp only [gapDiff]
      rw [Complex.ofReal_sub, sub_mul]
  have hfactor (frequency : ℝ) : (∫ abscissa, gapDiff frequency abscissa) =
      (coord : ℂ) * modulatedShearProjection coord frequency input line -
        modulatedShearProjection coord frequency (fun point ↦ (point.1 : ℂ) * input point) line :=
    integral_gap_mul_modulatedDifference coord frequency line input (hint frequency)
      (hweight frequency)
  let ord := line.2 + line.1 * coord
  let coeff (shift : ℝ) := verticalFrequencyEnvelopeCoefficient window cutoff coarse carrier
    coord center (1 / 16) shift ord right index
  have heq (abscissa : ℝ) : shearCarrierCoefficientTerm window cutoff coarse carrier center
      (verticalFourierInv spectrum) right index line (abscissa, coord) =
        (𝐞 (carrier * ord) : ℂ) *
          (coeff 1 * gapDiff carrier abscissa - coeff 0 * gapDiff 0 abscissa) := by
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * (↑(0 : ℝ) : ℂ) *
        (1 / (coord - abscissa) : ℝ)) = 1 := by push_cast; simp
    simp only [shearCarrierCoefficientTerm, ord, coeff, gapDiff, diff, input, hexp, one_mul]
    ring
  simp_rw [heq]
  rw [integral_const_mul, integral_sub ((hgapInt carrier).const_mul _) ((hgapInt 0).const_mul _),
    integral_const_mul, integral_const_mul]
  rw [hfactor carrier, hfactor 0]

private theorem coarseProjectionKernel_le (ordinate : ℝ) :
    coarseProjectionKernel ordinate ≤ 2 / Real.pi := by
  have hbase : (1 : ℝ) ≤ 1 + ordinate ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hinv : (1 + ordinate ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hbase
  unfold coarseProjectionKernel
  refine mul_le_of_le_one_right (by positivity) ?_
  exact (pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans hbase)) hinv 2).trans_eq (one_pow _)

private theorem integral_coarseProjectionKernel_mul_le_integral_norm
    {input : ℝ → ℝ} (hint : Integrable input) (ordinate : ℝ) :
    (∫ ord : ℝ, coarseProjectionKernel (ordinate - ord) * input ord) ≤
      (2 / Real.pi) * ∫ ord, ‖input ord‖ := by
  have hbound (ord : ℝ) : ‖coarseProjectionKernel (ordinate - ord) * input ord‖ ≤
      (2 / Real.pi) * ‖input ord‖ := by
    rw [norm_mul, Real.norm_of_nonneg (coarseProjectionKernel_nonneg _)]
    exact mul_le_mul_of_nonneg_right (coarseProjectionKernel_le _) (norm_nonneg _)
  rw [← integral_const_mul]
  exact (le_abs_self _).trans
    (norm_integral_le_of_norm_le (hint.norm.const_mul _) (ae_of_all _ hbound))

@[expose] noncomputable def shearCarrierDoubleDifferenceIntegrand (cutoff : ℝ → ℝ)
    (coarse carrier : ℝ) (left : ℝ × ℝ → ℂ) (right : ℝ × ℝ → ℝ)
    (line coords : ℝ × ℝ) : ℂ :=
  let gap := coords.2 - coords.1
  let leftOrd := line.2 + line.1 * coords.1
  let rightOrd := line.2 + line.1 * coords.2
  let envelope (ordinate : ℝ) := (𝐞 (carrier * ordinate) : ℂ) *
    verticalFrequencyEnvelope cutoff coarse carrier (fun point ↦ (right point : ℂ))
      (coords.2, ordinate)
  (gap : ℂ) * (left (coords.1, leftOrd - 1 / gap) - left (coords.1, leftOrd)) *
    (envelope (rightOrd - 1 / gap) - envelope rightOrd)

theorem integrable_and_hasSum_shearCarrierDoubleDifference {window cutoff : ℝ → ℝ}
    (hwindow : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) window) (hsupp : tsupport window ⊆ Ioo (-2) 2)
    (hone : EqOn window (fun _ ↦ 1) (Icc (-(1 / 2 : ℝ)) (1 / 2)))
    (hcutoff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cutoff) (hcompact : HasCompactSupport cutoff)
    {coarse : ℝ} (hcoarse : 1 ≤ coarse) (carrier center : ℝ)
    {spectrum : ℝ × ℝ → ℂ} (hspec : Measurable spectrum) (hspecInt : Integrable spectrum)
    (hcell : Function.support spectrum ⊆ Prod.fst ⁻¹' Ico (center - 1 / 32) (center + 1 / 32))
    {right : ℝ × ℝ → ℝ} (hright : Measurable right) (hrightInt : Integrable right)
    (hnonneg : ∀ᵐ point : ℝ × ℝ ∂volume, 0 ≤ right point)
    {rightWindow : Set ℝ} (hrightSupp : Function.support right ⊆ Prod.fst ⁻¹' rightWindow)
    {gapBound : ℝ} (hgapBound : 0 ≤ gapBound)
    (hgap : ∀ coord ∈ rightWindow, ∀ pos ∈ Icc (-2 : ℝ) 2,
      1 / 2 ≤ coord - (center + (1 / 16) * pos))
    (hgapUpper : ∀ coord ∈ rightWindow, ∀ abscissa ∈ Ico (center - 1 / 32) (center + 1 / 32),
      |coord - abscissa| ≤ gapBound) (line : ℝ × ℝ) :
    Integrable (shearCarrierDoubleDifferenceIntegrand cutoff coarse carrier
      (verticalFourierInv spectrum) right line) ∧
    HasSum (fun index : ℤ ↦ ∫ coord : ℝ,
      let ordinate := line.2 + line.1 * coord
      let coeff (shift : ℝ) := verticalFrequencyEnvelopeCoefficient window cutoff coarse carrier
        coord center (1 / 16) shift ordinate right index
      let input := shearCarrierSeriesInput center index (verticalFourierInv spectrum)
      let weighted (point : ℝ × ℝ) := (point.1 : ℂ) * input point
      (𝐞 (carrier * ordinate) : ℂ) *
        (coeff 1 * ((coord : ℂ) * modulatedShearProjection coord carrier input line -
          modulatedShearProjection coord carrier weighted line) -
        coeff 0 * ((coord : ℂ) * modulatedShearProjection coord 0 input line -
          modulatedShearProjection coord 0 weighted line)))
      (shearProjectionDoubleDifference 1 (verticalFourierInv spectrum) (fun point ↦
        (𝐞 (carrier * point.2) : ℂ) * verticalFrequencyEnvelope cutoff coarse carrier
          (fun pos ↦ (right pos : ℂ)) point) line) := by
  obtain ⟨constant, hconstant, hcoeff⟩ :=
    exists_norm_verticalFrequencyEnvelopeCoefficient_le hwindow hsupp hcutoff hcompact
  let left := verticalFourierInv spectrum
  let massL (abscissa : ℝ) := ∫ freq : ℝ, ‖spectrum (abscissa, freq)‖
  let massR (coord : ℝ) := (2 / Real.pi) * ∫ ord : ℝ, ‖right (coord, ord)‖
  let decay (index : ℤ) : ℝ := 1 / (1 + |(index : ℝ)|) ^ 2
  let mass (coords : ℝ × ℝ) := (4 * constant * gapBound) * (massL coords.1 * massR coords.2)
  have hmassInt : Integrable mass :=
    (hspecInt.norm.integral_prod_left.mul_prod
      (hrightInt.norm.integral_prod_left.const_mul _)).const_mul _
  have hmassNonneg (coords : ℝ × ℝ) : 0 ≤ mass coords :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hconstant) hgapBound)
      (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
        (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)))
  have hdecay : Summable decay := summable_one_div_one_add_abs_sq
  have hae : ∀ᵐ coord : ℝ ∂volume,
      Integrable (fun ord : ℝ ↦ right (coord, ord)) ∧ ∀ᵐ ord : ℝ ∂volume, 0 ≤ right (coord, ord) :=
    hrightInt.prod_right_ae.and (ae_ae_of_ae_prod hnonneg)
  have hsections := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae hae
  have hleftZero {abscissa : ℝ} (habscissa : abscissa ∉ Ico (center - 1 / 32) (center + 1 / 32))
      (ordinate : ℝ) : left (abscissa, ordinate) = 0 := by
    have hz (freq : ℝ) : spectrum (abscissa, freq) = 0 := by
      by_contra hnonzero
      exact habscissa (hcell hnonzero)
    simp [left, verticalFourierInv_eq_integral, hz]
  have hrightZero {coord : ℝ} (hcoord : coord ∉ rightWindow) (ordinate : ℝ) :
      right (coord, ordinate) = 0 := by
    by_contra hnonzero
    exact hcoord (hrightSupp hnonzero)
  have henvZero {coord : ℝ} (hcoord : coord ∉ rightWindow) (ordinate : ℝ) :
      verticalFrequencyEnvelope cutoff coarse carrier (fun point ↦ (right point : ℂ))
        (coord, ordinate) = 0 := by
    simp [verticalFrequencyEnvelope, hrightZero hcoord]
  have hcoefZero {coord : ℝ} (hcoord : coord ∉ rightWindow) (shift ordinate : ℝ) (index : ℤ) :
      verticalFrequencyEnvelopeCoefficient window cutoff coarse carrier
        coord center (1 / 16) shift ordinate right index = 0 := by
    simp [verticalFrequencyEnvelopeCoefficient,
      fourierCoeffOn_eq_integral _ _ (by norm_num : (-2 : ℝ) < 2), henvZero hcoord]
  let term := fun index ↦ shearCarrierCoefficientTerm window cutoff coarse carrier center
    left right index line
  have hmeas (index : ℤ) : AEStronglyMeasurable (term index) volume :=
    (measurable_shearCarrierCoefficientTerm hwindow.continuous.measurable
      hcutoff.continuous coarse carrier center (measurable_verticalFourierInv hspec) hright index
      line).aestronglyMeasurable
  have hmajorant (index : ℤ) : ∀ᵐ coords : ℝ × ℝ ∂volume,
      ‖term index coords‖ ≤ mass coords * decay index := by
    filter_upwards [hsections] with coords hrightSection
    by_cases hx : coords.1 ∈ Ico (center - 1 / 32) (center + 1 / 32)
    · by_cases hz : coords.2 ∈ rightWindow
      · let ord := line.2 + line.1 * coords.2
        let coeff (shift : ℝ) := verticalFrequencyEnvelopeCoefficient window cutoff coarse carrier
          coords.2 center (1 / 16) shift ord right index
        have hcoeffBound (shift : ℝ) (hshift : shift ∈ Icc (0 : ℝ) 1) :
            ‖coeff shift‖ ≤ constant * massR coords.2 * decay index := by
          apply (hcoeff coarse carrier coords.2 center (1 / 16) shift ord right index hcoarse
            (by norm_num) le_rfl (hgap _ hz) hshift hrightSection.1 hrightSection.2).trans
          rw [show constant * massR coords.2 * decay index =
            (constant * massR coords.2) / (1 + |(index : ℝ)|) ^ 2 by unfold decay; ring]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (integral_coarseProjectionKernel_mul_le_integral_norm hrightSection.1 ord) hconstant)
            (sq_nonneg _)
        have hcoefSub : ‖coeff 1 * Complex.exp (-2 * Real.pi * Complex.I * carrier *
            (1 / (coords.2 - coords.1) : ℝ)) - coeff 0‖ ≤
              2 * (constant * massR coords.2 * decay index) := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_exp_shearCarrier, mul_one, two_mul]
          exact add_le_add (hcoeffBound 1 (by simp)) (hcoeffBound 0 (by simp))
        let highInput := shearCarrierSeriesInput center index left
        have hhighSub :
            ‖highInput (coords.1, line.2 + line.1 * coords.1 - 1 / (coords.2 - coords.1)) -
              highInput (coords.1, line.2 + line.1 * coords.1)‖ ≤ 2 * massL coords.1 := by
          refine (norm_sub_le _ _).trans ?_
          simp only [highInput, norm_shearCarrierSeriesInput, two_mul]
          exact add_le_add (norm_verticalFourierInv_le_integral_norm _ _ _)
            (norm_verticalFourierInv_le_integral_norm _ _ _)
        simp only [term, shearCarrierCoefficientTerm, norm_mul, Circle.norm_coe, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
        calc
          _ ≤ 2 * (constant * massR coords.2 * decay index) * (gapBound * (2 * massL coords.1)) :=
            mul_le_mul hcoefSub
              (mul_le_mul (hgapUpper _ hz _ hx) hhighSub (norm_nonneg _) hgapBound)
              (mul_nonneg (abs_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans hcoefSub)
          _ = mass coords * decay index := by unfold mass; ring
      · simp only [term, shearCarrierCoefficientTerm, hcoefZero hz, zero_mul, sub_zero,
          mul_zero, norm_zero]
        exact mul_nonneg (hmassNonneg coords) (by unfold decay; positivity)
    · simpa [term, shearCarrierCoefficientTerm, shearCarrierSeriesInput, hleftZero hx] using
        mul_nonneg (hmassNonneg coords) (show 0 ≤ decay index by unfold decay; positivity)
  have hterm (index : ℤ) : Integrable (term index) :=
    (hmassInt.mul_const (decay index)).mono' (hmeas index) (hmajorant index)
  let integrand := shearCarrierDoubleDifferenceIntegrand cutoff coarse carrier left right line
  have hsum : ∀ᵐ coords : ℝ × ℝ ∂volume,
      HasSum (fun index ↦ term index coords) (integrand coords) := by
    filter_upwards [hsections] with coords hrightSection
    unfold integrand shearCarrierDoubleDifferenceIntegrand
    dsimp only
    by_cases hx : coords.1 ∈ Ico (center - 1 / 32) (center + 1 / 32)
    · by_cases hz : coords.2 ∈ rightWindow
      · let parameter := shearCellRescale center coords.1
        have hparameter := shearCellRescale_mem (center := center) hx
        have hrescale : center + (1 / 16 : ℝ) * parameter = coords.1 := by
          dsimp [parameter, shearCellRescale]
          ring
        have hs := hasSum_verticalFrequencyEnvelopeCoefficient_carrier_sub hwindow hsupp hone
          hcutoff hcompact coarse carrier coords.2 center (1 / 16) (line.2 + line.1 * coords.2)
          right hcoarse (by norm_num) le_rfl (hgap _ hz) hrightSection.1 hrightSection.2 hparameter
        dsimp only at hs
        rw [hrescale] at hs
        refine (hs.mul_left (((coords.2 - coords.1 : ℝ) : ℂ) *
          (left (coords.1, line.2 + line.1 * coords.1 - 1 / (coords.2 - coords.1)) -
            left (coords.1, line.2 + line.1 * coords.1)))).congr_fun fun index ↦ ?_
        simp only [term, shearCarrierCoefficientTerm, shearCarrierSeriesInput,
          Circle.smul_def, smul_eq_mul]
        ring
      · simpa only [term, shearCarrierCoefficientTerm, henvZero hz, hcoefZero hz, zero_mul,
          sub_zero, mul_zero, Circle.smul_def, smul_eq_mul] using
            (hasSum_zero : HasSum (fun _ : ℤ ↦ (0 : ℂ)) 0)
    · simpa only [term, shearCarrierCoefficientTerm, shearCarrierSeriesInput, hleftZero hx,
        mul_zero, sub_zero, zero_mul] using (hasSum_zero : HasSum (fun _ : ℤ ↦ (0 : ℂ)) 0)
  have hdom : Integrable (fun coords ↦ ∑' index, mass coords * decay index) := by
    simpa only [tsum_mul_left] using hmassInt.mul_const (∑' index, decay index)
  have hintegrable : Integrable integrand := by
    refine hdom.mono' ?_ ?_
    · refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun indices : Finset ℤ ↦ fun coords ↦ ∑ index ∈ indices, term index coords)
        (fun indices ↦ indices.aestronglyMeasurable_fun_sum fun index _ ↦ hmeas index) ?_
      exact hsum
    · filter_upwards [hsum, ae_all_iff.mpr hmajorant] with coords hlim hbound
      exact hlim.norm_le_of_bounded (hdecay.mul_left (mass coords)).hasSum hbound
  refine ⟨hintegrable, (hasSum_integral_of_dominated_convergence
    (fun index coords ↦ mass coords * decay index) hmeas hmajorant
    (ae_of_all _ fun coords ↦ hdecay.mul_left (mass coords)) hdom hsum).congr_fun ?_⟩
  intro index
  exact (integral_shearCarrierCoefficientTerm coarse carrier center hspec hspecInt hcell
    right index line (hterm index)).symm

theorem shearProjectionDoubleDifference_cutoff_eq_sum_carrier
    {cutoff : ℝ → ℝ} (hcutoff : Continuous cutoff) (hsupp : Function.support cutoff ⊆ Icc (-2) 2)
    {coarse : ℝ} (hcoarse : 0 < coarse) (left : ℝ × ℝ → ℂ) {right : ℝ × ℝ → ℝ}
    (hright : Integrable right) (line : ℝ × ℝ)
    (hint : ∀ carrier ∈ Finset.Icc (-⌊2 * coarse + 1⌋) ⌊2 * coarse + 1⌋,
      Integrable (shearCarrierDoubleDifferenceIntegrand cutoff coarse carrier left right line)) :
    shearProjectionDoubleDifference 1 left
        (verticalFrequencyCutoff cutoff coarse (fun point ↦ (right point : ℂ))) line =
      ∑ carrier ∈ Finset.Icc (-⌊2 * coarse + 1⌋) ⌊2 * coarse + 1⌋,
        ∫ coords, shearCarrierDoubleDifferenceIntegrand cutoff coarse carrier
          left right line coords := by
  let carriers := Finset.Icc (-⌊2 * coarse + 1⌋) ⌊2 * coarse + 1⌋
  have hc := ae_verticalFrequencyCutoff_eq_sum_envelope hcutoff hsupp hcoarse
    (Complex.ofRealCLM.integrable_comp hright)
  have hcoords := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae hc
  unfold shearProjectionDoubleDifference
  rw [← integral_finsetSum carriers hint]
  refine integral_congr_ae ?_
  filter_upwards [hcoords] with coords heq
  simp only [Complex.ofRealCLM_apply] at heq
  dsimp only
  rw [heq, heq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [shearCarrierDoubleDifferenceIntegrand, Circle.smul_def, smul_eq_mul, carriers]

private theorem abs_shearOrdinate_sub_le_of_mem_unitSquare {index : ℤ × ℤ}
    {line reference : ℝ × ℝ} (hline : line ∈ unitSquare index)
    (href : reference ∈ unitSquare index) (coord : ℝ) :
    |(line.2 + line.1 * coord) - (reference.2 + reference.1 * coord)| ≤ 1 + |coord| := by
  have hslope : |line.1 - reference.1| ≤ 1 := abs_le.mpr
    ⟨by linarith [hline.1.1, href.1.2], by linarith [hline.1.2, href.1.1]⟩
  have hintercept : |line.2 - reference.2| ≤ 1 := abs_le.mpr
    ⟨by linarith [hline.2.1, href.2.2], by linarith [hline.2.2, href.2.1]⟩
  rw [show line.2 + line.1 * coord - (reference.2 + reference.1 * coord) =
    line.2 - reference.2 + (line.1 - reference.1) * coord by ring]
  exact (abs_add_le _ _).trans (add_le_add hintercept (by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hslope))

private theorem measurable_modulatedShearProjection_pair {input : ℝ × ℝ → ℂ}
    (hinput : Measurable input) (carrier : ℝ) :
    Measurable (fun pair : ℝ × (ℝ × ℝ) ↦ modulatedShearProjection pair.1 carrier input pair.2) := by
  have hm : Measurable (fun data : (ℝ × (ℝ × ℝ)) × ℝ ↦
      let lift := 1 / (data.1.1 - data.2)
      let ordinate := data.1.2.2 + data.1.2.1 * data.2
      Complex.exp (-2 * Real.pi * Complex.I * carrier * lift) *
        (input (data.2, ordinate - lift) - input (data.2, ordinate))) := by
    dsimp only
    exact (by fun_prop : Measurable (fun data : (ℝ × (ℝ × ℝ)) × ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * carrier * (1 / (data.1.1 - data.2) : ℝ)))).mul
      ((hinput.comp (by fun_prop)).sub (hinput.comp (by fun_prop)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem lintegral_mul_modulatedShearProjection_le_unitSquare {rightWindow : Set ℝ}
    {lines : Set (ℝ × ℝ)} (hlines : MeasurableSet lines) (hwindow : MeasurableSet rightWindow)
    (upper : ℝ) (hbound : rightWindow ⊆ Icc (-upper) upper) (carrier : ℝ)
    {input : ℝ × ℝ → ℂ} (hinput : Measurable input)
    {right : ℝ × ℝ → ℝ} (hright : Measurable right) (hrightInt : Integrable right)
    (hnonneg : ∀ᵐ point : ℝ × ℝ ∂volume, 0 ≤ right point) (constant : ℝ≥0∞)
    {coefficient : ℝ × (ℝ × ℝ) → ℝ≥0∞} (hcoeffMeas : Measurable coefficient)
    (hcoeff : ∀ᵐ coord : ℝ ∂volume, coord ∈ rightWindow → ∀ line : ℝ × ℝ,
      coefficient (coord, line) ≤ constant *
        ‖verticalSmoothing coarseProjectionKernel (fun point ↦ (right point : ℂ))
          (coord, line.2 + line.1 * coord)‖ₑ) :
    (∫⁻ line in lines, ∫⁻ coord in rightWindow,
      ‖modulatedShearProjection coord carrier input line‖ₑ * coefficient (coord, line)) ≤
      (∑' index : ℤ × ℤ, ⨆ coord : rightWindow, eLpNorm
        (modulatedShearProjection coord carrier input) 2 (volume.restrict (unitSquare index)) ^ 2) ^
        (1 / 2 : ℝ) *
        (∫⁻ line in lines, (∫⁻ coord in rightWindow,
          (constant * ENNReal.ofReal ((2 * (1 + (1 + upper) ^ 2)) ^ 2)) *
            ‖verticalSmoothing coarseProjectionKernel (fun point ↦ (right point : ℂ))
              (coord, line.2 + line.1 * coord)‖ₑ) ^ 2) ^ (1 / 2 : ℝ) := by
  let μ : Measure rightWindow := volume.comap Subtype.val
  let ψ := (2 * (1 + (1 + upper) ^ 2)) ^ 2
  let smoothed := verticalSmoothing coarseProjectionKernel (fun point ↦ (right point : ℂ))
  let factor (pair : rightWindow × (ℝ × ℝ)) := ‖modulatedShearProjection
    pair.1 carrier input pair.2‖ₑ
  let coeff (pair : rightWindow × (ℝ × ℝ)) := coefficient (pair.1, pair.2)
  let envelope (pair : rightWindow × (ℝ × ℝ)) := (constant * ENNReal.ofReal ψ) *
    ‖smoothed (pair.1, pair.2.2 + pair.2.1 * pair.1)‖ₑ
  have hcoemeas : Measurable (fun pair : rightWindow × (ℝ × ℝ) ↦ ((pair.1 : ℝ), pair.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hf : Measurable factor :=
    ((measurable_modulatedShearProjection_pair hinput carrier).comp hcoemeas).enorm
  have hc : Measurable coeff := hcoeffMeas.comp hcoemeas
  have hsmooth := measurable_verticalSmoothing continuous_coarseProjectionKernel.measurable
    (Complex.continuous_ofReal.measurable.comp hright)
  have he : Measurable envelope := measurable_const.mul (hsmooth.comp
    (((measurable_subtype_coe.comp measurable_fst)).prodMk (measurable_snd.snd.add
      (measurable_snd.fst.mul (measurable_subtype_coe.comp measurable_fst))))).enorm
  have hcoe : MeasurableEmbedding (Subtype.val : rightWindow → ℝ) :=
    MeasurableEmbedding.subtype_coe hwindow
  have : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]
    rw [comap_subtype_coe_apply hwindow, Set.image_univ, Subtype.range_coe]
    exact (measure_mono hbound).trans_lt isCompact_Icc.measure_lt_top⟩
  have hprop : ∀ᵐ coord : ℝ ∂volume.restrict rightWindow,
      (∀ line : ℝ × ℝ, coefficient (coord, line) ≤ constant *
        ‖smoothed (coord, line.2 + line.1 * coord)‖ₑ) ∧
      Integrable (fun ord : ℝ ↦ right (coord, ord)) ∧
      ∀ᵐ ord : ℝ ∂volume, 0 ≤ right (coord, ord) := by
    filter_upwards [ae_restrict_mem hwindow, hcoeff.filter_mono ae_restrict_le,
      hrightInt.prod_right_ae.filter_mono ae_restrict_le,
      (ae_ae_of_ae_prod hnonneg).filter_mono ae_restrict_le] with coord hmem hcoef hint hnon
    exact ⟨hcoef hmem, hint, hnon⟩
  have hprop' := hprop
  rw [← map_comap_subtype_coe hwindow (volume : Measure ℝ), hcoe.ae_map_iff] at hprop'
  have hcompare (index : ℤ × ℤ) : ∀ᵐ coord ∂μ,
      ∀ line ∈ unitSquare index, ∀ reference ∈ unitSquare index,
        coeff (coord, line) ≤ envelope (coord, reference) := by
    filter_upwards [hprop'] with coord hcoord
    intro line hline reference href
    have hdist := (abs_shearOrdinate_sub_le_of_mem_unitSquare hline href (coord : ℝ)).trans
      (add_le_add_right (abs_le.mpr (hbound coord.property)) 1)
    have hshift := norm_verticalSmoothing_ofReal_coarseProjectionKernel_le_of_abs_sub_le
      hcoord.2.1 hcoord.2.2 hdist
    have hshift' := ENNReal.ofReal_le_ofReal hshift
    rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_norm, ofReal_norm] at hshift'
    exact (hcoord.1 line).trans (by
      dsimp only [coeff, envelope, ψ, smoothed] at *
      rw [mul_assoc]
      exact mul_le_mul_right hshift' constant)
  have hcs := setLIntegral_lintegral_mul_le_tsum_iSup_of_iUnion_eq_univ
    (μ := μ) (ν := (volume : Measure (ℝ × ℝ)))
    hf.aemeasurable hc.aemeasurable he.aemeasurable hlines measurableSet_unitSquare
    pairwiseDisjoint_unitSquare iUnion_unitSquare (fun index ↦ by simp [volume_unitSquare]) hcompare
  simp only [factor, coeff, envelope, μ, ψ, smoothed] at hcs
  have hfactorIntegral (line : ℝ × ℝ) := lintegral_subtype_comap (μ := volume) hwindow
    (fun coord ↦ ‖modulatedShearProjection coord carrier input line‖ₑ * coefficient (coord, line))
  have henvelopeIntegral (line : ℝ × ℝ) := lintegral_subtype_comap (μ := volume) hwindow
    (fun coord ↦ (constant * ENNReal.ofReal ((2 * (1 + (1 + upper) ^ 2)) ^ 2)) *
      ‖verticalSmoothing coarseProjectionKernel (fun point ↦ (right point : ℂ))
        (coord, line.2 + line.1 * coord)‖ₑ)
  have hLp (index : ℤ × ℤ) (coord : rightWindow) :
      (∫⁻ line in unitSquare index, ‖modulatedShearProjection coord carrier input line‖ₑ ^ 2) ^
        (1 / 2 : ℝ) = eLpNorm (modulatedShearProjection coord carrier input) 2
          (volume.restrict (unitSquare index)) := by
    have hm : Measurable (modulatedShearProjection coord carrier input) :=
      (measurable_modulatedShearProjection_pair hinput carrier).comp
      (measurable_prodMk_left (x := (coord : ℝ)))
    rw [lintegral_sq_enorm_eq_eLpNorm_sq hm.aestronglyMeasurable, ← ENNReal.rpow_natCast_mul]
    norm_num
  simp_rw [hfactorIntegral, henvelopeIntegral, hLp,
    ENNReal.iSup_pow_of_ne_zero (by norm_num : (2 : ℕ) ≠ 0)] at hcs
  exact hcs

private theorem ae_lintegral_enorm_verticalSmoothing_eq_enorm_shearProjection
    {right : ℝ × ℝ → ℝ} (hright : Measurable right) (hrightInt : Integrable right)
    (hnonneg : ∀ᵐ point : ℝ × ℝ ∂volume, 0 ≤ right point) :
    let smoothed := verticalSmoothing coarseProjectionKernel (fun point ↦ (right point : ℂ))
    ∀ᵐ line : ℝ × ℝ ∂volume,
      (∫⁻ coord : ℝ, ‖smoothed (coord, line.2 + line.1 * coord)‖ₑ) =
        ‖shearProjection smoothed line‖ₑ := by
  let smoothed := verticalSmoothing coarseProjectionKernel (fun point ↦ (right point : ℂ))
  let realSmoothed (point : ℝ × ℝ) :=
    ∫ ord : ℝ, coarseProjectionKernel (point.2 - ord) * right (point.1, ord)
  have hreal (point : ℝ × ℝ) : smoothed point = (realSmoothed point : ℂ) := by
    simp only [smoothed, realSmoothed, verticalSmoothing, ← Complex.ofReal_mul,
      integral_complex_ofReal]
  have hsmoothMeas : Measurable smoothed := measurable_verticalSmoothing
    continuous_coarseProjectionKernel.measurable (Complex.continuous_ofReal.measurable.comp hright)
  have hsmoothInt : Integrable smoothed := integrable_verticalSmoothing
    continuous_coarseProjectionKernel.measurable integrable_coarseProjectionKernel
    (Complex.continuous_ofReal.measurable.comp hright) (Complex.ofRealCLM.integrable_comp hrightInt)
  have hsections := ae_ae_of_ae_prod hnonneg
  filter_upwards [ae_integrable_shearProjection_integrand hsmoothMeas hsmoothInt] with line hint
  let data (coord : ℝ) := realSmoothed (coord, line.2 + line.1 * coord)
  have hdata : Integrable data := by
    have hh := Complex.reCLM.integrable_comp hint
    simpa only [hreal, Complex.reCLM_apply, Complex.ofReal_re, data] using hh
  have hnon : ∀ᵐ coord : ℝ ∂volume, 0 ≤ data coord := hsections.mono fun coord hn ↦
    integral_nonneg_of_ae (hn.mono fun ord hord ↦ mul_nonneg (coarseProjectionKernel_nonneg _) hord)
  have hnorm : ∀ᵐ coord : ℝ ∂volume,
      ‖smoothed (coord, line.2 + line.1 * coord)‖ₑ = ENNReal.ofReal (data coord) := by
    filter_upwards [hnon] with coord hp
    rw [← ofReal_norm, hreal, Complex.norm_real, Real.norm_of_nonneg hp]
  change (∫⁻ coord : ℝ, ‖smoothed (coord, line.2 + line.1 * coord)‖ₑ) = _
  rw [lintegral_congr_ae hnorm, ← ofReal_integral_eq_lintegral_ofReal hdata hnon]
  have hproj : shearProjection smoothed line = Complex.ofReal (∫ coord, data coord) := by
    unfold shearProjection
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun coord ↦ hreal (coord, line.2 + line.1 * coord))
  change _ = ‖shearProjection smoothed line‖ₑ
  rw [hproj, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg_of_ae hnon)]

theorem exists_lintegral_mul_modulatedShearProjection_le_of_shearProjection_eq_zero
    (upper : ℝ) : ∃ bound : ℝ≥0∞, bound < ∞ ∧
    ∀ {leftWindow rightWindow : Set ℝ}, MeasurableSet rightWindow →
      leftWindow ⊆ Icc (-upper) upper → rightWindow ⊆ Icc (-upper) upper →
      IsSeparated leftWindow rightWindow 1 upper →
      ∀ {input : ℝ × ℝ → ℂ}, Measurable input → HorizontallySupported input leftWindow →
        MemLp input 2 volume → ∀ {high carrier : ℝ}, 1 ≤ high → |carrier| ≤ 3 * high →
        VerticallyBandLimited input high →
        ∀ {right : ℝ × ℝ → ℝ}, Measurable right → Integrable right → MemLp right 2 volume →
          (∀ᵐ point : ℝ × ℝ ∂volume, 0 ≤ right point) →
          ∀ (constant : ℝ≥0∞) {coefficient : ℝ × (ℝ × ℝ) → ℝ≥0∞}, Measurable coefficient →
          (∀ᵐ coord : ℝ ∂volume, coord ∈ rightWindow → ∀ line : ℝ × ℝ,
            coefficient (coord, line) ≤ constant *
              ‖verticalSmoothing coarseProjectionKernel (fun point ↦ (right point : ℂ))
                (coord, line.2 + line.1 * coord)‖ₑ) →
          let complexRight : ℝ × ℝ → ℂ := fun point ↦ right point
          (∫⁻ line in {line | shearProjection complexRight line = 0},
            ∫⁻ coord in rightWindow,
              ‖modulatedShearProjection coord carrier input line‖ₑ * coefficient (coord, line)) ≤
            bound * constant * ENNReal.ofReal (high ^ (-1 / 2 : ℝ)) * eLpNorm input 2 volume *
              (verticalEnergy 1 1 complexRight).rpow (1 / 2) := by
  obtain ⟨modulationBound, hmodFin, hmod⟩ :=
    tsum_iSup_eLpNorm_modulatedShearProjection_sq_le upper
  obtain ⟨energyBound, henergyFin, henergy⟩ :=
    lintegral_norm_shearProjection_verticalSmoothing_sq_le_of_shearProjection_eq_zero
  let shiftBound := ENNReal.ofReal ((2 * (1 + (1 + upper) ^ 2)) ^ 2)
  let bound := modulationBound ^ (1 / 2 : ℝ) * shiftBound * energyBound ^ (1 / 2 : ℝ)
  refine ⟨bound, ?_, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hmodFin.ne) ENNReal.ofReal_lt_top)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) henergyFin.ne)
  intro leftWindow rightWindow hwindow hleft hrightBounds hsep input hinput hsupport hinputLp
    high carrier hhigh hcarrier hband right hright hrightInt hrightLp hnonneg constant coefficient
    hcoeffMeas hcoeff
  let complexRight : ℝ × ℝ → ℂ := fun point ↦ right point
  let lines := {line | shearProjection complexRight line = 0}
  let smoothed := verticalSmoothing coarseProjectionKernel complexRight
  have hc : Measurable complexRight := Complex.continuous_ofReal.measurable.comp hright
  have hcomplexLp : MemLp complexRight 2 volume := by
    apply hrightLp.congr_norm hc.aestronglyMeasurable (Eventually.of_forall fun point ↦ ?_)
    exact (Complex.norm_real (right point)).symm
  have hlines : MeasurableSet lines :=
    (measurable_shearProjection hc) (measurableSet_singleton 0)
  have hcs := lintegral_mul_modulatedShearProjection_le_unitSquare hlines hwindow upper
    hrightBounds carrier hinput hright hrightInt hnonneg constant hcoeffMeas hcoeff
  change (∫⁻ line in lines, ∫⁻ coord in rightWindow,
    ‖modulatedShearProjection coord carrier input line‖ₑ * coefficient (coord, line)) ≤ _
  apply hcs.trans
  have hmodBound := hmod hleft hrightBounds hsep hsupport hinputLp hhigh hcarrier hband
  have henergyBound := henergy complexRight hc
    (memLp_one_iff_integrable.mpr (Complex.ofRealCLM.integrable_comp hrightInt))
    hcomplexLp
  have henv (line : ℝ × ℝ) :
      (∫⁻ coord in rightWindow,
        (constant * shiftBound) * ‖smoothed (coord, line.2 + line.1 * coord)‖ₑ) ≤
        (constant * shiftBound) * ∫⁻ coord : ℝ, ‖smoothed (coord, line.2 + line.1 * coord)‖ₑ := by
    have hm : Measurable (fun coord : ℝ ↦ ‖smoothed (coord, line.2 + line.1 * coord)‖ₑ) :=
      ((measurable_verticalSmoothing continuous_coarseProjectionKernel.measurable hc).comp
        (by fun_prop)).enorm
    rw [lintegral_const_mul _ hm]
    exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _
  have henvSquare : (∫⁻ line in lines,
      (∫⁻ coord in rightWindow,
        (constant * shiftBound) * ‖smoothed (coord, line.2 + line.1 * coord)‖ₑ) ^ 2) ≤
        (constant * shiftBound) ^ 2 * (energyBound * verticalEnergy 1 1 complexRight) := by
    have hnorm : Measurable (fun line ↦ ‖shearProjection smoothed line‖ₑ ^ 2) :=
      (measurable_shearProjection
        (measurable_verticalSmoothing
          continuous_coarseProjectionKernel.measurable hc)).enorm.pow_const 2
    calc
      _ ≤ ∫⁻ line in lines, (constant * shiftBound) ^ 2 * ‖shearProjection smoothed line‖ₑ ^ 2 := by
        apply lintegral_mono_ae
        filter_upwards [(ae_lintegral_enorm_verticalSmoothing_eq_enorm_shearProjection
          hright hrightInt hnonneg).filter_mono (ae_restrict_le (s := lines))] with line heq
        have h := pow_le_pow_left' (henv line) 2
        change (∫⁻ coord : ℝ, ‖smoothed (coord, line.2 + line.1 * coord)‖ₑ) = _ at heq
        rw [heq, mul_pow] at h
        exact h
      _ = (constant * shiftBound) ^ 2 * ∫⁻ line in lines, ‖shearProjection smoothed line‖ₑ ^ 2 :=
        lintegral_const_mul _ hnorm
      _ ≤ _ := mul_le_mul_right henergyBound _
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hcombine := mul_le_mul (ENNReal.rpow_le_rpow hmodBound hhalf)
    (ENNReal.rpow_le_rpow henvSquare hhalf) zero_le zero_le
  refine hcombine.trans_eq ?_
  have hpow (value : ℝ≥0∞) : (value ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = value := by
    rw [← ENNReal.rpow_natCast_mul]
    norm_num
  have hhighPos : 0 < high := zero_lt_one.trans_le hhigh
  have hfrequency : ENNReal.ofReal high⁻¹ ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (high ^ (-1 / 2 : ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hhighPos), ← Real.rpow_neg_one high,
      ← Real.rpow_mul hhighPos.le]
    congr 2
    ring
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hhalf, hpow, hfrequency]
  change _ = bound * constant * ENNReal.ofReal (high ^ (-1 / 2 : ℝ)) *
    eLpNorm input 2 volume * (verticalEnergy 1 1 complexRight ^ (1 / 2 : ℝ))
  unfold bound
  ac_rfl

private theorem verticalFourierInv_mul_fst (weight : ℝ → ℂ) (spectrum : ℝ × ℝ → ℂ)
    (point : ℝ × ℝ) :
    verticalFourierInv (fun pair ↦ weight pair.1 * spectrum pair) point =
      weight point.1 * verticalFourierInv spectrum point := by
  simp only [verticalFourierInv_eq_integral, ← integral_const_mul]
  congr 1
  funext freq
  ring

private theorem verticallyBandLimited_mul_fst_of_integrable_spectrum
    {spectrum : ℝ × ℝ → ℂ} {high : ℝ} (hspec : Measurable spectrum)
    (hspecInt : Integrable spectrum) (hspecLp : MemLp spectrum 2 volume)
    (hfreq : ∀ᵐ point ∂(volume : Measure (ℝ × ℝ)),
      |point.2| ∉ Icc (high / 2) (2 * high) → spectrum point = 0)
    {weight : ℝ → ℂ} (hweight : Measurable weight) {bound : ℝ≥0}
    (hb : ∀ point : ℝ × ℝ, ‖weight point.1 * spectrum point‖ ≤ bound * ‖spectrum point‖) :
    VerticallyBandLimited (fun point ↦ weight point.1 * verticalFourierInv spectrum point)
      high := by
  let weighted (point : ℝ × ℝ) := weight point.1 * spectrum point
  have hm : Measurable weighted := (hweight.comp measurable_fst).mul hspec
  have hwLp : MemLp weighted 2 volume :=
    hspecLp.of_le_mul hm.aestronglyMeasurable (ae_of_all _ hb)
  have hwInt : Integrable weighted :=
    (hspecInt.norm.const_mul (bound : ℝ)).mono' hm.aestronglyMeasurable
      (ae_of_all _ hb)
  refine ⟨weighted, hwLp, ?_, ?_⟩
  · have heq : verticalFourierInv weighted = fun point ↦
        weight point.1 * verticalFourierInv spectrum point :=
      funext (verticalFourierInv_mul_fst weight spectrum)
    rw [← heq]
    exact hasVerticalSpectrum_verticalFourierInv hwLp hwInt
  · filter_upwards [hfreq] with point hp hout
    simp [weighted, hp hout]

private theorem eLpNorm_mul_fst_le {input : ℝ × ℝ → ℂ} {weight : ℝ → ℂ}
    (hinput : Measurable input) (hweight : Measurable weight) {bound : ℝ≥0}
    (hb : ∀ point : ℝ × ℝ, ‖weight point.1 * input point‖ ≤ bound * ‖input point‖) :
    eLpNorm (fun point ↦ weight point.1 * input point) 2 volume ≤
      (bound : ℝ≥0∞) * eLpNorm input 2 volume := by
  simpa only [ENNReal.smul_def, smul_eq_mul, Function.comp_def, Pi.mul_def] using
    (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := bound)
      (ae_of_all _ fun point ↦ show ‖weight point.1 * input point‖₊ ≤ bound * ‖input point‖₊
        from NNReal.coe_le_coe.mp (hb point)) 2)

private theorem enorm_carrier_projection_le {rightWindow : Set ℝ}
    {coeff : ℝ × (ℝ × ℝ) → ℂ}
    (hzero : ∀ coord ∉ rightWindow, ∀ line, coeff (coord, line) = 0)
    (factor projection : ℂ) (coord : ℝ) (line : ℝ × ℝ) {bound : ℝ≥0∞}
    (hfactor : coord ∈ rightWindow → ‖factor‖ₑ ≤ bound) :
    ‖coeff (coord, line) * (factor * projection)‖ₑ ≤
      rightWindow.indicator (fun _ ↦ ‖projection‖ₑ * (bound * ‖coeff (coord, line)‖ₑ)) coord := by
  by_cases hm : coord ∈ rightWindow
  · rw [indicator_of_mem hm, enorm_mul, enorm_mul]
    calc
      _ ≤ ‖coeff (coord, line)‖ₑ * (bound * ‖projection‖ₑ) := by
        gcongr
        exact hfactor hm
      _ = _ := by ac_rfl
  · rw [indicator_of_notMem hm, hzero coord hm, zero_mul, enorm_zero]

private theorem setLIntegral_setLIntegral_add_four {coords : Set ℝ} {lines : Set (ℝ × ℝ)}
    {first second third fourth : ℝ × (ℝ × ℝ) → ℝ≥0∞}
    (hfirst : Measurable first) (hsecond : Measurable second)
    (hthird : Measurable third) :
    (∫⁻ line in lines, ∫⁻ coord in coords,
      (first (coord, line) + second (coord, line)) +
        (third (coord, line) + fourth (coord, line))) =
      ((∫⁻ line in lines, ∫⁻ coord in coords, first (coord, line)) +
        (∫⁻ line in lines, ∫⁻ coord in coords, second (coord, line))) +
      ((∫⁻ line in lines, ∫⁻ coord in coords, third (coord, line)) +
        (∫⁻ line in lines, ∫⁻ coord in coords, fourth (coord, line))) := by
  have split (line : ℝ × ℝ) :
      (∫⁻ coord in coords, (first (coord, line) + second (coord, line)) +
        (third (coord, line) + fourth (coord, line))) =
        ((∫⁻ coord in coords, first (coord, line)) + (∫⁻ coord in coords, second (coord, line))) +
        ((∫⁻ coord in coords, third (coord, line)) +
          (∫⁻ coord in coords, fourth (coord, line))) := by
    have hpair : Measurable (fun coord : ℝ ↦ (coord, line)) :=
      measurable_id.prodMk measurable_const
    have hsum : Measurable (fun coord ↦ first (coord, line) + second (coord, line)) :=
      (hfirst.comp hpair).add (hsecond.comp hpair)
    have hfirst' : Measurable (fun coord ↦ first (coord, line)) := hfirst.comp hpair
    have hthird' : Measurable (fun coord ↦ third (coord, line)) := hthird.comp hpair
    rw [lintegral_add_left hsum, lintegral_add_left hfirst', lintegral_add_left hthird']
  simp only [split]
  have hfirst' := hfirst.lintegral_prod_left' (μ := volume.restrict coords)
  have hsecond' := hsecond.lintegral_prod_left' (μ := volume.restrict coords)
  have hthird' := hthird.lintegral_prod_left' (μ := volume.restrict coords)
  have hsum : Measurable (fun line ↦ (∫⁻ coord in coords, first (coord, line)) +
      (∫⁻ coord in coords, second (coord, line))) := hfirst'.add hsecond'
  rw [lintegral_add_left hsum, lintegral_add_left hfirst', lintegral_add_left hthird']

private theorem enorm_integral_gapSplit_le {rightWindow : Set ℝ}
    (hwindow : MeasurableSet rightWindow) {coeff : ℝ → ℝ × (ℝ × ℝ) → ℂ}
    (hm : ∀ shift, Measurable (coeff shift))
    (hzero : ∀ shift coord, coord ∉ rightWindow → ∀ line, coeff shift (coord, line) = 0)
    {input weighted : ℝ × ℝ → ℂ} (hi : Measurable input) (hw : Measurable weighted)
    {upper : ℝ} (hupper : rightWindow ⊆ Icc (-upper) upper) (carrier : ℝ)
    {lines : Set (ℝ × ℝ)} :
    let bound := ENNReal.ofReal upper
    let piece (shift carrier : ℝ) (input : ℝ × ℝ → ℂ) (factor : ℝ≥0∞) :=
      ∫⁻ line in lines, ∫⁻ coord in rightWindow,
        ‖modulatedShearProjection coord carrier input line‖ₑ *
          (factor * ‖coeff shift (coord, line)‖ₑ)
    (∫⁻ line in lines, ‖∫ coord : ℝ,
      (𝐞 (carrier * (line.2 + line.1 * coord)) : ℂ) *
        (coeff 1 (coord, line) * ((coord : ℂ) * modulatedShearProjection coord carrier input line -
          modulatedShearProjection coord carrier weighted line) -
         coeff 0 (coord, line) * ((coord : ℂ) * modulatedShearProjection coord 0 input line -
          modulatedShearProjection coord 0 weighted line))‖ₑ) ≤
      (piece 1 carrier input bound + piece 1 carrier weighted 1) +
      (piece 0 0 input bound + piece 0 0 weighted 1) := by
  dsimp only
  let part (shift carrier : ℝ) (input : ℝ × ℝ → ℂ) (factor : ℝ≥0∞)
      (coord : ℝ) (line : ℝ × ℝ) :=
    ‖modulatedShearProjection coord carrier input line‖ₑ *
      (factor * ‖coeff shift (coord, line)‖ₑ)
  have hp (shift carrier : ℝ) {input : ℝ × ℝ → ℂ} (hmeas : Measurable input)
      (factor : ℝ≥0∞) : Measurable (fun pair : ℝ × (ℝ × ℝ) ↦
        part shift carrier input factor pair.1 pair.2) :=
    (measurable_modulatedShearProjection_pair hmeas carrier).enorm.mul
      (measurable_const.mul (hm shift).enorm)
  let first := part 1 carrier input (ENNReal.ofReal upper)
  let second := part 1 carrier weighted 1
  let third := part 0 0 input (ENNReal.ofReal upper)
  let fourth := part 0 0 weighted 1
  let pieces (coord : ℝ) (line : ℝ × ℝ) :=
    (first coord line + second coord line) + (third coord line + fourth coord line)
  have hsumLine : (∫⁻ line in lines, ∫⁻ coord in rightWindow, pieces coord line) =
      ((∫⁻ line in lines, ∫⁻ coord in rightWindow, first coord line) +
       (∫⁻ line in lines, ∫⁻ coord in rightWindow, second coord line)) +
      ((∫⁻ line in lines, ∫⁻ coord in rightWindow, third coord line) +
       (∫⁻ line in lines, ∫⁻ coord in rightWindow, fourth coord line)) := by
    exact setLIntegral_setLIntegral_add_four
      (fourth := fun pair ↦ fourth pair.1 pair.2)
      (hp 1 carrier hi _) (hp 1 carrier hw _) (hp 0 0 hi _)
  refine le_trans ?_ hsumLine.le
  apply lintegral_mono
  intro line
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  dsimp only
  rw [← lintegral_indicator hwindow (fun coord ↦ pieces coord line)]
  apply lintegral_mono
  intro coord
  have hbound (hmem : coord ∈ rightWindow) : ‖(coord : ℂ)‖ₑ ≤ ENNReal.ofReal upper := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (abs_le.mpr (hupper hmem))
  have hchar : ‖(↑(𝐞 (carrier * (line.2 + line.1 * coord))) : ℂ)‖ₑ = 1 := by
    rw [← ofReal_norm, Circle.norm_coe, ENNReal.ofReal_one]
  dsimp only
  rw [enorm_mul, hchar, one_mul, mul_sub, mul_sub]
  by_cases hmem : coord ∈ rightWindow
  · rw [indicator_of_mem hmem]
    unfold pieces first second third fourth
    have hp1 (shift frequency : ℝ) :
        ‖coeff shift (coord, line) *
          ((coord : ℂ) * modulatedShearProjection coord frequency input line)‖ₑ ≤
          part shift frequency input (ENNReal.ofReal upper) coord line := by
      simpa only [indicator_of_mem hmem, part] using
        enorm_carrier_projection_le (hzero shift) (coord : ℂ)
          (modulatedShearProjection coord frequency input line) coord line hbound
    have hp2 (shift frequency : ℝ) :
        ‖coeff shift (coord, line) * modulatedShearProjection coord frequency weighted line‖ₑ ≤
          part shift frequency weighted 1 coord line := by
      dsimp only [part]
      rw [enorm_mul, one_mul, mul_comm]
    exact enorm_sub_le.trans (add_le_add (enorm_sub_le.trans (add_le_add (hp1 1 carrier)
      (hp2 1 carrier))) (enorm_sub_le.trans (add_le_add (hp1 0 0) (hp2 0 0))))
  · simp [indicator_of_notMem hmem, hzero _ _ hmem]

private theorem support_verticalFourierInv_subset {spectrum : ℝ × ℝ → ℂ} {window : Set ℝ}
    (hsupport : Function.support spectrum ⊆ Prod.fst ⁻¹' window) :
    Function.support (verticalFourierInv spectrum) ⊆ Prod.fst ⁻¹' window := by
  rintro ⟨coord, ord⟩ hpoint
  by_contra hcoord
  have hz (freq : ℝ) : spectrum (coord, freq) = 0 :=
    Function.notMem_support.mp (fun hfreq ↦ hcoord (show coord ∈ window from hsupport hfreq))
  exact hpoint (by simp [verticalFourierInv_eq_integral, hz])

private theorem norm_verticalFrequencyEnvelopeCoefficient_eq_zero_of_not_mem
    {window cutoff : ℝ → ℝ} {coarse carrier center shift : ℝ} {index : ℤ}
    {right : ℝ × ℝ → ℝ} {rightWindow : Set ℝ}
    (hsupport : Function.support right ⊆ Prod.fst ⁻¹' rightWindow)
    {coord : ℝ} (hcoord : coord ∉ rightWindow) (ord : ℝ) :
    verticalFrequencyEnvelopeCoefficient window cutoff coarse carrier coord center (1 / 16)
      shift ord right index = 0 := by
  have hz (ordinate : ℝ) : right (coord, ordinate) = 0 :=
    Function.notMem_support.mp (fun hpt ↦ hcoord (hsupport hpt))
  simp [verticalFrequencyEnvelopeCoefficient, verticalFrequencyEnvelope, hz,
    fourierCoeffOn_eq_integral _ _ (by norm_num : (-2 : ℝ) < 2)]

private theorem exists_lintegral_carrier_cell_le (upper : ℝ)
    {window cutoff : ℝ → ℝ}
    (hwindow : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) window)
    (hsupp : tsupport window ⊆ Ioo (-2) 2)
    (hwindowOne : EqOn window (fun _ ↦ 1) (Icc (-(1 / 2 : ℝ)) (1 / 2)))
    (hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cutoff)
    (hcompact : HasCompactSupport cutoff) :
    ∃ bound : ℝ≥0∞, bound < ∞ ∧
      ∀ {leftWindow rightWindow : Set ℝ}, MeasurableSet rightWindow →
        leftWindow ⊆ Icc (-upper) upper → rightWindow ⊆ Icc (-upper) upper →
        IsSeparated leftWindow rightWindow 1 upper →
        ∀ {center : ℝ}, (Ico (center - 1 / 32) (center + 1 / 32) ∩ leftWindow).Nonempty →
        ∀ {spectrum : ℝ × ℝ → ℂ}, Measurable spectrum → Integrable spectrum →
          MemLp spectrum 2 volume →
          Function.support spectrum ⊆
            Prod.fst ⁻¹' (Ico (center - 1 / 32) (center + 1 / 32) ∩ leftWindow) →
          ∀ {right : ℝ × ℝ → ℝ}, Measurable right → Integrable right → MemLp right 2 volume →
            Function.support right ⊆ Prod.fst ⁻¹' rightWindow →
            (∀ᵐ point : ℝ × ℝ ∂volume, 0 ≤ right point) →
            ∀ {coarse high carrier : ℝ}, 1 ≤ coarse → coarse ≤ high → |carrier| ≤ 3 * high →
              (∀ᵐ point : ℝ × ℝ ∂volume,
                |point.2| ∉ Icc (high / 2) (2 * high) → spectrum point = 0) →
              let complexRight : ℝ × ℝ → ℂ := fun point ↦ right point
              (∀ line, Integrable (shearCarrierDoubleDifferenceIntegrand cutoff coarse carrier
                (verticalFourierInv spectrum) right line)) ∧
              (∫⁻ line in {line | shearProjection complexRight line = 0},
                ‖∫ coords, shearCarrierDoubleDifferenceIntegrand cutoff coarse carrier
                  (verticalFourierInv spectrum) right line coords‖ₑ) ≤
                bound * ENNReal.ofReal (high ^ (-1 / 2 : ℝ)) *
                  eLpNorm (verticalFourierInv spectrum) 2 volume *
                  (verticalEnergy 1 1 complexRight).rpow (1 / 2) := by
  classical
  obtain ⟨w5, hw5, hcoeff⟩ :=
    exists_norm_verticalFrequencyEnvelopeCoefficient_le hwindow hsupp hsmooth hcompact
  obtain ⟨w46, hw46, hestimate⟩ :=
    exists_lintegral_mul_modulatedShearProjection_le_of_shearProjection_eq_zero upper
  let radius : ℝ≥0 := ⟨max upper 0, le_max_right _ _⟩
  let bound := 12 * w46 * (radius : ℝ≥0∞) * ENNReal.ofReal w5
  refine ⟨bound, ?_, ?_⟩
  · unfold bound
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hw46) ENNReal.coe_lt_top)
      ENNReal.ofReal_lt_top
  intro leftWindow rightWindow hrightWin hleftBounds hrightBounds hsep center hret
    spectrum hspec hspecInt hspecLp hsuppL right hright hrightInt hrightLp hsuppR hn
    coarse high carrier hc hch hncarrier hfreq
  obtain ⟨anchor, hanchor, hanchorWin⟩ := hret
  have hanchorLo : center - 1 / 32 ≤ anchor := hanchor.1
  have hanchorHi : anchor < center + 1 / 32 := hanchor.2
  have hgap (coord : ℝ) (hcoord : coord ∈ rightWindow) (pos : ℝ)
      (hpos : pos ∈ Icc (-2 : ℝ) 2) : 1 / 2 ≤ coord - (center + (1 / 16) * pos) := by
    linarith [hpos.2, (hsep hanchorWin hcoord).1]
  have hgapUpper (coord : ℝ) (hcoord : coord ∈ rightWindow) (abscissa : ℝ)
      (habscissa : abscissa ∈ Ico (center - 1 / 32) (center + 1 / 32)) :
      |coord - abscissa| ≤ max upper 0 + 1 := by
    have hlo : center - 1 / 32 ≤ abscissa := habscissa.1
    have hhi : abscissa < center + 1 / 32 := habscissa.2
    exact abs_le.mpr ⟨by linarith [(hsep hanchorWin hcoord).1, le_max_right upper 0],
      by linarith [(hsep hanchorWin hcoord).2, le_max_left upper 0]⟩
  have hcell : Function.support spectrum ⊆ Prod.fst ⁻¹' Ico (center - 1 / 32) (center + 1 / 32) :=
    fun _ hp ↦ (hsuppL hp).1
  have hseries := integrable_and_hasSum_shearCarrierDoubleDifference hwindow hsupp hwindowOne
    hsmooth hcompact hc carrier center hspec hspecInt hcell hright hrightInt hn hsuppR
    (show 0 ≤ max upper 0 + 1 by positivity) hgap hgapUpper
  refine ⟨fun line ↦ (hseries line).1, ?_⟩
  let left := verticalFourierInv spectrum
  have hleft := measurable_verticalFourierInv hspec
  have hleftLp : MemLp left 2 volume :=
    memLp_verticalFourierInv_of_ae_integrable hspecLp hspecInt.prod_right_ae
  have hleftSupp : Function.support left ⊆ Prod.fst ⁻¹' leftWindow :=
    support_verticalFourierInv_subset (fun _ hp ↦ (hsuppL hp).2)
  let input (index : ℤ) := shearCarrierSeriesInput center index left
  let weighted (index : ℤ) (point : ℝ × ℝ) := (point.1 : ℂ) * input index point
  let leftChar (index : ℤ) (coord : ℝ) : ℂ :=
    fourier index (shearCellRescale center coord : AddCircle ((2 : ℝ) - (-2)))
  have hcharMeas (index : ℤ) : Measurable (leftChar index) :=
    ((fourier index).continuous.comp (AddCircle.continuous_mk' _)).measurable.comp
      (show Measurable (shearCellRescale center) by unfold shearCellRescale; fun_prop)
  have hcharNorm (index : ℤ) (coord : ℝ) : ‖leftChar index coord‖ = 1 := by
    dsimp only [leftChar]
    rw [fourier_apply, Circle.norm_coe]
  let weight (index : ℤ) (coord : ℝ) : ℂ :=
    (Icc (-upper) upper).indicator (fun coord : ℝ ↦ (coord : ℂ) * leftChar index coord) coord
  have hwMeas (index : ℤ) : Measurable (weight index) :=
    (Complex.continuous_ofReal.measurable.mul (hcharMeas index)).indicator measurableSet_Icc
  have hwNorm (index : ℤ) (coord : ℝ) : ‖weight index coord‖ ≤ radius := by
    by_cases hcoord : coord ∈ Icc (-upper) upper
    · dsimp only [weight]
      rw [indicator_of_mem hcoord, norm_mul, hcharNorm, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      exact (abs_le.mpr hcoord).trans (le_max_left _ _)
    · simp [weight, indicator_of_notMem hcoord]
  have hwEq (index : ℤ) : weighted index = fun point ↦ weight index point.1 * left point := by
    funext point
    by_cases hcoord : point.1 ∈ Icc (-upper) upper
    · simp only [weighted, input, weight, indicator_of_mem hcoord, shearCarrierSeriesInput,
        leftChar, mul_assoc]
    · have hz : left point = 0 := Function.notMem_support.mp
        (fun hp ↦ hcoord (hleftBounds (hleftSupp hp)))
      simp [weighted, input, shearCarrierSeriesInput, hz]
  have hiM (index : ℤ) : Measurable (input index) :=
    measurable_shearCarrierSeriesInput center index hleft
  have hwM (index : ℤ) : Measurable (weighted index) := by
    rw [hwEq]
    exact ((hwMeas index).comp measurable_fst).mul hleft
  have hiLp (index : ℤ) : MemLp (input index) 2 volume :=
    hleftLp.congr_norm (hiM index).aestronglyMeasurable
      (ae_of_all _ fun point ↦ (norm_shearCarrierSeriesInput center index left point).symm)
  have hwLe (index : ℤ) : eLpNorm (weighted index) 2 volume ≤
      (radius : ℝ≥0∞) * eLpNorm left 2 volume := by
    rw [hwEq]
    exact eLpNorm_mul_fst_le hleft (hwMeas index) fun point ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hwNorm index point.1) (norm_nonneg _)
  have hwLp (index : ℤ) : MemLp (weighted index) 2 volume :=
    ⟨(hwM index).aestronglyMeasurable,
      (hwLe index).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hleftLp.eLpNorm_lt_top)⟩
  have hiNorm (index : ℤ) : eLpNorm (input index) 2 volume = eLpNorm left 2 volume :=
    eLpNorm_congr_norm_ae (ae_of_all _ (norm_shearCarrierSeriesInput center index left))
  have hiBand (index : ℤ) : VerticallyBandLimited (input index) high :=
    verticallyBandLimited_mul_fst_of_integrable_spectrum (weight := leftChar index)
      hspec hspecInt hspecLp hfreq
      (hcharMeas index) (bound := 1) fun point ↦ by rw [norm_mul, hcharNorm, NNReal.coe_one]
  have hwBand (index : ℤ) : VerticallyBandLimited (weighted index) high := by
    rw [hwEq]
    exact verticallyBandLimited_mul_fst_of_integrable_spectrum hspec hspecInt hspecLp hfreq
      (hwMeas index) fun point ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hwNorm index point.1) (norm_nonneg _)
  have hiSupp (index : ℤ) : HorizontallySupported (input index) leftWindow :=
    ae_of_all _ fun point hp ↦ by
      have hz := Function.notMem_support.mp (fun hpt ↦ hp (hleftSupp hpt))
      simp [input, shearCarrierSeriesInput, hz]
  have hwSupp (index : ℤ) : HorizontallySupported (weighted index) leftWindow := by
    filter_upwards [hiSupp index] with point hp hout
    simp [weighted, hp hout]
  let coeff (index : ℤ) (shift : ℝ) (pair : ℝ × (ℝ × ℝ)) :=
    verticalFrequencyEnvelopeCoefficient window cutoff coarse carrier pair.1 center
      (1 / 16) shift (pair.2.2 + pair.2.1 * pair.1) right index
  have hm (index : ℤ) (shift : ℝ) : Measurable (coeff index shift) := by
    have hm' := (measurable_verticalFrequencyEnvelopeCoefficient hwindow.continuous.measurable
      hsmooth.continuous hright coarse carrier center (1 / 16) shift index).comp
      (show Measurable (fun pair : ℝ × (ℝ × ℝ) ↦ (pair.1, pair.2.2 + pair.2.1 * pair.1)) by
        fun_prop)
    exact hm'
  have hz (index : ℤ) (shift coord : ℝ) (hcoord : coord ∉ rightWindow) (line : ℝ × ℝ) :
      coeff index shift (coord, line) = 0 :=
    norm_verticalFrequencyEnvelopeCoefficient_eq_zero_of_not_mem hsuppR hcoord _
  let complexRight : ℝ × ℝ → ℂ := fun point ↦ right point
  let lines := {line | shearProjection complexRight line = 0}
  let decay (index : ℤ) := (1 : ℝ) / (1 + |(index : ℝ)|) ^ 2
  let size := ENNReal.ofReal (high ^ (-1 / 2 : ℝ)) * eLpNorm left 2 volume *
    (verticalEnergy 1 1 complexRight).rpow (1 / 2)
  let term (index : ℤ) (line : ℝ × ℝ) := ∫ coord : ℝ,
    (𝐞 (carrier * (line.2 + line.1 * coord)) : ℂ) *
      (coeff index 1 (coord, line) * ((coord : ℂ) *
        modulatedShearProjection coord carrier (input index) line -
        modulatedShearProjection coord carrier (weighted index) line) -
       coeff index 0 (coord, line) * ((coord : ℂ) *
        modulatedShearProjection coord 0 (input index) line -
        modulatedShearProjection coord 0 (weighted index) line))
  have htMeas (index : ℤ) : Measurable (term index) := by
    have hmag : Measurable (fun pair : ℝ × (ℝ × ℝ) ↦
        (𝐞 (carrier * (pair.2.2 + pair.2.1 * pair.1)) : ℂ)) :=
      (continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp
        (show Measurable (fun pair : ℝ × (ℝ × ℝ) ↦
          carrier * (pair.2.2 + pair.2.1 * pair.1)) by fun_prop)
    have hcoord : Measurable (fun pair : ℝ × (ℝ × ℝ) ↦ (pair.1 : ℂ)) := by fun_prop
    have hmeas := (hmag.mul (((hm index 1).mul
      ((hcoord.mul (measurable_modulatedShearProjection_pair (hiM index) carrier)).sub
        (measurable_modulatedShearProjection_pair (hwM index) carrier))).sub
      ((hm index 0).mul
        ((hcoord.mul (measurable_modulatedShearProjection_pair (hiM index) 0)).sub
          (measurable_modulatedShearProjection_pair (hwM index) 0))))).stronglyMeasurable
    exact hmeas.integral_prod_left'.measurable
  have hdecay (index : ℤ) : 0 ≤ decay index := by positivity
  have hpiece (index : ℤ) (shift : ℝ) (hshift : shift ∈ Icc (0 : ℝ) 1)
      {frequency : ℝ} (hfrequency : |frequency| ≤ 3 * high) {u : ℝ × ℝ → ℂ}
      (hu : Measurable u) (huSupp : HorizontallySupported u leftWindow) (huLp : MemLp u 2 volume)
      (huBand : VerticallyBandLimited u high) (factor : ℝ≥0∞) :
      (∫⁻ line in lines, ∫⁻ coord in rightWindow,
        ‖modulatedShearProjection coord frequency u line‖ₑ *
          (factor * ‖coeff index shift (coord, line)‖ₑ)) ≤
        w46 * (factor * (ENNReal.ofReal w5 * ENNReal.ofReal (decay index))) *
          ENNReal.ofReal (high ^ (-1 / 2 : ℝ)) * eLpNorm u 2 volume *
          (verticalEnergy 1 1 complexRight).rpow (1 / 2) := by
    refine hestimate hrightWin hleftBounds hrightBounds hsep hu huSupp huLp (hc.trans hch)
      hfrequency huBand hright hrightInt hrightLp hn
      (factor * (ENNReal.ofReal w5 * ENNReal.ofReal (decay index)))
      (coefficient := fun pair ↦ factor * ‖coeff index shift pair‖ₑ)
      (measurable_const.mul (hm index shift).enorm) ?_
    filter_upwards [hrightInt.prod_right_ae, ae_ae_of_ae_prod hn] with coord hint hnonneg
    intro hcoord line
    calc
      factor * ‖coeff index shift (coord, line)‖ₑ ≤
          factor * (ENNReal.ofReal (w5 * decay index) *
            ‖verticalSmoothing coarseProjectionKernel complexRight
              (coord, line.2 + line.1 * coord)‖ₑ) := ?_
      _ = _ := by simp only [ENNReal.ofReal_mul hw5, mul_assoc, complexRight]
    apply mul_le_mul_right
    have h := hcoeff coarse carrier coord center (1 / 16) shift (line.2 + line.1 * coord) right
      index hc (by norm_num) le_rfl (hgap coord hcoord) hshift hint hnonneg
    rw [← norm_verticalSmoothing_coarseProjectionKernel_ofReal hnonneg] at h
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg hw5 (hdecay index))]
    apply ENNReal.ofReal_le_ofReal
    simpa only [coeff, decay, div_eq_mul_inv, one_mul, mul_assoc, mul_comm, mul_left_comm] using h
  have hterm (index : ℤ) : (∫⁻ line in lines, ‖term index line‖ₑ) ≤
      (4 * w46 * (radius : ℝ≥0∞) * ENNReal.ofReal w5 * size) *
        ENNReal.ofReal (decay index) := by
    have hcoord : ENNReal.ofReal upper = (radius : ℝ≥0∞) := rfl
    have hpieceI (shift frequency : ℝ) (hshift : shift ∈ Icc (0 : ℝ) 1)
        (hfrequency : |frequency| ≤ 3 * high) :
        (∫⁻ line in lines, ∫⁻ coord in rightWindow,
          ‖modulatedShearProjection coord frequency (input index) line‖ₑ *
            (ENNReal.ofReal upper * ‖coeff index shift (coord, line)‖ₑ)) ≤
          w46 * (radius : ℝ≥0∞) * ENNReal.ofReal w5 * size * ENNReal.ofReal (decay index) := by
      refine (hpiece index shift hshift hfrequency (hiM index) (hiSupp index) (hiLp index)
        (hiBand index) _).trans_eq ?_
      rw [hiNorm, hcoord]
      unfold size
      ac_rfl
    have hpieceW (shift frequency : ℝ) (hshift : shift ∈ Icc (0 : ℝ) 1)
        (hfrequency : |frequency| ≤ 3 * high) :
        (∫⁻ line in lines, ∫⁻ coord in rightWindow,
          ‖modulatedShearProjection coord frequency (weighted index) line‖ₑ *
            (1 * ‖coeff index shift (coord, line)‖ₑ)) ≤
          w46 * (radius : ℝ≥0∞) * ENNReal.ofReal w5 * size * ENNReal.ofReal (decay index) := by
      refine (hpiece index shift hshift hfrequency (hwM index) (hwSupp index) (hwLp index)
        (hwBand index) 1).trans ?_
      refine (mul_le_mul_left (mul_le_mul_right (hwLe index) _) _).trans_eq ?_
      unfold size
      simp only [one_mul]
      ac_rfl
    have hfzero : |(0 : ℝ)| ≤ 3 * high := by
      rw [abs_zero]
      linarith
    refine (enorm_integral_gapSplit_le hrightWin (hm index) (hz index) (hiM index) (hwM index)
      hrightBounds carrier).trans ?_
    refine (add_le_add (add_le_add (hpieceI 1 carrier (by norm_num) hncarrier)
      (hpieceW 1 carrier (by norm_num) hncarrier))
      (add_le_add (hpieceI 0 0 (by norm_num) hfzero)
        (hpieceW 0 0 (by norm_num) hfzero))).trans_eq ?_
    ring
  have hsum : (∫⁻ line in lines, ‖∫ coords, shearCarrierDoubleDifferenceIntegrand cutoff coarse
        carrier left right line coords‖ₑ) ≤ ∑' index, ∫⁻ line in lines, ‖term index line‖ₑ := by
    rw [← lintegral_tsum fun index ↦ (htMeas index).enorm.aemeasurable]
    apply lintegral_mono
    intro line
    change ‖∫ coords, shearCarrierDoubleDifferenceIntegrand cutoff coarse carrier
      left right line coords‖ₑ ≤ _
    have hs : HasSum (fun index ↦ term index line)
        (∫ coords, shearCarrierDoubleDifferenceIntegrand cutoff coarse carrier
          left right line coords) := (hseries line).2
    rw [← hs.tsum_eq]
    exact enorm_tsum_le_tsum_enorm
  refine hsum.trans ((ENNReal.tsum_le_tsum hterm).trans ?_)
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hdecay
    summable_one_div_one_add_abs_sq]
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal tsum_one_div_one_add_abs_sq_le) _).trans_eq ?_
  unfold bound size
  rw [ENNReal.ofReal_ofNat]
  ring

private theorem verticalFourierInv_indicator_preimage_fst (spectrum : ℝ × ℝ → ℂ)
    (window : Set ℝ) (coord ord : ℝ) :
    verticalFourierInv ((Prod.fst ⁻¹' window).indicator spectrum) (coord, ord) =
      window.indicator (fun pos ↦ verticalFourierInv spectrum (pos, ord)) coord := by
  classical
  by_cases hm : coord ∈ window <;> simp [verticalFourierInv_eq_integral, Set.indicator, hm]

private theorem measurable_verticalFrequencyCutoff {cutoff : ℝ → ℝ} (hc : Continuous cutoff)
    (radius : ℝ) {input : ℝ × ℝ → ℂ} (hi : Measurable input) :
    Measurable (verticalFrequencyCutoff cutoff radius input) :=
  measurable_verticalFourierInv
    ((Complex.continuous_ofReal.measurable.comp (hc.measurable.comp
      (measurable_snd.div_const radius))).mul (measurable_verticalFourier hi))

private theorem setLIntegral_enorm_congr_ae {left right : ℝ × ℝ → ℂ}
    (heq : left =ᵐ[volume] right) (lines : Set (ℝ × ℝ)) :
    (∫⁻ line in lines, ‖left line‖ₑ) = ∫⁻ line in lines, ‖right line‖ₑ := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := lines) heq] with line hline
  rw [hline]

private theorem verticalFrequencyCutoff_congr_ae (cutoff : ℝ → ℝ) (coarse : ℝ)
    {left right : ℝ × ℝ → ℂ} (heq : left =ᵐ[volume] right) :
    verticalFrequencyCutoff cutoff coarse left =ᵐ[volume]
      verticalFrequencyCutoff cutoff coarse right := by
  have hs := ae_ae_of_ae_prod heq
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).ae hs]
    with point hp
  unfold verticalFrequencyCutoff
  have hspectrum : (fun freq : ℝ ↦ (cutoff (freq / coarse) : ℂ) *
      verticalFourier left (point.1, freq)) = (fun freq : ℝ ↦ (cutoff (freq / coarse) : ℂ) *
      verticalFourier right (point.1, freq)) :=
    funext fun freq ↦ congrArg _ (Real.fourier_congr_ae hp freq)
  rw [hspectrum]

private theorem measurePreserving_horizontalTranslation (origin : ℝ) :
    MeasurePreserving (fun point : ℝ × ℝ ↦ (origin + point.1, point.2)) volume volume := by
  refine ⟨by fun_prop, ?_⟩
  simpa [add_comm origin] using Measure.map_volume_prod_affine one_pos one_pos origin
    (measurable_const (a := (0 : ℝ)) (α := ℝ))

private theorem VerticallyBandLimited.comp_horizontalTranslation {input : ℝ × ℝ → ℂ}
    {high : ℝ} (hband : VerticallyBandLimited input high) (origin : ℝ) :
    VerticallyBandLimited (fun point ↦ input (origin + point.1, point.2)) high := by
  obtain ⟨spectrum, hspec, hrel, hfreq⟩ := hband
  let trans := measurePreserving_horizontalTranslation origin
  refine ⟨fun point ↦ spectrum (origin + point.1, point.2), hspec.comp_measurePreserving trans,
    ?_, trans.quasiMeasurePreserving.ae hfreq⟩
  exact (measurePreserving_add_left (volume : Measure ℝ) origin).quasiMeasurePreserving.ae hrel

private theorem exists_lintegral_cutoff_symmetric_le (upper : ℝ) {cutoff : ℝ → ℝ}
    (hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cutoff)
    (hcutoff : Function.support cutoff ⊆ Icc (-2) 2)
    (hone : EqOn cutoff (fun _ ↦ 1) (Icc (-1) 1)) :
    ∃ bound : ℝ≥0∞, bound < ∞ ∧
      ∀ {leftWindow rightWindow : Set ℝ}, MeasurableSet leftWindow → MeasurableSet rightWindow →
        leftWindow ⊆ Icc (-upper) upper → rightWindow ⊆ Icc (-upper) upper →
        IsSeparated leftWindow rightWindow 1 upper →
        ∀ {left : ℝ × ℝ → ℂ} {right : ℝ × ℝ → ℝ},
          HorizontallySupported left leftWindow →
          Function.support right ⊆ Prod.fst ⁻¹' rightWindow →
          MemLp left 2 volume → Measurable right → Integrable right → MemLp right 2 volume →
          (∀ᵐ point : ℝ × ℝ ∂volume, 0 ≤ right point) →
          ∀ {high coarse : ℝ}, 1 ≤ coarse → coarse ≤ high → VerticallyBandLimited left high →
            let complexRight : ℝ × ℝ → ℂ := fun point ↦ right point
            (∫⁻ line in {line | shearProjection complexRight line = 0},
              ‖shearProjectionDoubleDifference 1 left
                (verticalFrequencyCutoff cutoff coarse complexRight) line‖ₑ) ≤
              bound * ENNReal.ofReal (coarse * high ^ (-1 / 2 : ℝ)) * eLpNorm left 2 volume *
                (verticalEnergy 1 1 complexRight).rpow (1 / 2) := by
  classical
  let bump (coord : ℝ) := cutoff (4 / 3 * coord)
  have hbump : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bump :=
    hsmooth.comp (contDiff_const.mul contDiff_id)
  have hbumpClosed : tsupport bump ⊆ Icc (-(3 / 2 : ℝ)) (3 / 2) := by
    apply closure_minimal _ isClosed_Icc
    intro coord hcoord
    have hm : 4 / 3 * coord ∈ Icc (-2 : ℝ) 2 := hcutoff hcoord
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hbumpSupp : tsupport bump ⊆ Ioo (-2 : ℝ) 2 := by
    intro coord hcoord
    have hm := hbumpClosed hcoord
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hbumpOne : EqOn bump (fun _ ↦ 1) (Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    intro coord hcoord
    exact hone (show 4 / 3 * coord ∈ Icc (-1 : ℝ) 1 from
      ⟨by linarith [hcoord.1], by linarith [hcoord.2]⟩)
  have hcpt : HasCompactSupport cutoff :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hcutoff isClosed_Icc)
  obtain ⟨cellBound, hcellFin, hestimate⟩ :=
    exists_lintegral_carrier_cell_le upper hbump hbumpSupp hbumpOne hsmooth hcpt
  obtain ⟨indices, hcover⟩ := exists_finset_Ico_cover_of_subset_Icc (radius := upper)
    (by norm_num : (0 : ℝ) < 1 / 16)
  let bound : ℝ≥0∞ := indices.card * (7 * cellBound)
  refine ⟨bound, ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
    (ENNReal.mul_lt_top (by norm_num) hcellFin), ?_⟩
  intro leftWindow rightWindow hleftWin hrightWin hleftSub hrightSub hsep left right
    hleftSupp hrightSupp hleftLp hright hrightInt hrightLp hn high coarse hc hch hband
  have hbounded := Bornology.IsBounded.subset (isCompact_Icc (a := -upper) (b := upper)).isBounded
    hleftSub
  obtain ⟨spectrum, hs, hsInt, hsLp, hrel, hsupport, heq⟩ :=
    hband.exists_measurable_spectrum hleftLp.aestronglyMeasurable hleftWin hbounded hleftSupp
  let complexRight : ℝ × ℝ → ℂ := fun point ↦ right point
  let lines := {line | shearProjection complexRight line = 0}
  let low := verticalFrequencyCutoff cutoff coarse complexRight
  let cell (index : ℤ) := shearCell (shearCellCenter 0 index)
  let retained := indices.filter fun index ↦ (cell index ∩ leftWindow).Nonempty
  let cells := ⋃ index ∈ retained, cell index
  have hleftCover : leftWindow ⊆ cells := subset_iUnion_shearCell_filter
    (by simpa only [zero_sub, zero_add] using hleftSub)
    (by simpa only [shearCell_shearCellCenter] using hcover 0)
  let localSpec (index : ℤ) := ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' cell index).indicator spectrum
  have hcellMeas (index : ℤ) : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' cell index) :=
    measurable_fst measurableSet_Ico
  have hlocalSupp (index : ℤ) : Function.support (localSpec index) ⊆
      Prod.fst ⁻¹' (cell index ∩ leftWindow) := by
    intro point hp
    have hmem : point ∈ Prod.fst ⁻¹' cell index := support_indicator_subset hp
    have hp' : point ∈ Function.support spectrum := by
      simpa only [localSpec, Function.mem_support, indicator_of_mem hmem] using hp
    exact ⟨hmem, (hsupport hp').1⟩
  have hfreq (index : ℤ) : ∀ᵐ point : ℝ × ℝ ∂volume,
      |point.2| ∉ Icc (high / 2) (2 * high) → localSpec index point = 0 :=
    ae_of_all _ fun point hp ↦ indicator_apply_eq_zero.2
      (fun _ ↦ Function.notMem_support.mp (fun hsupp ↦ hp (hsupport hsupp).2))
  let carriers := Finset.Icc (-⌊2 * coarse + 1⌋) ⌊2 * coarse + 1⌋
  let term (index carrier : ℤ) (line : ℝ × ℝ) := ∫ coords,
    shearCarrierDoubleDifferenceIntegrand cutoff coarse carrier
      (verticalFourierInv (localSpec index)) right line coords
  have hbound (index : ℤ) (hi : index ∈ retained) (carrier : ℤ) (hnc : carrier ∈ carriers) :=
    hestimate hrightWin hleftSub hrightSub hsep (Finset.mem_filter.mp hi).2
      (hs.indicator (hcellMeas index)) (hsInt.indicator (hcellMeas index))
      (hsLp.indicator (hcellMeas index)) (hlocalSupp index) hright hrightInt hrightLp hrightSupp
      hn hc hch ((abs_cast_le_three_mul_of_mem_Icc_floor hc hnc).trans (by gcongr)) (hfreq index)
  have hterm (index carrier : ℤ) : Measurable (term index carrier) := by
    have hphase : Measurable (fun point : ℝ × ℝ ↦ (𝐞 ((carrier : ℝ) * point.2) : ℂ)) :=
      (continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp (by fun_prop)
    exact measurable_shearProjectionDoubleDifference 1
      (measurable_verticalFourierInv (hs.indicator (hcellMeas index)))
      (hphase.mul (measurable_verticalFrequencyEnvelope hsmooth.continuous _ _
        (Complex.continuous_ofReal.measurable.comp hright)))
  have hleftSum (coord ord : ℝ) : verticalFourierInv spectrum (coord, ord) =
      ∑ index ∈ retained, verticalFourierInv (localSpec index) (coord, ord) := by
    simp only [localSpec, verticalFourierInv_indicator_preimage_fst]
    by_cases hm : coord ∈ cells
    · obtain ⟨index, hi, hcoord⟩ := mem_iUnion₂.mp hm
      rw [Finset.sum_eq_single_of_mem index hi, indicator_of_mem hcoord]
      intro other _ hne
      rw [indicator_of_notMem (fun hother ↦
        Set.disjoint_left.mp (pairwise_disjoint_shearCell 0 hne) hother hcoord)]
    · have hzero : verticalFourierInv spectrum (coord, ord) = 0 :=
        Function.notMem_support.mp (fun hp ↦ hm (hleftCover
          (support_verticalFourierInv_subset (fun _ hpt ↦ (hsupport hpt).1) hp)))
      simp only [hzero, indicator_apply, ite_self, Finset.sum_const_zero]
  have hsum (line : ℝ × ℝ) : shearProjectionDoubleDifference 1 (verticalFourierInv spectrum)
      low line = ∑ index ∈ retained, ∑ carrier ∈ carriers, term index carrier line := by
    have hInt (index : ℤ) (hi : index ∈ retained) : Integrable (fun coords : ℝ × ℝ ↦
        let gap := coords.2 - coords.1
        let ordL := line.2 + line.1 * coords.1
        let ordR := line.2 + line.1 * coords.2
        (gap : ℂ) * (verticalFourierInv (localSpec index) (coords.1, ordL - 1 / gap) -
          verticalFourierInv (localSpec index) (coords.1, ordL)) *
          (low (coords.2, ordR - 1 / gap) - low (coords.2, ordR))) := by
      have hsections := ae_verticalFrequencyCutoff_eq_sum_envelope hsmooth.continuous hcutoff
        (zero_lt_one.trans_le hc) (Complex.ofRealCLM.integrable_comp hrightInt)
      refine (integrable_finsetSum carriers fun carrier hnc ↦ (hbound index hi carrier hnc).1
        line).congr ?_
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae
        hsections] with coords hcoords
      simp only [Complex.ofRealCLM_apply] at hcoords
      dsimp only [low]
      rw [hcoords, hcoords, ← Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [shearCarrierDoubleDifferenceIntegrand, Circle.smul_def, smul_eq_mul, carriers,
        localSpec]
    calc
      _ = ∑ index ∈ retained, shearProjectionDoubleDifference 1
          (verticalFourierInv (localSpec index)) low line := by
        unfold shearProjectionDoubleDifference
        rw [← integral_finsetSum retained hInt]
        congr 1
        funext coords
        dsimp only
        rw [hleftSum, hleftSum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      _ = _ := Finset.sum_congr rfl fun index hi ↦
        shearProjectionDoubleDifference_cutoff_eq_sum_carrier hsmooth.continuous hcutoff
          (zero_lt_one.trans_le hc) _ hrightInt line
          fun carrier hnc ↦ (hbound index hi carrier hnc).1 line
  have hrep := shearProjectionDoubleDifference_congr_ae 1 (right := low) heq EventuallyEq.rfl
  change (∫⁻ line in lines, ‖shearProjectionDoubleDifference 1 left low line‖ₑ) ≤ _
  rw [setLIntegral_enorm_congr_ae hrep lines]
  calc
    _ ≤ ∫⁻ line in lines, ∑ index ∈ retained, ∑ carrier ∈ carriers, ‖term index carrier line‖ₑ :=
      lintegral_mono fun line ↦ by
        rw [hsum]
        exact (enorm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ enorm_sum_le _ _)
    _ = ∑ index ∈ retained, ∑ carrier ∈ carriers, ∫⁻ line in lines, ‖term index carrier line‖ₑ := by
      rw [lintegral_finsetSum retained fun index _ ↦
        Finset.measurable_fun_sum _ fun carrier _ ↦ (hterm index carrier).enorm]
      exact Finset.sum_congr rfl fun index _ ↦
        lintegral_finsetSum carriers fun carrier _ ↦ (hterm index carrier).enorm
    _ ≤ _ := by
      let size := ENNReal.ofReal (high ^ (-1 / 2 : ℝ)) * eLpNorm left 2 volume *
        (verticalEnergy 1 1 complexRight).rpow (1 / 2)
      have hlocal (index : ℤ) : eLpNorm (verticalFourierInv (localSpec index)) 2 volume ≤
          eLpNorm left 2 volume := by
        rw [← (hasVerticalSpectrum_verticalFourierInv (hsLp.indicator (hcellMeas index))
          (hsInt.indicator (hcellMeas index))).eLpNorm_eq
            (measurable_verticalFourierInv (hs.indicator (hcellMeas index))).aestronglyMeasurable
            (hs.indicator (hcellMeas index)).aestronglyMeasurable]
        exact (eLpNorm_indicator_le (p := 2) (μ := volume)
          (s := (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' cell index) spectrum).trans_eq
          (hrel.eLpNorm_eq hleftLp.aestronglyMeasurable hs.aestronglyMeasurable)
      calc
        _ ≤ ∑ _ ∈ retained, ∑ _ ∈ carriers, cellBound * size := by
          apply Finset.sum_le_sum
          intro index hi
          apply Finset.sum_le_sum
          intro carrier hnc
          exact (hbound index hi carrier hnc).2.trans
            (by simpa only [size, complexRight, mul_assoc] using
              (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right (hlocal index)
                (ENNReal.ofReal (high ^ (-1 / 2 : ℝ))))
                ((verticalEnergy 1 1 complexRight).rpow (1 / 2))) cellBound))
        _ ≤ (indices.card : ℝ≥0∞) * (ENNReal.ofReal (7 * coarse) * (cellBound * size)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul'
          · exact_mod_cast (Finset.card_filter_le _ _ : retained.card ≤ indices.card)
          · apply mul_le_mul_left
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (card_Icc_floor_two_mul_add_one_le hc)
        _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 7), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_mul (zero_le_one.trans hc)]
          unfold bound size complexRight
          ring

theorem lintegral_norm_shearProjectionDoubleDifference_cutoff_le_of_shearProjection_eq_zero
    (upper : ℝ) (cutoff : ℝ → ℝ) (hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cutoff)
    (hcutoff : Function.support cutoff ⊆ Icc (-2) 2)
    (hone : Set.EqOn cutoff (fun _ ↦ 1) (Icc (-1) 1)) :
    ∃ constant : ℝ≥0∞, constant < ∞ ∧
      ∀ {leftWindow rightWindow : Set ℝ},
        Bornology.IsBounded leftWindow → Bornology.IsBounded rightWindow →
        IsSeparated leftWindow rightWindow 1 upper →
        ∀ {left : ℝ × ℝ → ℂ} {right : ℝ × ℝ → ℝ},
          HorizontallySupported left leftWindow →
          HorizontallySupported (fun point ↦ (right point : ℂ)) rightWindow →
          MemLp left 2 volume → MemLp right 1 volume → MemLp right 2 volume →
          (∀ᵐ point : ℝ × ℝ ∂volume, 0 ≤ right point) →
          ∀ {high coarse : ℝ}, 1 ≤ coarse → coarse ≤ high → VerticallyBandLimited left high →
            let complexRight : ℝ × ℝ → ℂ := fun point ↦ right point
            (∫⁻ line in {line | shearProjection complexRight line = 0},
              ‖shearProjectionDoubleDifference 1 left
                (verticalFrequencyCutoff cutoff coarse complexRight) line‖ₑ) ≤
              constant * ENNReal.ofReal (coarse * high ^ (-1 / 2 : ℝ)) *
                eLpNorm left 2 volume * (verticalEnergy 1 1 complexRight).rpow (1 / 2) := by
  classical
  obtain ⟨bound, hb, hestimate⟩ := exists_lintegral_cutoff_symmetric_le upper hsmooth hcutoff hone
  refine ⟨bound, hb, ?_⟩
  intro leftWindow rightWindow _ _ hsep left right hleftSupp hrightSupp hleftLp hrightOne
    hrightLp hn high coarse hc hch hband
  let complexRight : ℝ × ℝ → ℂ := fun point ↦ right point
  let low := verticalFrequencyCutoff cutoff coarse complexRight
  let lines := {line | shearProjection complexRight line = 0}
  change (∫⁻ line in lines, ‖shearProjectionDoubleDifference 1 left low line‖ₑ) ≤ _
  by_cases hl : leftWindow.Nonempty
  swap
  · have hz : left =ᵐ[volume] 0 :=
      Eventually.mono hleftSupp fun point hp ↦ hp fun hm ↦ hl ⟨_, hm⟩
    have heq := shearProjectionDoubleDifference_congr_ae 1 (right := low) hz EventuallyEq.rfl
    rw [setLIntegral_enorm_congr_ae heq lines]
    simp [shearProjectionDoubleDifference]
  by_cases hr : rightWindow.Nonempty
  swap
  · have hz : complexRight =ᵐ[volume] 0 :=
      Eventually.mono hrightSupp fun point hp ↦ hp fun hm ↦ hr ⟨_, hm⟩
    have heq := shearProjectionDoubleDifference_congr_ae 1 (left := left) EventuallyEq.rfl
      (verticalFrequencyCutoff_congr_ae cutoff coarse hz)
    rw [setLIntegral_enorm_congr_ae heq lines]
    simp [shearProjectionDoubleDifference, verticalFrequencyCutoff, verticalFourier,
      Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  obtain ⟨origin, horigin⟩ := hl
  obtain ⟨opposite, hopp⟩ := hr
  let leftClosed := closure leftWindow
  let rightClosed := closure rightWindow
  let windowL := (origin + ·) ⁻¹' leftClosed
  let windowR := (origin + ·) ⁻¹' rightClosed
  have hsepClosed := hsep.closure
  have hsep' : IsSeparated windowL windowR 1 upper := by
    intro abscissa coord hx hz
    have hh := hsepClosed hx hz
    change 1 ≤ (origin + coord) - (origin + abscissa) ∧
      (origin + coord) - (origin + abscissa) ≤ upper at hh
    simpa only [add_sub_add_left_eq_sub] using hh
  have hrightSub : windowR ⊆ Icc (-upper) upper := by
    intro coord hz
    have hh := hsepClosed (subset_closure horigin) hz
    change 1 ≤ origin + coord - origin ∧ origin + coord - origin ≤ upper at hh
    exact ⟨by linarith [hh.1, hh.2], by linarith [hh.2]⟩
  have hleftSub : windowL ⊆ Icc (-upper) upper := by
    intro coord hx
    have hh := hsepClosed hx (subset_closure hopp)
    obtain ⟨hlo, hhi⟩ := hsep horigin hopp
    change 1 ≤ opposite - (origin + coord) ∧ opposite - (origin + coord) ≤ upper at hh
    exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have hleftClosed : MeasurableSet leftClosed := isClosed_closure.measurableSet
  have hrightClosed : MeasurableSet rightClosed := isClosed_closure.measurableSet
  have hleftWin : MeasurableSet windowL := (measurable_const.add measurable_id) hleftClosed
  have hrightWin : MeasurableSet windowR := (measurable_const.add measurable_id) hrightClosed
  let leftRep := hleftLp.aemeasurable.mk left
  let rightRep := (Prod.fst ⁻¹' rightClosed).indicator (hrightLp.aemeasurable.mk right)
  have hleftRep : Measurable leftRep := hleftLp.aemeasurable.measurable_mk
  have hrightRep : Measurable rightRep := hrightLp.aemeasurable.measurable_mk.indicator
    (measurable_fst hrightClosed)
  have hlEq : left =ᵐ[volume] leftRep := hleftLp.aemeasurable.ae_eq_mk
  have hrEq : right =ᵐ[volume] rightRep := by
    filter_upwards [hrightSupp, hrightLp.aemeasurable.ae_eq_mk] with point hp heq
    by_cases hmem : point ∈ Prod.fst ⁻¹' rightClosed
    · simpa only [rightRep, indicator_of_mem hmem] using heq
    · dsimp only [rightRep]
      rw [indicator_of_notMem hmem]
      exact Complex.ofReal_eq_zero.mp (hp fun hout ↦ hmem (subset_closure hout))
  let complexRep : ℝ × ℝ → ℂ := fun point ↦ rightRep point
  have hcomplexRep : Measurable complexRep := Complex.continuous_ofReal.measurable.comp hrightRep
  have hcEq : complexRight =ᵐ[volume] complexRep := hrEq.fun_comp Complex.ofReal
  have hlines : lines =ᵐ[volume] {line | shearProjection complexRep line = 0} := by
    filter_upwards [shearProjection_congr_ae hcEq] with line heq
    change (shearProjection complexRight line = 0) = (shearProjection complexRep line = 0)
    rw [heq]
  have hlowEq := verticalFrequencyCutoff_congr_ae cutoff coarse hcEq
  have hdouble := shearProjectionDoubleDifference_congr_ae 1 hlEq hlowEq
  rw [setLIntegral_enorm_congr_ae hdouble lines, Measure.restrict_congr_set hlines,
    eLpNorm_congr_ae hlEq]
  change _ ≤ bound * ENNReal.ofReal (coarse * high ^ (-1 / 2 : ℝ)) *
    eLpNorm leftRep 2 volume * (verticalEnergy 1 1 complexRight).rpow (1 / 2)
  rw [verticalEnergy_congr_ae 1 1 hcEq]
  have hlowMeas := measurable_verticalFrequencyCutoff hsmooth.continuous coarse hcomplexRep
  rw [setLIntegral_enorm_shearProjectionDoubleDifference_rescale_of_shearProjection_eq_zero
    origin hleftRep hlowMeas hcomplexRep]
  let translation (point : ℝ × ℝ) := (origin + point.1, point.2)
  have htrans : MeasurePreserving translation volume volume :=
    measurePreserving_horizontalTranslation origin
  let left' := leftRep ∘ translation
  let right' := rightRep ∘ translation
  have hleft' : HorizontallySupported left' windowL := by
    have hrep : HorizontallySupported leftRep leftClosed := by
      filter_upwards [hlEq, hleftSupp] with point heq hp hout
      exact heq.symm.trans (hp fun hm ↦ hout (subset_closure hm))
    exact htrans.quasiMeasurePreserving.ae hrep
  have hright' : Function.support right' ⊆ Prod.fst ⁻¹' windowR := by
    intro point hp
    change translation point ∈ Prod.fst ⁻¹' rightClosed
    exact support_indicator_subset (show translation point ∈ Function.support rightRep from hp)
  have hbandRep : VerticallyBandLimited leftRep high := by
    obtain ⟨spec, hsp, hrel, hfreq⟩ := hband
    exact ⟨spec, hsp, hrel.congr_ae hlEq EventuallyEq.rfl, hfreq⟩
  have hnegRep : ∀ᵐ point ∂(volume : Measure (ℝ × ℝ)), 0 ≤ rightRep point := by
    filter_upwards [hrEq, hn] with point hq hp
    exact hq ▸ hp
  have hneg' : ∀ᵐ point ∂(volume : Measure (ℝ × ℝ)), 0 ≤ right' point :=
    htrans.quasiMeasurePreserving.ae hnegRep
  have hleftLp' := (hleftLp.ae_eq hlEq).comp_measurePreserving htrans
  have hrightOne' := (hrightOne.ae_eq hrEq).comp_measurePreserving htrans
  have hrightLp' := (hrightLp.ae_eq hrEq).comp_measurePreserving htrans
  have h := hestimate hleftWin hrightWin hleftSub hrightSub hsep' hleft' hright'
    hleftLp' (hrightRep.comp htrans.measurable) (memLp_one_iff_integrable.mp hrightOne')
      hrightLp' hneg' hc hch (hbandRep.comp_horizontalTranslation origin)
  have hrightOneRep : MemLp complexRep 1 volume := by
    exact memLp_one_iff_integrable.mpr (Complex.ofRealCLM.integrable_comp
      (memLp_one_iff_integrable.mp (hrightOne.ae_eq hrEq)))
  have hrescale (input : ℝ × ℝ → ℂ) : verticalRescale origin 1 1 input =
      input ∘ translation := by
    funext point
    change input (origin + 1 * point.1, (1 / 1) * point.2) = _
    simp only [one_mul, div_self one_ne_zero, Function.comp_apply, translation]
  have henergy : verticalEnergy 1 1 (fun point ↦ (right' point : ℂ)) =
      verticalEnergy 1 1 complexRep := by
    change verticalEnergy 1 1 (complexRep ∘ translation) = _
    simpa only [hrescale, inv_one, ENNReal.ofReal_one, one_mul] using
      verticalEnergy_rescale one_pos one_pos origin complexRep hrightOneRep
  have hlNorm : eLpNorm left' 2 volume = eLpNorm leftRep 2 volume :=
    eLpNorm_comp_measurePreserving hleftRep.aestronglyMeasurable htrans
  dsimp only at h
  rw [hlNorm, henergy] at h
  rw [hrescale, hrescale, hrescale]
  exact h

end Erdos352
