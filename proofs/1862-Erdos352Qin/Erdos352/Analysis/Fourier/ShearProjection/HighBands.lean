/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.ShearProjection.Defs
public import Erdos352.Analysis.Fourier.VerticalBand
public import Erdos352.Analysis.Integration.DyadicIntervals
public import Mathlib.Topology.Order.Bornology

import Erdos352.Analysis.Fourier.ShearProjection.AngularCutoffs
import Erdos352.Analysis.Fourier.ShearProjection.AngularKernelLocalization
import Erdos352.Analysis.Fourier.ShearProjection.AngularLocalization
import Erdos352.Analysis.Fourier.ShearProjection.BandEstimate
import Erdos352.Analysis.Fourier.ShearProjection.BilinearKernel
import Erdos352.Analysis.Fourier.ShearProjection.FrequencyCoordinates
import Erdos352.Analysis.Fourier.ShearProjection.KernelFourier
import Erdos352.Analysis.Fourier.ShearProjection.KernelIdentification
import Erdos352.Analysis.Fourier.ShearProjection.PhasedKernelDecay
import Erdos352.Analysis.Fourier.ShearProjection.SpectrumNorm
import Erdos352.Analysis.Fourier.ShearProjection.SquarePartition
import Erdos352.Analysis.Fourier.ShearProjection.WindowReduction
import Erdos352.Analysis.GeometricMeasure.PlaneCoordinates
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Ring

public section

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff ENNReal

namespace Erdos352

private abbrev Plane := ℝ × ℝ

private noncomputable def kernelIntegral (kernel : Plane × Plane → ℂ)
    (left right : Plane → ℂ) (line : Plane) : ℂ :=
  ∫ displacement, kernel displacement * left (line - displacement.1) *
    right (line - displacement.2)

private theorem integrable_kernel_integrand {kernel : Plane × Plane → ℂ}
    (hkernel : MemLp kernel 2 volume) {left right : Plane → ℂ}
    (hleft : MemLp left 2 volume) (hright : MemLp right 2 volume) (line : Plane) :
    Integrable (fun displacement : Plane × Plane ↦ kernel displacement *
      left (line - displacement.1) * right (line - displacement.2)) := by
  have hsub := measurePreserving_plane_sub_left line
  have hls := hleft.comp_measurePreserving hsub
  have hrs := hright.comp_measurePreserving hsub
  have hprod : MemLp (fun shift : Plane × Plane ↦
      left (line - shift.1) * right (line - shift.2)) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm]
    · simp_rw [norm_mul, mul_pow]
      exact ((memLp_two_iff_integrable_sq_norm hls.aestronglyMeasurable).mp hls).mul_prod
        ((memLp_two_iff_integrable_sq_norm hrs.aestronglyMeasurable).mp hrs)
    · exact (hls.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst).mul
        (hrs.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_snd)
  exact (hkernel.integrable_mul hprod).congr (ae_of_all _ fun _ ↦ (mul_assoc _ _ _).symm)

private theorem kernelIntegral_congr {kernel : Plane × Plane → ℂ}
    {left right left' right' : Plane → ℂ} (hleft : left =ᵐ[volume] left')
    (hright : right =ᵐ[volume] right') (line : Plane) :
    kernelIntegral kernel left right line = kernelIntegral kernel left' right' line := by
  have hsub := (measurePreserving_plane_sub_left line).quasiMeasurePreserving
  apply integral_congr_ae
  filter_upwards [quasiMeasurePreserving_fst.ae (hsub.ae hleft),
    quasiMeasurePreserving_snd.ae (hsub.ae hright)] with shift hl hr
  exact congrArg₂ (· * ·) (congrArg (kernel shift * ·) hl) hr

private theorem enorm_kernelIntegral_sub_indicator_le {kernel : Plane × Plane → ℂ}
    (hkernel : MemLp kernel 2 volume) {left right : Plane → ℂ}
    (hleft : MemLp left 2 volume) (hright : MemLp right 2 volume)
    {leftRegion rightRegion : Set Plane} (hleftRegion : MeasurableSet leftRegion)
    (hrightRegion : MeasurableSet rightRegion) {tail : Set (Plane × Plane)} (line : Plane)
    (hnear : ∀ shift ∉ tail, line - shift.1 ∈ leftRegion ∧ line - shift.2 ∈ rightRegion) :
    ‖kernelIntegral kernel left right line - kernelIntegral kernel
        (leftRegion.indicator left) (rightRegion.indicator right) line‖ₑ ≤
      ∫⁻ shift : Plane × Plane, tail.indicator (fun point ↦ ‖kernel point‖ₑ) shift *
        (‖left (line - shift.1)‖ₑ * ‖right (line - shift.2)‖ₑ) := by
  rw [kernelIntegral, kernelIntegral, ← integral_sub
    (integrable_kernel_integrand hkernel hleft hright line)
    (integrable_kernel_integrand hkernel (hleft.indicator hleftRegion)
      (hright.indicator hrightRegion) line)]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun shift ↦ ?_)
  by_cases hshift : shift ∈ tail
  · rw [indicator_of_mem hshift]
    by_cases hl : line - shift.1 ∈ leftRegion <;> by_cases hr : line - shift.2 ∈ rightRegion <;>
      simp [hl, hr, enorm_mul, mul_assoc]
  · obtain ⟨hl, hr⟩ := hnear shift hshift
    simp [hl, hr, hshift]

private theorem lintegral_kernelMajorant_le {kernel : Plane × Plane → ℂ}
    (hkernel : Measurable kernel) {left right : Plane → ℂ} (hleft : MemLp left 2 volume)
    (hright : MemLp right 2 volume) {tail : Set (Plane × Plane)} (htail : MeasurableSet tail) :
    (∫⁻ line : Plane, ∫⁻ shift : Plane × Plane,
      tail.indicator (fun point ↦ ‖kernel point‖ₑ) shift *
        (‖left (line - shift.1)‖ₑ * ‖right (line - shift.2)‖ₑ)) ≤
      (∫⁻ shift in tail, ‖kernel shift‖ₑ) * eLpNorm left 2 volume * eLpNorm right 2 volume := by
  let left' := hleft.aestronglyMeasurable.mk left
  let right' := hright.aestronglyMeasurable.mk right
  have hl : left =ᵐ[volume] left' := hleft.aestronglyMeasurable.ae_eq_mk
  have hr : right =ᵐ[volume] right' := hright.aestronglyMeasurable.ae_eq_mk
  rw [eLpNorm_congr_ae hl, eLpNorm_congr_ae hr, ← lintegral_indicator htail]
  refine (le_of_eq (lintegral_congr fun line ↦ ?_)).trans
    (lintegral_lintegral_mul_enorm_sub_le (hkernel.enorm.indicator htail)
      hleft.aestronglyMeasurable.measurable_mk hright.aestronglyMeasurable.measurable_mk)
  have hsub := (measurePreserving_plane_sub_left line).quasiMeasurePreserving
  apply lintegral_congr_ae
  filter_upwards [quasiMeasurePreserving_fst.ae (hsub.ae hl),
    quasiMeasurePreserving_snd.ae (hsub.ae hr)] with shift hfirst hsecond
  change left (line - shift.1) = left' (line - shift.1) at hfirst
  change right (line - shift.2) = right' (line - shift.2) at hsecond
  rw [hfirst, hsecond]

private theorem aestronglyMeasurable_kernelIntegral {kernel : Plane × Plane → ℂ}
    (hkernel : Measurable kernel) {left right : Plane → ℂ}
    (hleft : MemLp left 2 volume) (hright : MemLp right 2 volume) :
    AEStronglyMeasurable (kernelIntegral kernel left right) volume := by
  let first := hleft.aestronglyMeasurable
  let second := hright.aestronglyMeasurable
  refine AEStronglyMeasurable.congr ?_ (ae_of_all _ fun line ↦
    (kernelIntegral_congr first.ae_eq_mk second.ae_eq_mk line).symm)
  have hfirst := first.measurable_mk
  have hsecond := second.measurable_mk
  have hm : Measurable (fun pair : Plane × (Plane × Plane) ↦
      kernel pair.2 * first.mk left (pair.1 - pair.2.1) *
        second.mk right (pair.1 - pair.2.2)) := by fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

private theorem measurable_phasedShearKernel (phase : Fin 3) (first second : Plane → ℂ)
    (hsymbol : Measurable (phasedShearSymbol phase first second)) :
    Measurable (phasedShearKernel phase first second) := by
  have hm : Measurable (fun pair : (Plane × Plane) × (Plane × Plane) ↦
      phasedShearSymbol phase first second pair.2 *
        (inverseShearPhase pair.1.1 pair.2.1 * inverseShearPhase pair.1.2 pair.2.2)) := by
    unfold inverseShearPhase
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem sum_mul_le_of_sum_sq_le {ι : Type*} (indices : Finset ι)
    {first second : ι → ℝ≥0∞} {boundFirst boundSecond : ℝ≥0∞}
    (hfirst : ∑ index ∈ indices, first index ^ 2 ≤ boundFirst)
    (hsecond : ∑ index ∈ indices, second index ^ 2 ≤ boundSecond) :
    ∑ index ∈ indices, first index * second index ≤
      boundFirst ^ (1 / 2 : ℝ) * boundSecond ^ (1 / 2 : ℝ) := by
  have h := ENNReal.inner_le_Lp_mul_Lq indices first second Real.HolderConjugate.two_two
  simp only [ENNReal.rpow_two] at h
  exact h.trans (mul_le_mul' (ENNReal.rpow_le_rpow hfirst (by norm_num))
    (ENNReal.rpow_le_rpow hsecond (by norm_num)))

private theorem lintegral_kernelIntegral_localized_le {original : Plane → ℂ}
    {localOutput : (ℤ × ℤ) → Plane → ℂ} {error : Plane → ℝ≥0∞}
    (hlocalMeas : ∀ grid, AEStronglyMeasurable (localOutput grid) volume)
    (hpoint : ∀ grid, ∀ line ∈ unitSquare grid,
      ‖original line - localOutput grid line‖ₑ ≤ error line)
    {mainBound errorBound : ℝ≥0∞}
    (hmain : ∀ grid : Finset (ℤ × ℤ),
      ∑ cell ∈ grid, (∫⁻ line in unitSquare cell, ‖localOutput cell line‖ₑ) ≤ mainBound)
    (herror : (∫⁻ line, error line) ≤ errorBound) :
    (∫⁻ line, ‖original line‖ₑ) ≤ mainBound + errorBound := by
  rw [← setLIntegral_univ, ← iUnion_unitSquare,
    lintegral_iUnion measurableSet_unitSquare pairwiseDisjoint_unitSquare]
  refine ENNReal.summable.tsum_le_of_sum_le fun grid ↦ ?_
  calc
    _ ≤ ∑ cell ∈ grid, ((∫⁻ line in unitSquare cell, ‖localOutput cell line‖ₑ) +
        (∫⁻ line in unitSquare cell, error line)) := by
      apply Finset.sum_le_sum
      intro cell _
      rw [← lintegral_add_left' (((hlocalMeas cell).mono_measure
        Measure.restrict_le_self).enorm) error]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_unitSquare cell)] with line hline
      calc
        ‖original line‖ₑ = ‖localOutput cell line + (original line - localOutput cell line)‖ₑ :=
          congrArg enorm (add_sub_cancel _ _).symm
        _ ≤ _ := (enorm_add_le _ _).trans (add_le_add_right (hpoint cell line hline) _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      refine add_le_add (hmain _) ((ENNReal.sum_le_tsum _).trans ?_)
      rw [← lintegral_iUnion measurableSet_unitSquare pairwiseDisjoint_unitSquare,
        iUnion_unitSquare, setLIntegral_univ]
      exact herror

private theorem sub_mem_shearedGridStrip {radius tail scale anchor : ℝ}
    (hscale : 1 ≤ scale) (habsorb : tail + (1 + |anchor|) ≤ radius)
    {grid : ℤ × ℤ} {line shift : Plane} (hline : line ∈ unitSquare grid)
    (hshift : ‖shearDisplacement scale anchor shift‖ ≤ tail) :
    line - shift ∈ shearedGridStrip anchor scale radius grid := by
  have hl : |line.1 - grid.1| ≤ 1 := abs_le.mpr
    ⟨by linarith [hline.1.1], by linarith [hline.1.2]⟩
  have hr : |line.2 - grid.2| ≤ 1 := abs_le.mpr
    ⟨by linarith [hline.2.1], by linarith [hline.2.2]⟩
  have hm := le_trans (le_max_left _ _) hshift
  have hb := le_trans (le_max_right _ _) hshift
  change ‖shift.1 / scale‖ ≤ tail at hm
  change ‖shift.2 + anchor * shift.1‖ ≤ tail at hb
  have hpos := zero_lt_one.trans_le hscale
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hm
  rw [Real.norm_eq_abs] at hb
  change |line.1 - shift.1 - grid.1| ≤ radius * scale ∧
    |line.2 - shift.2 - grid.2 + anchor * (line.1 - shift.1 - grid.1)| ≤ radius
  constructor
  · rw [show line.1 - shift.1 - grid.1 = (line.1 - grid.1) - shift.1 by ring]
    refine (abs_sub _ _).trans (add_le_add hl hm) |>.trans ?_
    have hgap : 1 ≤ radius - tail := by linarith [abs_nonneg anchor]
    nlinarith [mul_le_mul_of_nonneg_right hgap hpos.le]
  · rw [show line.2 - shift.2 - grid.2 + anchor * (line.1 - shift.1 - grid.1) =
        (line.2 - grid.2 + anchor * (line.1 - grid.1)) - (shift.2 + anchor * shift.1) by ring]
    exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) hb).trans (by
      rw [abs_mul]
      linarith [mul_le_mul_of_nonneg_left hl (abs_nonneg anchor)]))

private theorem exists_output_phasedShearKernel_le
    {phase : Fin 3} {first second : Plane → ℂ} {factor : ℝ≥0∞} (hfactor : factor < ⊤)
    (hcompact : HasCompactSupport (phasedShearSymbol phase first second))
    (hsmooth : ContDiff ℝ ∞ (phasedShearSymbol phase first second))
    (hbound : ∀ {left right : Plane → ℂ}, MemLp left 2 volume → MemLp right 2 volume →
      eLpNorm (phasedShearConvolution phase first second left right) 2 volume ≤
        factor * eLpNorm left 2 volume * eLpNorm right 2 volume)
    {left right : Plane → ℂ} (hleft : MemLp left 2 volume) (hright : MemLp right 2 volume) :
    ∃ output : Plane → ℂ, MemLp output 2 volume ∧
      output =ᵐ[volume] kernelIntegral (phasedShearKernel phase first second) left right ∧
      eLpNorm output 2 volume ≤ factor * eLpNorm left 2 volume * eLpNorm right 2 volume := by
  obtain ⟨leftSpectrum, hl⟩ := exists_hasPlanarSpectrum hleft
  obtain ⟨rightSpectrum, hr⟩ := exists_hasPlanarSpectrum hright
  let density := phasedShearConvolution phase first second leftSpectrum rightSpectrum
  have hmemLeft := hl.memLp_spectrum
  have hmemRight := hr.memLp_spectrum
  have hmeas : AEStronglyMeasurable density volume :=
    aestronglyMeasurable_phasedShearConvolution hsmooth.continuous.aestronglyMeasurable
      hmemLeft.aestronglyMeasurable hmemRight.aestronglyMeasurable
  have hmem : MemLp density 2 volume := ⟨hmeas, (hbound hmemLeft hmemRight).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hfactor hmemLeft.eLpNorm_lt_top)
      hmemRight.eLpNorm_lt_top)⟩
  obtain ⟨output, houtput, hspec⟩ := exists_hasPlanarSpectrum_of_memLp hmem
  refine ⟨output, houtput, HasPlanarSpectrum.ae_eq_phasedShearKernel phase hcompact hsmooth
    hl hr hspec, ?_⟩
  rw [hspec.eLpNorm_eq, hl.eLpNorm_eq, hr.eLpNorm_eq]
  exact hbound hmemLeft hmemRight

private theorem sum_local_products_le {first second : (ℤ × ℤ) → Plane → ℂ}
    {left right : Plane → ℂ} {leftBound rightBound : ℝ≥0∞}
    (hfirst : ∀ grid : Finset (ℤ × ℤ), ∑ cell ∈ grid, eLpNorm (first cell) 2 volume ^ 2 ≤
      leftBound * eLpNorm left 2 volume ^ 2)
    (hsecond : ∀ grid : Finset (ℤ × ℤ), ∑ cell ∈ grid, eLpNorm (second cell) 2 volume ^ 2 ≤
      rightBound * eLpNorm right 2 volume ^ 2)
    (grid : Finset (ℤ × ℤ)) :
    (∑ cell ∈ grid, eLpNorm (first cell) 2 volume * eLpNorm (second cell) 2 volume) ≤
      leftBound ^ (1 / 2 : ℝ) * rightBound ^ (1 / 2 : ℝ) *
        eLpNorm left 2 volume * eLpNorm right 2 volume := by
  refine (sum_mul_le_of_sum_sq_le grid (hfirst grid) (hsecond grid)).trans_eq ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat]
  norm_num
  ac_rfl

private theorem lintegral_phasedShearKernel_isotropic_le
    {phase : Fin 3} {first second left right : Plane → ℂ}
    (hcompact : HasCompactSupport (phasedShearSymbol phase first second))
    (hsmooth : ContDiff ℝ ∞ (phasedShearSymbol phase first second))
    (hleft : MemLp left 2 volume) (hright : MemLp right 2 volume)
    {radius : ℝ} (hradius : 1 ≤ radius) {factor errorBound : ℝ≥0∞} (hfactor : factor < ⊤)
    (hbound : ∀ {left right : Plane → ℂ}, MemLp left 2 volume → MemLp right 2 volume →
      eLpNorm (phasedShearConvolution phase first second left right) 2 volume ≤
        factor * eLpNorm left 2 volume * eLpNorm right 2 volume)
    (htail : (∫⁻ shift in {shift : Plane × Plane | radius < ‖shift.1‖ ∨ radius < ‖shift.2‖},
      ‖phasedShearKernel phase first second shift‖ₑ) ≤ errorBound) :
    (∫⁻ line, ‖kernelIntegral (phasedShearKernel phase first second) left right line‖ₑ) ≤
      (factor * ENNReal.ofReal ((2 * (radius + 1) + 1) ^ 2) + errorBound) *
        eLpNorm left 2 volume * eLpNorm right 2 volume := by
  let kernel := phasedShearKernel phase first second
  let enlargement := shearedGridStrip 0 1 (radius + 1)
  let tail : Set (Plane × Plane) := {shift | radius < ‖shift.1‖ ∨ radius < ‖shift.2‖}
  have htailMeas : MeasurableSet tail := (measurableSet_lt measurable_const
    (continuous_norm.comp continuous_fst).measurable).union
    (measurableSet_lt measurable_const (continuous_norm.comp continuous_snd).measurable)
  have hkernel := measurable_phasedShearKernel phase first second hsmooth.continuous.measurable
  have hkernelLp := memLp_phasedShearKernel phase first second
    (integrable_phasedShearKernel_and_inversion phase first second hcompact hsmooth).1
  have hset (cell : ℤ × ℤ) : MeasurableSet (enlargement cell) :=
    (isClosed_shearedGridStrip _ _ _ _).measurableSet
  let firstLocal (cell : ℤ × ℤ) := (enlargement cell).indicator left
  let secondLocal (cell : ℤ × ℤ) := (enlargement cell).indicator right
  have hfirst cell : MemLp (firstLocal cell) 2 volume := hleft.indicator (hset cell)
  have hsecond cell : MemLp (secondLocal cell) 2 volume := hright.indicator (hset cell)
  let overlap := ENNReal.ofReal ((2 * (radius + 1) + 1) ^ 2)
  rw [add_mul, add_mul]
  refine lintegral_kernelIntegral_localized_le
    (fun cell ↦ aestronglyMeasurable_kernelIntegral hkernel (hfirst cell) (hsecond cell))
    (fun cell line hline ↦ enorm_kernelIntegral_sub_indicator_le hkernelLp hleft hright
      (hset cell) (hset cell) (tail := tail) line ?_) ?_ ?_
  · intro shift hshift
    simp only [tail, mem_ofPred_eq, not_or, not_lt] at hshift
    have hnorm (point : Plane) : shearDisplacement 1 0 point = point := by
      simp [shearDisplacement]
    have habsorb : radius + (1 + |(0 : ℝ)|) ≤ radius + 1 := by simp
    exact ⟨sub_mem_shearedGridStrip le_rfl habsorb hline (by simpa only [hnorm] using hshift.1),
      sub_mem_shearedGridStrip le_rfl habsorb hline (by simpa only [hnorm] using hshift.2)⟩
  · intro grid
    have hcell (cell : ℤ × ℤ) :
        (∫⁻ line in unitSquare cell, ‖kernelIntegral kernel (firstLocal cell)
          (secondLocal cell) line‖ₑ) ≤ factor * eLpNorm (firstLocal cell) 2 volume *
            eLpNorm (secondLocal cell) 2 volume := by
      obtain ⟨output, houtput, heq, hnorm⟩ := exists_output_phasedShearKernel_le hfactor
        hcompact hsmooth hbound (hfirst cell) (hsecond cell)
      rw [lintegral_congr_ae (ae_restrict_of_ae (heq.symm.mono fun _ h ↦
        congrArg (fun value : ℂ ↦ ‖value‖ₑ) h))]
      exact (lintegral_unitSquare_le_eLpNorm output houtput.aestronglyMeasurable cell).trans hnorm
    have hsquares {input : Plane → ℂ} (hinput : MemLp input 2 volume)
        (cells : Finset (ℤ × ℤ)) :
        (∑ cell ∈ cells, eLpNorm ((enlargement cell).indicator input) 2 volume ^ 2) ≤
          overlap * eLpNorm input 2 volume ^ 2 := by
      simpa only [mul_one] using sum_eLpNorm_indicator_shearedGridStrip_sq_le
        hinput.aestronglyMeasurable 0 le_rfl (by linarith) cells
    have hsum := sum_local_products_le (hsquares hleft) (hsquares hright) grid
    have hoverlap : overlap ^ (1 / 2 : ℝ) * overlap ^ (1 / 2 : ℝ) = overlap := by
      rw [← pow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num
    rw [hoverlap] at hsum
    refine (Finset.sum_le_sum fun cell _ ↦ hcell cell).trans ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_right (by simpa only [mul_assoc] using hsum) factor
  · exact (lintegral_kernelMajorant_le hkernel hleft hright htailMeas).trans (by gcongr)

private theorem phased_kernelIntegral_eq_sum {phase : Fin 3} {first second : Plane → ℂ}
    {indices : Finset ℤ} {cutoff piece density : ℤ → Plane → ℂ}
    {left right leftSpectrum rightSpectrum : Plane → ℂ}
    (hleft : HasPlanarSpectrum left leftSpectrum) (hright : HasPlanarSpectrum right rightSpectrum)
    (hpiece : ∀ index ∈ indices, HasPlanarSpectrum (piece index) (density index))
    (hcompact : HasCompactSupport (phasedShearSymbol phase first second))
    (hsmooth : ContDiff ℝ ∞ (phasedShearSymbol phase first second))
    (hcutoff : ∀ index ∈ indices,
      HasCompactSupport (phasedShearSymbol phase first (cutoff index)) ∧
        ContDiff ℝ ∞ (phasedShearSymbol phase first (cutoff index)))
    (hsum : (fun point ↦ second point * rightSpectrum point) =ᵐ[volume]
      fun point ↦ ∑ index ∈ indices, cutoff index point * density index point) (line : Plane) :
    kernelIntegral (phasedShearKernel phase first second) left right line =
      ∑ index ∈ indices, kernelIntegral (phasedShearKernel phase first (cutoff index))
        left (piece index) line := by
  let integrand (cut : Plane → ℂ) (freq : Plane → ℂ) (pair : Plane × Plane) :=
    phasedShearSymbol phase first cut pair * ((leftSpectrum pair.1 * freq pair.2) *
      (inverseShearPhase line pair.1 * inverseShearPhase line pair.2))
  have hpart index hi := HasPlanarSpectrum.integral_phasedShearSymbol_eq_kernel phase first
    (cutoff index) line (hcutoff index hi).1 (hcutoff index hi).2 hleft (hpiece index hi)
  calc
    _ = ∫ pair, integrand second rightSpectrum pair :=
      (HasPlanarSpectrum.integral_phasedShearSymbol_eq_kernel phase first second line
        hcompact hsmooth hleft hright).2.symm
    _ = ∫ pair, ∑ index ∈ indices, integrand (cutoff index) (density index) pair := by
      apply integral_congr_ae
      filter_upwards [quasiMeasurePreserving_snd.ae hsum] with pair hpair
      let common := phasedShearSymbol phase first 1 pair * leftSpectrum pair.1 *
        (inverseShearPhase line pair.1 * inverseShearPhase line pair.2)
      have heq (cut freq : Plane → ℂ) :
          integrand cut freq pair = common * (cut pair.2 * freq pair.2) := by
        simp only [integrand, common, phasedShearSymbol, Pi.one_apply]
        ring
      simp only [heq, ← Finset.mul_sum]
      exact congrArg (common * ·) hpair
    _ = ∑ index ∈ indices, ∫ pair, integrand (cutoff index) (density index) pair :=
      integral_finsetSum _ fun index hi ↦ (hpart index hi).1
    _ = _ := Finset.sum_congr rfl fun index hi ↦ (hpart index hi).2

private theorem aemeasurable_kernelMajorant {kernel : Plane × Plane → ℂ}
    (hkernel : Measurable kernel) {left right : Plane → ℂ} (hleft : MemLp left 2 volume)
    (hright : MemLp right 2 volume) {tail : Set (Plane × Plane)} (htail : MeasurableSet tail) :
    AEMeasurable (fun line : Plane ↦ ∫⁻ shift : Plane × Plane,
      tail.indicator (fun point ↦ ‖kernel point‖ₑ) shift *
        (‖left (line - shift.1)‖ₑ * ‖right (line - shift.2)‖ₑ)) volume := by
  let weight := tail.indicator fun point ↦ ‖kernel point‖ₑ
  have hw := hkernel.enorm.indicator htail
  let first := hleft.aestronglyMeasurable
  let second := hright.aestronglyMeasurable
  have hhfirst := first.measurable_mk
  have hhsecond := second.measurable_mk
  have hm : Measurable (fun pair : Plane × (Plane × Plane) ↦
      weight pair.2 * (‖first.mk left (pair.1 - pair.2.1)‖ₑ *
        ‖second.mk right (pair.1 - pair.2.2)‖ₑ)) := by fun_prop
  refine (hm.lintegral_prod_right' (ν := volume)).aemeasurable.congr (ae_of_all _ fun line ↦ ?_)
  have hsub := (measurePreserving_plane_sub_left line).quasiMeasurePreserving
  apply lintegral_congr_ae
  filter_upwards [quasiMeasurePreserving_fst.ae (hsub.ae first.ae_eq_mk),
    quasiMeasurePreserving_snd.ae (hsub.ae second.ae_eq_mk)] with shift hl hr
  change left (line - shift.1) = first.mk left (line - shift.1) at hl
  change right (line - shift.2) = second.mk right (line - shift.2) at hr
  rw [← hl, ← hr]

private theorem enorm_sum_sub_le {indices : Finset ℤ} {first second : ℤ → ℂ}
    {error : ℤ → ℝ≥0∞} (herror : ∀ index ∈ indices,
      ‖first index - second index‖ₑ ≤ error index) :
    ‖(∑ index ∈ indices, first index) - (∑ index ∈ indices, second index)‖ₑ ≤
      ∑ index ∈ indices, error index := by
  rw [← Finset.sum_sub_distrib]
  exact (enorm_sum_le _ _).trans (Finset.sum_le_sum herror)

private theorem le_sq_rpow_half {value bound : ℝ≥0∞} (hvalue : value ^ 2 ≤ bound) :
    value ≤ bound ^ (1 / 2 : ℝ) := by
  have h := ENNReal.rpow_le_rpow hvalue (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rwa [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] at h

private theorem sq_mul_rpow_half (bound norm : ℝ≥0∞) :
    (bound * norm ^ 2) ^ (1 / 2 : ℝ) = bound ^ (1 / 2 : ℝ) * norm := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]

private theorem angular_scale_le {high low : ℝ} (hlow : 1 ≤ low) (hcube : high ≤ low ^ 3) :
    high / low ≤ low ^ 2 := by
  rw [div_le_iff₀ (zero_lt_one.trans_le hlow)]
  simpa only [← pow_succ] using hcube

private theorem abs_angular_center_le {center upper : ℝ}
    (hcenter : center ∈ Icc (-2) (max upper 1 + 2)) : |center| ≤ max upper 1 + 2 :=
  abs_le.mpr ⟨by linarith [hcenter.1, le_max_right upper 1], hcenter.2⟩

private theorem exists_lintegral_phasedShearKernel_angular_le (upper : ℝ)
    {leftAngular rightAngular vertical bump : ℝ → ℝ}
    (hleft : ContDiff ℝ ∞ leftAngular) (hright : ContDiff ℝ ∞ rightAngular)
    (hvertical : ContDiff ℝ ∞ vertical)
    (hleftSupport : tsupport leftAngular ⊆ Icc (-upper - 1 / 4) (-3 / 4))
    (hrightSupport : tsupport rightAngular ⊆ Icc (-1 / 4) (upper - 3 / 4))
    (hverticalSupport : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4})
    (hbump : ContDiff ℝ ∞ bump) (hone : EqOn bump 1 (Icc (-1) 1))
    (hbumpSupport : tsupport bump ⊆ Icc (-2) 2) :
    ∃ mainBound errorBound : ℝ≥0∞, mainBound < ⊤ ∧ errorBound < ⊤ ∧
      ∀ {high low : ℝ}, 1 ≤ low → low ≤ high → high ≤ low ^ 3 → 64 < high / low →
        ∀ phase : Fin 3, phase ≠ 2 → ∀ {left right : Plane → ℂ},
          MemLp left 2 volume → MemLp right 2 volume →
          (∫⁻ line, ‖kernelIntegral (phasedShearKernel phase
            (shearBandCutoff leftAngular vertical 0 high)
            (shearBandCutoff rightAngular vertical 0 low)) left right line‖ₑ) ≤
            (mainBound * ENNReal.ofReal (low ^ (5 / 6 : ℝ) * (high / low) ^ (1 / 2 : ℝ)) +
              errorBound * ENNReal.ofReal (low ^ (-10 : ℝ))) *
                eLpNorm left 2 volume * eLpNorm right 2 volume := by
  obtain ⟨tailRadius, htailRadius, tailBound, htailBound, htail⟩ :=
    exists_lintegral_enorm_phasedShearKernel_tail_le_of_angular hleft hright hvertical hbump
      hleftSupport hrightSupport hverticalSupport hbumpSupport
  let radius := tailRadius + (1 + (max upper 1 + 2))
  have hradius : 1 ≤ radius := by dsimp [radius]; linarith [le_max_right upper 1]
  obtain ⟨count, outputBound, hcount, houtputBound, hproducer⟩ :=
    exists_angular_localization_lintegral_phasedShearKernel_le upper radius hradius hleft hright
      hvertical hleftSupport hrightSupport hverticalSupport hbump hone hbumpSupport
  let overlap := ENNReal.ofReal ((2 * radius + 1) ^ 2)
  let factor := count ^ (1 / 2 : ℝ)
  have hfactor : factor < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hcount.ne
  refine ⟨outputBound * overlap ^ (1 / 2 : ℝ) * factor, tailBound * count * factor, ?_, ?_, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top houtputBound
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)) hfactor
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top htailBound hcount) hfactor
  intro high low hlow hle hcube hcase phase hphase left right hleftLp hrightLp
  let scale := high / low
  have hlowPos := zero_lt_one.trans_le hlow
  have hhighPos := hlowPos.trans_le hle
  have hscale : 1 ≤ scale := by dsimp [scale]; linarith
  obtain ⟨indices, hcard, hcenter, hmultiplier, hpieces⟩ :=
    hproducer high low hlow hle hcase phase hphase
  obtain ⟨bandRight, rightSpectrum, bandSpectrum, piece, localRight, hrightSpec, _, hbandCutoff,
    hpiece, _, hsumSpectrum, hpieceEnergy, hrightEnergy, hlocal⟩ := hpieces hleftLp hrightLp
  obtain ⟨leftSpectrum, hleftSpec⟩ := exists_hasPlanarSpectrum hleftLp
  let first := shearBandCutoff leftAngular vertical 0 high
  let second := shearBandCutoff rightAngular vertical 0 low
  let angular (index : ℤ) (ratio : ℝ) := rightAngular ratio * bump (scale * ratio - index)
  let cutoff (index : ℤ) := shearBandCutoff (angular index) vertical 0 low
  let kernel := phasedShearKernel phase first second
  let pieceKernel (index : ℤ) := phasedShearKernel phase first (cutoff index)
  let localLeft (cell : ℤ × ℤ) := (shearedGridStrip 0 1 radius cell).indicator left
  let strip (index : ℤ) (cell : ℤ × ℤ) := shearedGridStrip ((index : ℝ) / scale) scale radius cell
  let tail (index : ℤ) : Set (Plane × Plane) := {shift |
    tailRadius < ‖(shift.1, shearDisplacement scale ((index : ℝ) / scale) shift.2)‖}
  have hcut (index : ℤ) (point : Plane) : cutoff index point =
      second point * (bump (scale * (point.1 / point.2) - (index : ℝ)) : ℂ) := by
    simp only [cutoff, second, shearBandCutoff, sub_zero, angular, Complex.ofReal_mul]
    ring
  have hsymbol := hasCompactSupport_contDiff_phasedShearSymbol_of_bandCutoffs (center := 0)
    phase hhighPos hlowPos hleft hright hvertical hleftSupport hrightSupport hverticalSupport
  have hsymbols (index : ℤ) :=
    hasCompactSupport_contDiff_phasedShearSymbol_of_bandCutoffs (center := 0) phase hhighPos hlowPos
      hleft (show ContDiff ℝ ∞ (angular index) by unfold angular; fun_prop) hvertical
      hleftSupport (tsupport_mul_subset_left.trans hrightSupport) hverticalSupport
  have htMeas index : MeasurableSet (tail index) := by
    refine measurableSet_lt measurable_const ?_
    unfold shearDisplacement
    fun_prop
  have hpieceMeas index : Measurable (pieceKernel index) :=
    measurable_phasedShearKernel phase first (cutoff index) (hsymbols index).2.continuous.measurable
  have hpieceLp index : MemLp (pieceKernel index) 2 volume := memLp_phasedShearKernel phase
    first (cutoff index) (integrable_phasedShearKernel_and_inversion phase _ _
      (hsymbols index).1 (hsymbols index).2).1
  have hleftRegion cell := (isClosed_shearedGridStrip 0 1 radius cell).measurableSet
  have hleftLocal cell : MemLp (localLeft cell) 2 volume := hleftLp.indicator (hleftRegion cell)
  have hrightLocal cell : MemLp (localRight cell) 2 volume := by
    obtain ⟨_, _, _, _, _, hspec, _⟩ := hlocal cell
    exact hspec.choose.comp_measurePreserving measurePreserving_planeEquiv
  let majorant (index : ℤ) (line : Plane) := ∫⁻ shift : Plane × Plane,
    (tail index).indicator (fun point ↦ ‖pieceKernel index point‖ₑ) shift *
      (‖left (line - shift.1)‖ₑ * ‖piece index (line - shift.2)‖ₑ)
  have hfirstSum line : kernelIntegral kernel left right line =
      ∑ index ∈ indices, kernelIntegral (pieceKernel index) left (piece index) line := by
    let density (index : ℤ) (point : Plane) :=
      (unitTranslateBump (scale * (point.1 / point.2) - (index : ℝ)) : ℂ) * bandSpectrum point
    apply phased_kernelIntegral_eq_sum hleftSpec hrightSpec (fun index hi ↦ (hpiece index hi).2)
      hsymbol.1 hsymbol.2 (fun index _ ↦ hsymbols index) _ line
    filter_upwards [hsumSpectrum] with point hpoint
    change second point * rightSpectrum point = ∑ index ∈ indices, cutoff index point *
      density index point
    rw [← hbandCutoff point]
    conv_lhs => rw [hpoint, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro index hi
    change second point * density index point = cutoff index point * density index point
    rw [hcut]
    by_cases hz : unitTranslateBump (scale * (point.1 / point.2) - (index : ℝ)) = 0
    · simp [density, hz]
    · have hb : bump (scale * (point.1 / point.2) - (index : ℝ)) = 1 := hmultiplier index hi hz
      simp [hb]
  have hsecondSum cell line : kernelIntegral kernel (localLeft cell) (localRight cell) line =
      ∑ index ∈ indices, kernelIntegral (pieceKernel index) (localLeft cell)
        ((strip index cell).indicator (piece index)) line := by
    obtain ⟨cellSpec, stripSpec, _, hl, hstrip, hrecombined, _⟩ := hlocal cell
    apply phased_kernelIntegral_eq_sum hl hrecombined hstrip hsymbol.1 hsymbol.2
      (fun index _ ↦ hsymbols index) _ line
    filter_upwards with point
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun index _ ↦ by
      change second point * ((bump (scale * (point.1 / point.2) - (index : ℝ)) : ℂ) *
        stripSpec index point) = cutoff index point * stripSpec index point
      rw [hcut, mul_assoc]
  have herror cell line (hline : line ∈ unitSquare cell) :
      ‖kernelIntegral kernel left right line -
        kernelIntegral kernel (localLeft cell) (localRight cell) line‖ₑ ≤
        ∑ index ∈ indices, majorant index line := by
    rw [hfirstSum, hsecondSum]
    apply enorm_sum_sub_le
    intro index hi
    refine enorm_kernelIntegral_sub_indicator_le (hpieceLp index) hleftLp (hpiece index hi).1
      (hleftRegion cell) (isClosed_shearedGridStrip _ _ _ _).measurableSet line
      fun shift hshift ↦ ?_
    have hnear : ‖(shift.1, shearDisplacement scale ((index : ℝ) / scale) shift.2)‖ ≤ tailRadius :=
      le_of_not_gt hshift
    have hnorm (point : Plane) : shearDisplacement 1 0 point = point := by simp [shearDisplacement]
    have hleftAbsorb : tailRadius + (1 + |(0 : ℝ)|) ≤ radius := by
      simp only [radius, abs_zero, add_zero]
      linarith [le_max_right upper 1]
    have hrightAbsorb : tailRadius + (1 + |(index : ℝ) / scale|) ≤ radius := by
      exact add_le_add_right (add_le_add_right (abs_angular_center_le (hcenter index hi)) _) _
    exact ⟨sub_mem_shearedGridStrip le_rfl hleftAbsorb hline
      (by rw [hnorm]; exact (le_max_left _ _).trans hnear),
      sub_mem_shearedGridStrip hscale hrightAbsorb hline ((le_max_right _ _).trans hnear)⟩
  rw [add_mul, add_mul]
  refine lintegral_kernelIntegral_localized_le (fun cell ↦ aestronglyMeasurable_kernelIntegral
    (measurable_phasedShearKernel phase first second hsymbol.2.continuous.measurable)
    (hleftLocal cell) (hrightLocal cell)) herror ?_ ?_
  · intro grid
    have hleftEnergy cells := sum_eLpNorm_indicator_shearedGridStrip_sq_le
      hleftLp.aestronglyMeasurable 0 (scale := 1) le_rfl (zero_le_one.trans hradius) cells
    have hsum := sum_local_products_le (fun cells ↦ by simpa only [mul_one] using hleftEnergy cells)
      hrightEnergy grid
    have hcell cell := (hlocal cell).choose_spec.choose_spec.choose_spec.2.2.2.2.2
    refine (Finset.sum_le_sum fun cell _ ↦ hcell cell).trans ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    refine (mul_le_mul_right (mul_le_mul_right hsum _) _).trans_eq ?_
    have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
    dsimp only [factor, scale, overlap]
    rw [ENNReal.mul_rpow_of_nonneg count _ hhalf,
      ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hscale) hhalf,
      ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans hlow) _)]
    ac_rfl
  · rw [lintegral_finsetSum' _ fun index hi ↦
      aemeasurable_kernelMajorant (hpieceMeas index) hleftLp (hpiece index hi).1 (htMeas index)]
    have hpieceNorm index hi : eLpNorm (piece index) 2 volume ≤ factor * eLpNorm right 2 volume :=
      (le_sq_rpow_half ((Finset.single_le_sum (f := fun index ↦
        eLpNorm (piece index) 2 volume ^ (2 : ℕ)) (fun _ _ ↦ zero_le) hi).trans
          hpieceEnergy)).trans_eq (sq_mul_rpow_half count (eLpNorm right 2 volume))
    have htail' (index : ℤ) (hi : index ∈ indices) :
        (∫⁻ shift in tail index, ‖pieceKernel index shift‖ₑ) ≤
        tailBound * ENNReal.ofReal (low ^ (-12 : ℝ)) := by
      have hid : angular index = fun ratio ↦ rightAngular ratio *
          bump (scale * (ratio - (index : ℝ) / scale)) := by
        funext ratio
        rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le hscale))]
      simpa only [pieceKernel, cutoff, hid] using
        htail hlow hle hcube phase hcase hphase _ (hcenter index hi)
    refine (Finset.sum_le_sum fun index hi ↦
      (lintegral_kernelMajorant_le (hpieceMeas index) hleftLp (hpiece index hi).1
        (htMeas index)).trans (mul_le_mul' (mul_le_mul_left (htail' index hi) _)
          (hpieceNorm index hi))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_left (hcard.trans (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (angular_scale_le hlow hcube)) count)) _).trans_eq ?_
    have hpow : ENNReal.ofReal (low ^ (2 : ℕ)) * ENNReal.ofReal (low ^ (-12 : ℝ)) =
        ENNReal.ofReal (low ^ (-10 : ℝ)) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← Real.rpow_natCast low 2, ← Real.rpow_add hlowPos]
      norm_num
    rw [← hpow]
    dsimp [factor]
    ac_rfl

private theorem memLp_planar_input {input spectrum : Plane → ℂ}
    (hinput : HasPlanarSpectrum input spectrum) : MemLp input 2 volume :=
  hinput.choose.comp_measurePreserving measurePreserving_planeEquiv

private theorem eLpNorm_shearProjection_le_of_verticalBand {input : Plane → ℂ}
    (hinput : MemLp input 2 volume) {window : Set ℝ} (hwindow : Bornology.IsBounded window)
    (hsupport : HorizontallySupported input window) {radius : ℝ} (hradius : 0 < radius)
    (hband : VerticallyBandLimited input radius) :
    eLpNorm (shearProjection input) 2 volume ≤
      ENNReal.ofReal ((2 / radius) ^ (1 / 2 : ℝ)) * eLpNorm input 2 volume := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  exact eLpNorm_shearProjection_le_of_verticallyBandLimited hradius hinput hband hwindow hsupport

private theorem measurable_shearSpectrumInverse {spectrum : Plane → ℂ}
    (hmeas : Measurable spectrum) : Measurable (shearSpectrumInverse spectrum) := by
  have hpair : Measurable (fun pair : Plane × Plane ↦
      inverseShearPhase pair.1 (pair.2.2 * pair.2.1, pair.2.2) * spectrum pair.2) := by
    unfold inverseShearPhase
    fun_prop
  exact hpair.stronglyMeasurable.integral_prod_right'.measurable

private theorem lintegral_enorm_mul_le {left right : Plane → ℂ}
    (hleft : AEStronglyMeasurable left volume) (hright : AEStronglyMeasurable right volume) :
    (∫⁻ line, ‖left line * right line‖ₑ) ≤ eLpNorm left 2 volume * eLpNorm right 2 volume := by
  simp_rw [enorm_mul]
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) ENNReal.ofNat_ne_top]
  norm_num only [ENNReal.toReal_ofNat]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hleft.enorm hright.enorm

private theorem projection_factor_eq {high low : ℝ} (hhigh : 0 < high) (hlow : 0 < low) :
    (2 / high) ^ (1 / 2 : ℝ) * (2 / low) ^ (1 / 2 : ℝ) =
      2 * (low ^ (-1 : ℝ) * (high / low) ^ (-1 / 2 : ℝ)) := by
  have hscale : 0 < high / low := div_pos hhigh hlow
  calc
    _ = ((2 / high) * (2 / low)) ^ (1 / 2 : ℝ) :=
      (Real.mul_rpow (by positivity) (by positivity)).symm
    _ = ((4 : ℝ) * (low ^ 2)⁻¹ * (high / low)⁻¹) ^ (1 / 2 : ℝ) := by
      congr 1
      field_simp
      norm_num
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast_mul hlow.le]
      norm_num [← Real.sqrt_eq_rpow, mul_assoc]

private theorem phased_output_decay {low scale : ℝ} (hlow : 1 ≤ low) (hscale : 1 ≤ scale)
    (phase : Fin 3) (hcase : scale ≤ 64 ∨ phase = 2) :
    (if scale ≤ 64 then low ^ (9 / 10 : ℝ) else
      if phase = 2 then low * min 1 ((low / scale) ^ (-1 / 6 : ℝ)) else low ^ (5 / 6 : ℝ)) *
      (low ^ (-1 : ℝ) * scale ^ (-1 / 2 : ℝ)) ≤ low ^ (-1 / 10 : ℝ) := by
  have hl := zero_lt_one.trans_le hlow
  have hs := zero_lt_one.trans_le hscale
  have hsone : scale ^ (-1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hscale (by norm_num)
  by_cases hn : scale ≤ 64
  · rw [ite_eq_left hn, ← mul_assoc, ← Real.rpow_add hl]
    norm_num
    exact mul_le_of_le_one_right (by positivity) (by simpa only [neg_div] using hsone)
  · rw [ite_eq_right hn, ite_eq_left (hcase.resolve_left hn)]
    calc
      _ ≤ low * (low / scale) ^ (-1 / 6 : ℝ) * (low ^ (-1 : ℝ) * scale ^ (-1 / 2 : ℝ)) := by
        gcongr
        exact min_le_right _ _
      _ = low ^ (-1 / 6 : ℝ) * scale ^ (-1 / 3 : ℝ) := by
        rw [Real.div_rpow hl.le hs.le, div_eq_mul_inv, ← Real.rpow_neg hs.le,
          show (-( -1 / 6) : ℝ) = 1 / 6 by norm_num, Real.rpow_neg_one]
        calc
          _ = (low * low⁻¹) * low ^ (-1 / 6 : ℝ) *
              (scale ^ (1 / 6 : ℝ) * scale ^ (-1 / 2 : ℝ)) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hl.ne', one_mul, ← Real.rpow_add hs]; norm_num
      _ ≤ low ^ (-1 / 6 : ℝ) := mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hscale (by norm_num))
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlow (by norm_num)

private theorem angular_output_decay {low scale : ℝ} (hlow : 1 ≤ low) (hscale : 1 ≤ scale) :
    (low ^ (5 / 6 : ℝ) * scale ^ (1 / 2 : ℝ)) * (low ^ (-1 : ℝ) * scale ^ (-1 / 2 : ℝ)) ≤
      low ^ (-1 / 10 : ℝ) := by
  have hl := zero_lt_one.trans_le hlow
  have hs := zero_lt_one.trans_le hscale
  calc
    _ = (low ^ (5 / 6 : ℝ) * low ^ (-1 : ℝ)) *
        (scale ^ (1 / 2 : ℝ) * scale ^ (-1 / 2 : ℝ)) := by ring
    _ = low ^ (-1 / 6 : ℝ) := by rw [← Real.rpow_add hl, ← Real.rpow_add hs]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlow (by norm_num)

private theorem projection_error_decay {low scale exponent : ℝ} (hlow : 1 ≤ low)
    (hscale : 1 ≤ scale) (hexponent : exponent ≤ 0) :
    low ^ exponent * (low ^ (-1 : ℝ) * scale ^ (-1 / 2 : ℝ)) ≤ low ^ (-1 / 10 : ℝ) := by
  rw [← mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hlow)]
  exact (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hscale (by norm_num))).trans
      (Real.rpow_le_rpow_of_exponent_le hlow (by linarith))

private theorem le_of_projection_decay {high low rate exponent : ℝ}
    (hhigh : 0 < high) (hlow : 0 < low) (hrate : 0 ≤ rate)
    (hdecay : rate * (low ^ (-1 : ℝ) * (high / low) ^ (-1 / 2 : ℝ)) ≤ low ^ exponent)
    {bound first second left right : ℝ≥0∞}
    (hfirst : first ≤ ENNReal.ofReal ((2 / high) ^ (1 / 2 : ℝ)) * left)
    (hsecond : second ≤ ENNReal.ofReal ((2 / low) ^ (1 / 2 : ℝ)) * right) :
    (bound * ENNReal.ofReal rate) * first * second ≤
      (2 * bound) * ENNReal.ofReal (low ^ exponent) * left * right := by
  have hproj : ENNReal.ofReal ((2 / high) ^ (1 / 2 : ℝ)) *
      ENNReal.ofReal ((2 / low) ^ (1 / 2 : ℝ)) =
      2 * ENNReal.ofReal (low ^ (-1 : ℝ) * (high / low) ^ (-1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_mul (by positivity), projection_factor_eq hhigh hlow,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  calc
    _ ≤ (bound * ENNReal.ofReal rate) *
        (ENNReal.ofReal ((2 / high) ^ (1 / 2 : ℝ)) * left) *
        (ENNReal.ofReal ((2 / low) ^ (1 / 2 : ℝ)) * right) := by gcongr
    _ = (2 * bound) * ENNReal.ofReal
          (rate * (low ^ (-1 : ℝ) * (high / low) ^ (-1 / 2 : ℝ))) * left * right := by
      rw [ENNReal.ofReal_mul hrate]
      calc
        _ = bound * ENNReal.ofReal rate *
            (ENNReal.ofReal ((2 / high) ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal ((2 / low) ^ (1 / 2 : ℝ))) * left * right := by ac_rfl
        _ = _ := by rw [hproj]; ac_rfl
    _ ≤ _ := by gcongr

private theorem lintegral_shearSpectrumInverse_unphased_le
    {upper : ℝ} {left right leftSpectrum rightSpectrum : Plane → ℂ}
    (hlMeas : Measurable leftSpectrum) (hrMeas : Measurable rightSpectrum)
    (hlInt : Integrable leftSpectrum) (hrInt : Integrable rightSpectrum)
    (hlSupport : support leftSpectrum ⊆ Prod.fst ⁻¹' Icc (-upper) (-1))
    (hrSupport : support rightSpectrum ⊆ Prod.fst ⁻¹' Icc 0 (upper - 1))
    (hlPlanar : HasPlanarSpectrum left (shearProjectionSpectrum leftSpectrum))
    (hrPlanar : HasPlanarSpectrum right (shearProjectionSpectrum rightSpectrum)) :
    (∫⁻ line, ‖shearSpectrumInverse leftSpectrum line *
        shearSpectrumInverse (fun point ↦ (point.1 : ℂ) * rightSpectrum point) line -
      shearSpectrumInverse (fun point ↦ (point.1 : ℂ) * leftSpectrum point) line *
        shearSpectrumInverse rightSpectrum line‖ₑ) ≤
      (2 * ENNReal.ofReal (|upper| + 1)) * eLpNorm left 2 volume * eLpNorm right 2 volume := by
  let first := shearSpectrumInverse leftSpectrum
  let second := shearSpectrumInverse rightSpectrum
  let firstWeighted := shearSpectrumInverse (fun point ↦ (point.1 : ℂ) * leftSpectrum point)
  let secondWeighted := shearSpectrumInverse (fun point ↦ (point.1 : ℂ) * rightSpectrum point)
  have hmeas (input : Plane → ℂ) (hinput : Measurable input) :
      Measurable (fun point : Plane ↦ (point.1 : ℂ) * input point) := by fun_prop
  let bound := ENNReal.ofReal (|upper| + 1)
  have hl := measurable_shearSpectrumInverse hlMeas
  have hr := measurable_shearSpectrumInverse hrMeas
  have hlw := measurable_shearSpectrumInverse (hmeas _ hlMeas)
  have hrw := measurable_shearSpectrumInverse (hmeas _ hrMeas)
  have hleft := eLpNorm_shearSpectrumInverse_mul_horizontal_le (by positivity : 0 ≤ |upper| + 1)
    hlMeas hlInt hlPlanar (weight := fun point ↦ (point : ℂ)) (by fun_prop) (fun point hp ↦ by
      have hcoord := hlSupport hp
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hcoord.1, le_abs_self upper],
        by linarith [hcoord.2, abs_nonneg upper]⟩)
  have hright := eLpNorm_shearSpectrumInverse_mul_horizontal_le (by positivity : 0 ≤ |upper| + 1)
    hrMeas hrInt hrPlanar (weight := fun point ↦ (point : ℂ)) (by fun_prop) (fun point hp ↦ by
      have hcoord := hrSupport hp
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hcoord.1, abs_nonneg upper],
        by linarith [hcoord.2, le_abs_self upper]⟩)
  have hfl : eLpNorm first 2 volume = eLpNorm left 2 volume :=
    eLpNorm_congr_ae (hlPlanar.ae_eq_shearSpectrumInverse hlMeas hlInt).symm
  have hfr : eLpNorm second 2 volume = eLpNorm right 2 volume :=
    eLpNorm_congr_ae (hrPlanar.ae_eq_shearSpectrumInverse hrMeas hrInt).symm
  calc
    _ ≤ ∫⁻ line, (‖first line * secondWeighted line‖ₑ + ‖firstWeighted line * second line‖ₑ) :=
      lintegral_mono fun _ ↦ enorm_sub_le
    _ ≤ eLpNorm first 2 volume * eLpNorm secondWeighted 2 volume +
        eLpNorm firstWeighted 2 volume * eLpNorm second 2 volume := by
      rw [lintegral_add_left (show Measurable (fun line ↦ ‖first line * secondWeighted line‖ₑ)
        from (hl.mul hrw).enorm)]
      exact add_le_add (lintegral_enorm_mul_le hl.aestronglyMeasurable hrw.aestronglyMeasurable)
        (lintegral_enorm_mul_le hlw.aestronglyMeasurable hr.aestronglyMeasurable)
    _ ≤ eLpNorm left 2 volume * (bound * eLpNorm right 2 volume) +
        (bound * eLpNorm left 2 volume) * eLpNorm right 2 volume := by
      rw [hfl, hfr]
      exact add_le_add (mul_le_mul_right hright _) (mul_le_mul_left hleft _)
    _ = _ := by dsimp [bound]; rw [two_mul, add_mul, add_mul]; ac_rfl

private theorem exists_lintegral_phasedShearKernel_le_of_high_bands (upper : ℝ)
    {leftAngular rightAngular vertical : ℝ → ℝ}
    (hleft : ContDiff ℝ ∞ leftAngular) (hright : ContDiff ℝ ∞ rightAngular)
    (hvertical : ContDiff ℝ ∞ vertical)
    (hleftSupp : tsupport leftAngular ⊆ Icc (-upper - 1 / 4) (-3 / 4))
    (hrightSupp : tsupport rightAngular ⊆ Icc (-1 / 4) (upper - 3 / 4))
    (hverticalSupp : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4}) :
    ∃ constant : ℝ≥0∞, constant < ⊤ ∧
      ∀ {high low : ℝ}, 1 ≤ low → low ≤ high → high ≤ low ^ 3 → ∀ phase : Fin 3,
        ∀ {left right : Plane → ℂ}, MemLp left 2 volume → MemLp right 2 volume →
          ∀ {normLeft normRight : ℝ≥0∞},
            eLpNorm left 2 volume ≤ ENNReal.ofReal ((2 / high) ^ (1 / 2 : ℝ)) * normLeft →
            eLpNorm right 2 volume ≤ ENNReal.ofReal ((2 / low) ^ (1 / 2 : ℝ)) * normRight →
            (∫⁻ line, ‖kernelIntegral (phasedShearKernel phase
              (shearBandCutoff leftAngular vertical 0 high)
              (shearBandCutoff rightAngular vertical 0 low)) left right line‖ₑ) ≤
              constant * ENNReal.ofReal (low ^ (-1 / 10 : ℝ)) * normLeft * normRight := by
  obtain ⟨bump, hbump, hone, hbumpSupp⟩ := exists_contDiff_unitTranslateBump_enlargement
  obtain ⟨angular, angularError, hangular, hangularError, hangularBound⟩ :=
    exists_lintegral_phasedShearKernel_angular_le upper hleft hright hvertical hleftSupp hrightSupp
      hverticalSupp hbump hone hbumpSupp
  obtain ⟨radius, hradius, isotropicError, hisotropicError, hisotropicTail⟩ :=
    exists_lintegral_enorm_phasedShearKernel_tail_le_of_isotropic hleft hright hvertical
      hleftSupp hrightSupp hverticalSupp
  obtain ⟨output, houtput, houtputBound⟩ := eLpNorm_phasedShearConvolution_shearBandCutoff_le
    upper hleft hright hvertical hleftSupp hrightSupp hverticalSupp
  let overlap := ENNReal.ofReal ((2 * (radius + 1) + 1) ^ 2)
  let constant := (2 * (output * overlap) + 2 * isotropicError) +
    (2 * angular + 2 * angularError)
  have hfinite : constant < ⊤ := by
    simp [constant, overlap, ENNReal.add_lt_top, ENNReal.mul_lt_top, houtput,
      hisotropicError, hangular, hangularError]
  refine ⟨constant, hfinite, ?_⟩
  intro high low hlow hle hcube phase left right hl hr normLeft normRight hnormLeft hnormRight
  have hlowPos := zero_lt_one.trans_le hlow
  have hhighPos := hlowPos.trans_le hle
  have hscale : 1 ≤ high / low := (one_le_div hlowPos).mpr hle
  by_cases hcase : high / low ≤ 64 ∨ phase = 2
  · let rate := if high / low ≤ 64 then low ^ (9 / 10 : ℝ) else
      if phase = 2 then low * min 1 ((low / (high / low)) ^ (-1 / 6 : ℝ)) else low ^ (5 / 6 : ℝ)
    have hrate : 0 ≤ rate := by
      unfold rate
      split_ifs <;> positivity
    obtain ⟨hcompact, hsmooth⟩ := hasCompactSupport_contDiff_phasedShearSymbol_of_bandCutoffs
      (center := 0) phase hhighPos hlowPos hleft hright hvertical hleftSupp hrightSupp hverticalSupp
    refine (lintegral_phasedShearKernel_isotropic_le hcompact hsmooth hl hr hradius
      (ENNReal.mul_lt_top houtput ENNReal.ofReal_lt_top)
      (houtputBound high low hlow hle phase _ _)
      (hisotropicTail hlow hle hcube phase hcase)).trans ?_
    rw [mul_right_comm output _ overlap, add_mul, add_mul]
    refine (add_le_add
      (le_of_projection_decay hhighPos hlowPos hrate (phased_output_decay hlow hscale phase hcase)
        hnormLeft hnormRight)
      (le_of_projection_decay hhighPos hlowPos (by positivity)
        (projection_error_decay hlow hscale (by norm_num : (-12 : ℝ) ≤ 0)) hnormLeft hnormRight)
      ).trans ?_
    rw [← add_mul, ← add_mul, ← add_mul]
    have hleConstant : 2 * (output * overlap) + 2 * isotropicError ≤ constant := le_self_add
    gcongr
  · have hn : 64 < high / low := lt_of_not_ge fun hn ↦ hcase (Or.inl hn)
    have hp : phase ≠ 2 := fun hp ↦ hcase (Or.inr hp)
    refine (hangularBound hlow hle hcube hn phase hp hl hr).trans ?_
    rw [add_mul, add_mul]
    refine (add_le_add
      (le_of_projection_decay hhighPos hlowPos (by positivity) (angular_output_decay hlow hscale)
        hnormLeft hnormRight)
      (le_of_projection_decay hhighPos hlowPos (by positivity)
        (projection_error_decay hlow hscale (by norm_num : (-10 : ℝ) ≤ 0)) hnormLeft hnormRight)
      ).trans ?_
    rw [← add_mul, ← add_mul, ← add_mul]
    have hleConstant : 2 * angular + 2 * angularError ≤ constant := le_add_self
    gcongr

private theorem lintegral_enorm_sub_sub_add_le {first second third rest : Plane → ℂ}
    (hfirst : AEMeasurable (fun line ↦ ‖first line‖ₑ) volume)
    (hsecond : AEMeasurable (fun line ↦ ‖second line‖ₑ) volume)
    (hthird : AEMeasurable (fun line ↦ ‖third line‖ₑ) volume) :
    (∫⁻ line, ‖first line - second line - third line + rest line‖ₑ) ≤
      (∫⁻ line, ‖first line‖ₑ) + (∫⁻ line, ‖second line‖ₑ) + (∫⁻ line, ‖third line‖ₑ) +
        (∫⁻ line, ‖rest line‖ₑ) := by
  let firstNorm (line : Plane) := ‖first line‖ₑ
  let secondNorm (line : Plane) := ‖second line‖ₑ
  let thirdNorm (line : Plane) := ‖third line‖ₑ
  let restNorm (line : Plane) := ‖rest line‖ₑ
  calc
    _ ≤ ∫⁻ line, ((firstNorm + secondNorm + thirdNorm) + restNorm) line := by
      apply lintegral_mono
      intro line
      have hsub : ‖first line - second line - third line‖ₑ ≤
          firstNorm line + secondNorm line + thirdNorm line :=
        enorm_sub_le.trans (add_le_add_left enorm_sub_le _)
      exact (enorm_add_le _ _).trans (add_le_add_left hsub _)
    _ = _ := by
      have hpair : AEMeasurable (fun line ↦ firstNorm line + secondNorm line) volume :=
        hfirst.add hsecond
      have hsum : AEMeasurable (fun line ↦ firstNorm line + secondNorm line + thirdNorm line)
          volume := hpair.add hthird
      simp only [Pi.add_apply]
      rw [lintegral_add_left' hsum, lintegral_add_left' hpair,
        lintegral_add_left' (show AEMeasurable firstNorm volume from hfirst)]

private theorem exists_lintegral_shearProjectionDoubleDifference_le_of_centered_high_bands
    (upper : ℝ) : ∃ constant : ℝ≥0∞, constant < ⊤ ∧
      ∀ {left right : Plane → ℂ}, HorizontallySupported left (Icc (-upper) (-1)) →
        HorizontallySupported right (Icc 0 (upper - 1)) → MemLp left 2 volume →
        MemLp right 2 volume → ∀ {high low : ℝ}, 1 ≤ low → low ≤ high → high ≤ low ^ 3 →
          VerticallyBandLimited left high → VerticallyBandLimited right low →
          (∫⁻ line, ‖shearProjectionDoubleDifference 1 left right line‖ₑ) ≤
            constant * ENNReal.ofReal (low ^ (-1 / 10 : ℝ)) *
              eLpNorm left 2 volume * eLpNorm right 2 volume := by
  obtain ⟨leftAngular, rightAngular, vertical, hl, hr, hv, hlo, hro, hvo, hls, hrs, hvs⟩ :=
    exists_contDiff_shearBandCutoffs upper
  obtain ⟨phased, hphased, hphases⟩ := exists_lintegral_phasedShearKernel_le_of_high_bands upper
    hl hr hv hls hrs hvs
  let unphased := 2 * ENNReal.ofReal (|upper| + 1)
  refine ⟨phased + phased + phased + 2 * unphased, by
    simp [unphased, ENNReal.add_lt_top, ENNReal.mul_lt_top, hphased], ?_⟩
  intro left right hleftSupport hrightSupport hleftLp hrightLp high low hlow hle hcube
    hleftBand hrightBand
  have hlowPos := zero_lt_one.trans_le hlow
  have hhighPos := hlowPos.trans_le hle
  have hscale : 1 ≤ high / low := (one_le_div hlowPos).mpr hle
  obtain ⟨leftSpectrum, rightSpectrum, hlMeas, hrMeas, hlInt, hrInt, hlSupp, hrSupp,
    hlPlanar, hrPlanar, heq⟩ := ae_shearProjectionDoubleDifference_eq_kernelCombination
      hhighPos hlowPos hl hr hv hlo hro hvo hls hrs hvs hleftSupport hrightSupport
      hleftLp hrightLp hleftBand hrightBand
  let first := shearBandCutoff leftAngular vertical 0 high
  let second := shearBandCutoff rightAngular vertical 0 low
  let term (phase : Fin 3) := kernelIntegral (phasedShearKernel phase first second)
    (shearProjection left) (shearProjection right)
  let rest (line : Plane) := shearSpectrumInverse leftSpectrum line *
      shearSpectrumInverse (fun point ↦ (point.1 : ℂ) * rightSpectrum point) line -
    shearSpectrumInverse (fun point ↦ (point.1 : ℂ) * leftSpectrum point) line *
      shearSpectrumInverse rightSpectrum line
  have hinverse {spectrum : Plane → ℂ} (hspectrum : Measurable spectrum) (line : Plane) :
      (∫ freq, shearProjectionSpectrum spectrum freq * inverseShearPhase line freq) =
        shearSpectrumInverse spectrum line := by
    simp_rw [mul_comm (shearProjectionSpectrum spectrum _)]
    exact integral_mul_shearProjectionSpectrum hspectrum (by unfold inverseShearPhase; fun_prop)
  have hidentity : shearProjectionDoubleDifference 1 left right =ᵐ[volume]
      fun line ↦ term 0 line - term 1 line - term 2 line + rest line := by
    have hfirst := hlPlanar.ae_eq_shearSpectrumInverse hlMeas hlInt
    have hsecond := hrPlanar.ae_eq_shearSpectrumInverse hrMeas hrInt
    filter_upwards [heq] with line hline
    simpa only [hinverse hlMeas, hinverse hrMeas, term, rest, kernelIntegral_congr hfirst hsecond,
      kernelIntegral, first, second] using hline
  have hleft := memLp_planar_input hlPlanar
  have hright := memLp_planar_input hrPlanar
  have hleftNorm := eLpNorm_shearProjection_le_of_verticalBand hleftLp
    (Metric.isBounded_Icc _ _) hleftSupport hhighPos hleftBand
  have hrightNorm := eLpNorm_shearProjection_le_of_verticalBand hrightLp
    (Metric.isBounded_Icc _ _) hrightSupport hlowPos hrightBand
  have hmain (phase : Fin 3) := hphases hlow hle hcube phase hleft hright hleftNorm hrightNorm
  have hmeas (phase : Fin 3) : AEMeasurable (fun line ↦ ‖term phase line‖ₑ) volume := by
    have hsmooth := (hasCompactSupport_contDiff_phasedShearSymbol_of_bandCutoffs (center := 0)
      phase hhighPos hlowPos hl hr hv hls hrs hvs).2
    exact (aestronglyMeasurable_kernelIntegral
      (measurable_phasedShearKernel phase first second hsmooth.continuous.measurable)
      hleft hright).enorm
  have hrest := (lintegral_shearSpectrumInverse_unphased_le hlMeas hrMeas hlInt hrInt
    (fun _ hp ↦ (hlSupp hp).1) (fun _ hp ↦ (hrSupp hp).1) hlPlanar hrPlanar).trans <| by
      simpa only [ENNReal.ofReal_one, mul_one] using
        le_of_projection_decay (bound := unphased) hhighPos hlowPos zero_le_one (by
          rw [one_mul]
          simpa only [Real.rpow_zero, one_mul] using
            projection_error_decay hlow hscale (le_refl (0 : ℝ))) hleftNorm hrightNorm
  rw [lintegral_congr_ae (hidentity.mono fun _ h ↦ congrArg (fun value : ℂ ↦ ‖value‖ₑ) h)]
  refine (lintegral_enorm_sub_sub_add_le (hmeas 0) (hmeas 1) (hmeas 2)).trans ?_
  have hsum := add_le_add (add_le_add (add_le_add (hmain 0) (hmain 1)) (hmain 2)) hrest
  simpa only [add_mul] using hsum

theorem lintegral_norm_shearProjectionDoubleDifference_le_of_high_bands
    (upper : ℝ) : ∃ constant : ℝ≥0∞, constant < (∞ : ℝ≥0∞) ∧
      ∀ {leftWindow rightWindow : Set ℝ},
        Bornology.IsBounded rightWindow →
        IsSeparated leftWindow rightWindow 1 upper →
        ∀ {left right : ℝ × ℝ → ℂ},
          HorizontallySupported left leftWindow → HorizontallySupported right rightWindow →
          MemLp left 2 volume → MemLp right 2 volume →
          ∀ {high low : ℝ}, 1 ≤ low → low ≤ high → high ≤ low ^ 3 →
            VerticallyBandLimited left high → VerticallyBandLimited right low →
            (∫⁻ line : ℝ × ℝ, ‖shearProjectionDoubleDifference 1 left right line‖ₑ) ≤
              constant * ENNReal.ofReal (low ^ (-1 / 10 : ℝ)) *
                eLpNorm left 2 volume * eLpNorm right 2 volume := by
  obtain ⟨constant, hconstant, hcentered⟩ :=
    exists_lintegral_shearProjectionDoubleDifference_le_of_centered_high_bands upper
  refine ⟨constant, hconstant, ?_⟩
  intro leftWindow rightWindow hrightBounded hsep left right hleftSupport
    hrightSupport hleftLp hrightLp high low hlow hle hcube hleftBand hrightBand
  exact lintegral_enorm_shearProjectionDoubleDifference_le_of_centered
    (fun hleft hright hl hr ↦ hcentered hleft hright hl hr hlow hle hcube)
    hrightBounded.bddBelow hsep hleftSupport hrightSupport hleftLp hrightLp hleftBand hrightBand

end Erdos352
