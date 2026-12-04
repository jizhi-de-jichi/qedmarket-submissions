module

public import Erdos352.Analysis.Fourier.ShearProjection.Modulation

import Erdos352.Analysis.Fourier.DiscreteYoung
import Erdos352.Analysis.Fourier.ShearProjection.BandEstimate
import Erdos352.Analysis.Fourier.ShearProjection.KernelDecay
import Erdos352.Analysis.Fourier.ShearProjection.LocalizedKernel
import Erdos352.Analysis.Fourier.ShearProjection.SquareConvolution
import Erdos352.Analysis.Fourier.ShearProjection.SquareDistance
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

public section

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform NNReal

namespace Erdos352

private theorem norm_le_norm_planePoint (point : ℝ × ℝ) : ‖point‖ ≤ ‖planePoint point‖ := by
  rw [Prod.norm_def, max_le_iff]
  exact ⟨PiLp.norm_apply_le (planePoint point) 0, PiLp.norm_apply_le (planePoint point) 1⟩

theorem exists_tsum_lt_top_iSup_eLpNorm_modulatedShearProjection_le (upper : ℝ) :
    ∃ weight : ℤ × ℤ → ℝ≥0∞, (∑' offset, weight offset) < ∞ ∧
      ∀ {leftWindow rightWindow : Set ℝ},
        leftWindow ⊆ Icc (-upper) upper → rightWindow ⊆ Icc (-upper) upper →
        IsSeparated leftWindow rightWindow 1 upper →
        ∀ {input : ℝ × ℝ → ℂ}, HorizontallySupported input leftWindow → MemLp input 2 volume →
          ∀ {radius carrier : ℝ}, 1 ≤ radius → |carrier| ≤ 3 * radius →
            VerticallyBandLimited input radius → ∀ index : ℤ × ℤ,
              (⨆ coord : rightWindow, eLpNorm (modulatedShearProjection coord carrier input) 2
                (volume.restrict (unitSquare index))) ≤
                ∑' source : ℤ × ℤ, weight (index - source) *
                  eLpNorm (shearProjection input) 2 (volume.restrict (unitSquare source)) := by
  classical
  obtain ⟨cutoff, hcutoff⟩ := exists_isShearProjectionCutoff upper
  obtain ⟨distance, constant, -, hconstant, hdecay⟩ :=
    hcutoff.exists_norm_fourierInv_localizedShearProjectionMultiplier_le
  obtain ⟨near, hnear⟩ := exists_finset_norm_sub_ge_of_notMem (distance := distance)
  obtain ⟨farWeight, hsum, hfar⟩ := exists_tsum_lt_top_le_inv_cube_unitSquare hconstant
  let nearWeight (offset : ℤ × ℤ) : ℝ≥0∞ := if offset ∈ near then 2 else 0
  have hnearSum : (∑' offset, nearWeight offset) < ∞ := by
    rw [tsum_eq_sum (s := near)]
    · apply ENNReal.sum_lt_top.mpr
      intro offset hmem
      simp [nearWeight, hmem]
    · intro offset hmem
      simp [nearWeight, hmem]
  refine ⟨fun offset ↦ nearWeight offset + farWeight offset, ?_, ?_⟩
  · rw [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hnearSum, hsum⟩
  intro left right hleft hright hsep input hsupport hinput radius carrier hradius hcarrier hband
    index
  have hr : 0 < radius := lt_of_lt_of_le zero_lt_one hradius
  have hprojected := memLp_shearProjection_of_verticallyBandLimited hr hinput hband
    ((Metric.isBounded_Icc (-upper) upper).subset hleft) hsupport
  apply iSup_le
  intro coord
  let symbol := localizedShearProjectionMultiplier cutoff coord carrier radius
  let symbolSchwartz := HasCompactSupport.toSchwartzMap
    (hcutoff.hasCompactSupport_localizedShearProjectionMultiplier coord carrier hr.ne')
    (hcutoff.contDiff_localizedShearProjectionMultiplier coord carrier hr.ne')
  let kernelSchwartz : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ := 𝓕⁻ symbolSchwartz
  let kernel := 𝓕⁻ symbol
  have hkernel : kernel = ⇑kernelSchwartz := (SchwartzMap.fourierInv_coe symbolSchwartz).symm
  have hkernelInt : Integrable kernel := by rw [hkernel]; exact kernelSchwartz.integrable
  have hkernelLp : MemLp kernel 2 volume := by rw [hkernel]; exact kernelSchwartz.memLp 2
  have hkernelContinuous : Continuous kernel := by
    rw [hkernel]
    exact kernelSchwartz.continuous
  have hkernelBounded : BddAbove (range fun point ↦ ‖kernel point‖) := by
    rw [hkernel]
    exact ⟨SchwartzMap.seminorm ℝ 0 0 kernelSchwartz,
      forall_mem_range.mpr (SchwartzMap.norm_le_seminorm ℝ kernelSchwartz)⟩
  have hfourier : 𝓕 kernel = symbol :=
    hcutoff.fourier_fourierInv_localizedShearProjectionMultiplier coord carrier hr.ne'
  have hfourierBound : ∀ freq, ‖𝓕 kernel freq‖ ≤ ((2 : ℝ≥0) : ℝ) := by
    rw [hfourier]
    exact hcutoff.norm_localizedShearProjectionMultiplier_le coord carrier radius
  have hfourierCompact : HasCompactSupport (𝓕 kernel) := by
    rw [hfourier]
    exact hcutoff.hasCompactSupport_localizedShearProjectionMultiplier coord carrier hr.ne'
  have hconv := hcutoff.modulatedShearProjection_ae_eq_integral hinput hr hband hleft hright hsep
    hsupport coord.property carrier
  have hconv' : modulatedShearProjection coord carrier input =ᵐ[volume]
      fun point ↦ ∫ offset : EuclideanSpace ℝ (Fin 2), kernel offset *
        shearProjection input ((planePoint point - offset) 0, (planePoint point - offset) 1) :=
    measurePreserving_planeEquiv.quasiMeasurePreserving.ae_eq_comp hconv
  rw [eLpNorm_congr_ae (ae_restrict_of_ae hconv')]
  refine eLpNorm_planarConvolution_restrict_unitSquare_le hkernelInt hkernelLp hkernelContinuous
    hkernelBounded hfourierBound hfourierCompact hprojected near farWeight index ?_
  intro source hn point hp offset ho
  have hnorm := norm_le_norm_planePoint (point - offset)
  have hd := hdecay coord carrier radius (abs_le.mpr (hright coord.property)) hradius hcarrier
    (planePoint (point - offset)) ((hnear hn hp ho).trans hnorm)
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (hd.trans ?_)).trans (hfar hp ho)
  exact div_le_div_of_nonneg_left hconstant (by positivity) (by gcongr)

theorem tsum_iSup_eLpNorm_modulatedShearProjection_sq_le
    (upper : ℝ) : ∃ constant : ℝ≥0∞, constant < ∞ ∧
      ∀ {leftWindow rightWindow : Set ℝ},
        leftWindow ⊆ Icc (-upper) upper → rightWindow ⊆ Icc (-upper) upper →
        IsSeparated leftWindow rightWindow 1 upper →
        ∀ {input : ℝ × ℝ → ℂ}, HorizontallySupported input leftWindow → MemLp input 2 volume →
          ∀ {radius carrier : ℝ}, 1 ≤ radius → |carrier| ≤ 3 * radius →
            VerticallyBandLimited input radius →
            (∑' index : ℤ × ℤ, ⨆ coord : rightWindow,
              eLpNorm (modulatedShearProjection coord carrier input) 2
                (volume.restrict (unitSquare index)) ^ 2) ≤
              constant * ENNReal.ofReal radius⁻¹ * eLpNorm input 2 volume ^ 2 := by
  obtain ⟨weight, hweight, hmajorant⟩ :=
    exists_tsum_lt_top_iSup_eLpNorm_modulatedShearProjection_le upper
  let mass := ∑' offset, weight offset
  have hmass : mass ^ 2 < ∞ := by
    rw [pow_two]
    exact ENNReal.mul_lt_top hweight hweight
  refine ⟨mass ^ 2 * 2, ENNReal.mul_lt_top hmass (by norm_num), ?_⟩
  intro left right hleft hright hsep input hsupport hinput radius carrier hradius hcarrier hband
  have hr : 0 < radius := zero_lt_one.trans_le hradius
  have hbounded : Bornology.IsBounded left := (Metric.isBounded_Icc (-upper) upper).subset hleft
  have hprojected := memLp_shearProjection_of_verticallyBandLimited hr hinput hband
    hbounded hsupport
  have hbandNorm : eLpNorm (shearProjection input) 2 volume ^ 2 ≤
      (2 : ℝ≥0∞) * ENNReal.ofReal radius⁻¹ * eLpNorm input 2 volume ^ 2 := by
    refine (pow_le_pow_left'
      (eLpNorm_shearProjection_le_of_verticallyBandLimited hr hinput hband hbounded hsupport)
      2).trans_eq ?_
    rw [mul_pow, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one,
      div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = 2 by norm_num]
  let data (index : ℤ × ℤ) := eLpNorm (shearProjection input) 2 (volume.restrict (unitSquare index))
  calc
    _ ≤ ∑' index : ℤ × ℤ, (∑' source, weight (index - source) * data source) ^ 2 := by
      apply ENNReal.tsum_le_tsum
      intro index
      apply iSup_le
      intro coord
      apply pow_le_pow_left' _ 2
      exact (le_iSup (fun coord : right ↦ eLpNorm (modulatedShearProjection coord carrier input) 2
        (volume.restrict (unitSquare index))) coord).trans
        (hmajorant hleft hright hsep hsupport hinput hradius hcarrier hband index)
    _ ≤ mass ^ 2 * ∑' source, data source ^ 2 := ENNReal.tsum_sq_tsum_mul_sub_le weight data
    _ = mass ^ 2 * eLpNorm (shearProjection input) 2 volume ^ 2 := by
      rw [show (∑' source, data source ^ 2) = eLpNorm (shearProjection input) 2 volume ^ 2 from
        tsum_eLpNorm_restrict_unitSquare_sq hprojected.aestronglyMeasurable]
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_right hbandNorm (mass ^ 2)

end Erdos352
