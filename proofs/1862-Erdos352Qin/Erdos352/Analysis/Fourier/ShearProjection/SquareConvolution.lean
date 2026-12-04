/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.ShearProjection.SquarePartition
public import Erdos352.Analysis.GeometricMeasure.PlaneCoordinates
public import Mathlib.Analysis.Fourier.FourierTransform

import Erdos352.Analysis.Fourier.ConvolutionPlancherel
import Erdos352.Analysis.Fourier.ShearProjection.FarConvolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Prod

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped Convolution ENNReal FourierTransform NNReal

namespace Erdos352

private theorem planePoint_sub (point source : ℝ × ℝ) :
    planePoint (point - source) = planePoint point - planePoint source := by
  ext index
  fin_cases index <;> rfl

private noncomputable def planarConvolution (kernel : EuclideanSpace ℝ (Fin 2) → ℂ)
    (input : ℝ × ℝ → ℂ) (point : ℝ × ℝ) : ℂ :=
  ∫ source : ℝ × ℝ, kernel (planePoint (point - source)) * input source

private theorem planarConvolution_eq (kernel : EuclideanSpace ℝ (Fin 2) → ℂ)
    (input : ℝ × ℝ → ℂ) (point : ℝ × ℝ) : planarConvolution kernel input point =
      ∫ offset : EuclideanSpace ℝ (Fin 2), kernel offset *
        input ((planePoint point - offset) 0, (planePoint point - offset) 1) := by
  let lift (source : EuclideanSpace ℝ (Fin 2)) := input (source 0, source 1)
  have hswap := convolution_eq_swap (mul ℂ ℂ) (μ := volume) (f := kernel) (g := lift)
    (x := planePoint point)
  change planarConvolution kernel input point = (kernel ⋆[mul ℂ ℂ] lift) (planePoint point)
  rw [hswap, ← measurePreserving_planeEquiv.integral_comp']
  simp only [planarConvolution, planePoint_sub]
  rfl

theorem eLpNorm_planarConvolution_restrict_unitSquare_le
    {kernel : EuclideanSpace ℝ (Fin 2) → ℂ} (hkernel : Integrable kernel)
    (hkernelLp : MemLp kernel 2 volume) (hcontinuous : Continuous kernel)
    (hbounded : BddAbove (range fun point ↦ ‖kernel point‖))
    {bound : ℝ≥0} (hbound : ∀ freq, ‖𝓕 kernel freq‖ ≤ bound)
    (hcompact : HasCompactSupport (𝓕 kernel)) {input : ℝ × ℝ → ℂ}
    (hinput : MemLp input 2 volume) (near : Finset (ℤ × ℤ)) (weight : ℤ × ℤ → ℝ≥0∞)
    (index : ℤ × ℤ) (hfar : ∀ source : ℤ × ℤ, index - source ∉ near →
      ∀ point ∈ unitSquare index, ∀ offset ∈ unitSquare source,
        ‖kernel (planePoint (point - offset))‖ₑ ≤ weight (index - source)) :
    eLpNorm (fun point ↦ ∫ offset : EuclideanSpace ℝ (Fin 2), kernel offset *
      input ((planePoint point - offset) 0, (planePoint point - offset) 1)) 2
      (volume.restrict (unitSquare index)) ≤
      ∑' source : ℤ × ℤ, ((if index - source ∈ near then (bound : ℝ≥0∞) else 0) +
        weight (index - source)) * eLpNorm input 2 (volume.restrict (unitSquare source)) := by
  classical
  let nearSources := near.image (fun offset ↦ index - offset)
  have hnearSources (source : ℤ × ℤ) : source ∈ nearSources ↔ index - source ∈ near := by
    simp only [nearSources, Finset.mem_image]
    constructor
    · rintro ⟨offset, hmem, rfl⟩
      simpa only [sub_sub_cancel] using hmem
    · intro hmem
      exact ⟨index - source, hmem, sub_sub_cancel _ _⟩
  let piece (source : ℤ × ℤ) := (unitSquare source).indicator input
  let nearInput := ∑ source ∈ nearSources, piece source
  let farInput := input - nearInput
  have hpiece (source : ℤ × ℤ) : MemLp (piece source) 2 volume :=
    hinput.indicator (measurableSet_unitSquare source)
  have hnearLp : MemLp nearInput 2 volume := memLp_finsetSum' _ (fun source _ ↦ hpiece source)
  have hfarLp : MemLp farInput 2 volume := hinput.sub hnearLp
  have hpieceInt (source : ℤ × ℤ) : Integrable (piece source) := by
    have hfinite : IsFiniteMeasure (volume.restrict (unitSquare source)) :=
      ⟨by simp [volume_unitSquare]⟩
    exact (integrable_indicator_iff (measurableSet_unitSquare source)).mpr
      ((hinput.restrict (unitSquare source)).integrable (by norm_num))
  have hnearInt : Integrable nearInput := integrable_finsetSum' _ (fun source _ ↦ hpieceInt source)
  have hfarInput {source : ℤ × ℤ} {offset : ℝ × ℝ} (ho : offset ∈ unitSquare source) :
      farInput offset = if index - source ∈ near then 0 else input offset := by
    have hz (other : ℤ × ℤ) (hne : other ≠ source) : piece other offset = 0 := by
      apply indicator_of_notMem
      exact fun hh ↦ (disjoint_left.mp (pairwiseDisjoint_unitSquare hne)) hh ho
    by_cases hmem : index - source ∈ near
    · have hs := (hnearSources source).mpr hmem
      have heq : nearInput offset = input offset := by
        simp only [nearInput, Finset.sum_apply]
        rw [Finset.sum_eq_single_of_mem source hs (fun other _ hne ↦ hz other hne)]
        exact indicator_of_mem ho _
      simp [farInput, heq, hmem]
    · have hs := mt (hnearSources source).mp hmem
      have heq : nearInput offset = 0 := by
        simp only [nearInput, Finset.sum_apply]
        exact Finset.sum_eq_zero fun other hh ↦ hz other (fun heq ↦ hs (heq ▸ hh))
      simp [farInput, heq, hmem]
  have hfarPoint : eLpNorm (planarConvolution kernel farInput) 2
      (volume.restrict (unitSquare index)) ≤ ∑' source : ℤ × ℤ, weight (index - source) *
        eLpNorm input 2 (volume.restrict (unitSquare source)) := by
    have hk : AEStronglyMeasurable (fun point : ℝ × ℝ ↦ kernel (planePoint point)) volume :=
      hkernel.aestronglyMeasurable.comp_measurePreserving measurePreserving_planeEquiv
    refine (eLpNorm_integral_sub_restrict_unitSquare_le hk hfarLp.aestronglyMeasurable
      weight index ?_).trans ?_
    · intro source point hp offset ho
      by_cases hmem : index - source ∈ near
      · simp [hfarInput ho, hmem]
      · rw [enorm_mul]
        exact mul_le_mul_left (hfar source hmem point hp offset ho) _
    · apply ENNReal.tsum_le_tsum
      intro source
      apply mul_le_mul_right
      apply eLpNorm_mono_enorm_ae
      filter_upwards [ae_restrict_mem (measurableSet_unitSquare source)] with offset ho
      rw [hfarInput ho]
      split_ifs <;> simp
  have hnearPoint : eLpNorm (planarConvolution kernel nearInput) 2
      (volume.restrict (unitSquare index)) ≤
      (bound : ℝ≥0∞) * ∑ source ∈ nearSources,
        eLpNorm input 2 (volume.restrict (unitSquare source)) := by
    let lift (source : EuclideanSpace ℝ (Fin 2)) := nearInput (source 0, source 1)
    have hpres := measurePreserving_planeEquiv.symm
    have hliftLp : MemLp lift 2 volume := hnearLp.comp_measurePreserving hpres
    have hliftInt : Integrable lift := hpres.integrable_comp_of_integrable hnearInt
    have hcore := eLpNorm_integral_mul_sub_le_of_fourier_bound hkernel hliftInt hliftLp
      hcontinuous hbounded hbound hcompact
    have hm : AEStronglyMeasurable (kernel ⋆[mul ℂ ℂ] lift) volume :=
      (hkernel.aestronglyMeasurable.convolution_integrand (mul ℂ ℂ)
        hliftLp.aestronglyMeasurable).integral_prod_right'
    have heq : eLpNorm (planarConvolution kernel nearInput) 2 volume =
        eLpNorm (fun point ↦ ∫ offset, kernel offset * lift (point - offset)) 2 volume := by
      change _ = eLpNorm (kernel ⋆[mul ℂ ℂ] lift) 2 volume
      rw [← eLpNorm_comp_measurePreserving (p := 2) hm measurePreserving_planeEquiv]
      congr 1
      funext point
      exact planarConvolution_eq kernel nearInput point
    have hnorm : eLpNorm lift 2 volume = eLpNorm nearInput 2 volume :=
      eLpNorm_comp_measurePreserving hnearLp.aestronglyMeasurable hpres
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (heq.le.trans (hcore.trans ?_))
    rw [hnorm]
    apply mul_le_mul_right
    exact (eLpNorm_sum_le (fun source _ ↦ (hpiece source).aestronglyMeasurable)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_eq
      (Finset.sum_congr rfl fun source _ ↦ eLpNorm_indicator_eq_eLpNorm_restrict
        (measurableSet_unitSquare source))
  have hadd : planarConvolution kernel input =
      planarConvolution kernel nearInput + planarConvolution kernel farInput := by
    have hk : MemLp (fun point : ℝ × ℝ ↦ kernel (planePoint point)) 2 volume :=
      hkernelLp.comp_measurePreserving measurePreserving_planeEquiv
    funext point
    have hkAt := hk.comp_measurePreserving (measurePreserving_plane_sub_left point)
    have hn : Integrable (fun source ↦ kernel (planePoint (point - source)) * nearInput source) :=
      hkAt.integrable_mul hnearLp
    have hf : Integrable (fun source ↦ kernel (planePoint (point - source)) * farInput source) :=
      hkAt.integrable_mul hfarLp
    simp only [Pi.add_apply, planarConvolution]
    rw [← integral_add hn hf]
    apply integral_congr_ae
    refine Eventually.of_forall fun source ↦ ?_
    simp only [farInput, Pi.sub_apply]
    ring
  have hmeasPlanar {f : ℝ × ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
      AEStronglyMeasurable (planarConvolution kernel f) volume := by
    have hplane : Measurable planePoint := measurePreserving_planeEquiv.measurable
    have hoffset : Measurable (fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦
        kernel (planePoint (pair.1 - pair.2))) :=
      hcontinuous.measurable.comp (hplane.comp (measurable_fst.sub measurable_snd))
    exact (hoffset.aestronglyMeasurable.mul hf.comp_snd).integral_prod_right'
  simp_rw [← planarConvolution_eq, hadd]
  refine (eLpNorm_add_le (hmeasPlanar hnearLp.aestronglyMeasurable).restrict
    (hmeasPlanar hfarLp.aestronglyMeasurable).restrict (by norm_num)).trans
    ((add_le_add hnearPoint hfarPoint).trans_eq ?_)
  simp_rw [add_mul, ENNReal.tsum_add]
  congr 1
  rw [Finset.mul_sum, tsum_eq_sum (s := nearSources)]
  · refine Finset.sum_congr rfl fun source hs ↦ ?_
    simp [(hnearSources source).mp hs]
  · intro source hs
    simp [mt (hnearSources source).mpr hs]

end Erdos352
