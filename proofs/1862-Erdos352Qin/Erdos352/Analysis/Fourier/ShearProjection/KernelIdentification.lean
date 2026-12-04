/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.ShearProjection.BandCutoffs

import Erdos352.Analysis.Fourier.Inversion
import Erdos352.Analysis.Fourier.ShearProjection.KernelFourier
import Erdos352.Analysis.GeometricMeasure.PlaneCoordinates
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

public section

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace

namespace Erdos352

private abbrev Plane := ℝ × ℝ
private abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev PlaneLp := Lp (α := Plane) ℂ 2 volume
private noncomputable abbrev PlanePairLp := Lp (α := Plane × Plane) ℂ 2 volume
private noncomputable abbrev EuclideanPlaneLp := Lp (α := EuclideanPlane) ℂ 2 volume

private theorem eLpNorm_mul_coordinates {left right : Plane → ℂ}
    (hleft : AEStronglyMeasurable left volume) (hright : AEStronglyMeasurable right volume) :
    eLpNorm (fun pair : Plane × Plane ↦ left pair.1 * right pair.2) 2 volume =
      eLpNorm left 2 volume * eLpNorm right 2 volume := by
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) ENNReal.ofNat_ne_top]
  norm_num only [ENNReal.toReal_ofNat]
  simp_rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show (volume : Measure (Plane × Plane)) = volume.prod volume from rfl,
    lintegral_prod_mul (AEMeasurable.pow_const hleft.enorm (2 : ℝ))
      (AEMeasurable.pow_const hright.enorm (2 : ℝ)),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

private theorem memLp_mul_coordinates {left right : Plane → ℂ}
    (hleft : MemLp left 2 volume) (hright : MemLp right 2 volume) :
    MemLp (fun pair : Plane × Plane ↦ left pair.1 * right pair.2) 2 volume := by
  refine ⟨(hleft.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst).mul
    (hright.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_snd), ?_⟩
  rw [eLpNorm_mul_coordinates hleft.aestronglyMeasurable hright.aestronglyMeasurable]
  exact ENNReal.mul_lt_top hleft.eLpNorm_lt_top hright.eLpNorm_lt_top

private noncomputable def planeTensor (left right : PlaneLp) : PlanePairLp :=
  (memLp_mul_coordinates (Lp.memLp left) (Lp.memLp right)).toLp _

private theorem coe_planeTensor (left right : PlaneLp) :
    planeTensor left right =ᵐ[volume] fun pair : Plane × Plane ↦ left pair.1 * right pair.2 :=
  MemLp.coeFn_toLp _

private noncomputable def planeTensorCLM : PlaneLp →L[ℂ] PlaneLp →L[ℂ] PlanePairLp := by
  refine (LinearMap.mk₂ ℂ planeTensor ?_ ?_ ?_ ?_).mkContinuous₂ 1 ?_
  · intro left left' right
    apply Lp.ext
    filter_upwards [coe_planeTensor (left + left') right, Lp.coeFn_add (planeTensor left right)
      (planeTensor left' right), coe_planeTensor left right, coe_planeTensor left' right,
      quasiMeasurePreserving_fst.ae (Lp.coeFn_add left left')] with
      pair hsum hright hfirst hsecond hleft
    simp only [hsum, hright, Pi.add_apply] at *
    rw [hfirst, hsecond, hleft, add_mul]
  · intro scalar left right
    apply Lp.ext
    filter_upwards [coe_planeTensor (scalar • left) right,
      Lp.coeFn_smul scalar (planeTensor left right), coe_planeTensor left right,
      quasiMeasurePreserving_fst.ae (Lp.coeFn_smul scalar left)] with
      pair hfirst hsecond hthird hleft
    simp only [hfirst, hsecond, Pi.smul_apply] at *
    rw [hthird, hleft, smul_mul_assoc]
  · intro left right right'
    apply Lp.ext
    filter_upwards [coe_planeTensor left (right + right'), Lp.coeFn_add (planeTensor left right)
      (planeTensor left right'), coe_planeTensor left right, coe_planeTensor left right',
      quasiMeasurePreserving_snd.ae (Lp.coeFn_add right right')] with
      pair hsum hleft hfirst hsecond hright
    simp only [hsum, hleft, Pi.add_apply] at *
    rw [hfirst, hsecond, hright, mul_add]
  · intro scalar left right
    apply Lp.ext
    filter_upwards [coe_planeTensor left (scalar • right),
      Lp.coeFn_smul scalar (planeTensor left right), coe_planeTensor left right,
      quasiMeasurePreserving_snd.ae (Lp.coeFn_smul scalar right)] with
      pair hfirst hsecond hthird hright
    simp only [hfirst, hsecond, Pi.smul_apply] at *
    rw [hthird, hright, mul_smul_comm]
  · intro left right
    change ‖planeTensor left right‖ ≤ 1 * ‖left‖ * ‖right‖
    simp only [planeTensor, Lp.norm_toLp, eLpNorm_mul_coordinates (Lp.aestronglyMeasurable left)
      (Lp.aestronglyMeasurable right), ENNReal.toReal_mul, ← Lp.norm_def, one_mul, le_refl]

private noncomputable def planePairing (weight : PlanePairLp) (inputs : PlaneLp × PlaneLp) : ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2 weight
    (planeTensorCLM inputs.1 inputs.2)

private theorem continuous_planePairing (weight : PlanePairLp) :
    Continuous (planePairing weight) :=
  ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2 weight).continuous.comp
    planeTensorCLM.continuous₂

private theorem planePairing_toLp {weight : Plane × Plane → ℂ} {left right : Plane → ℂ}
    (hweight : MemLp weight 2 volume) (hleft : MemLp left 2 volume)
    (hright : MemLp right 2 volume) :
    planePairing (hweight.toLp _) (hleft.toLp _, hright.toLp _) =
      ∫ pair : Plane × Plane, weight pair * (left pair.1 * right pair.2) := by
  rw [planePairing, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  change (fun pair ↦ hweight.toLp _ pair * planeTensor (hleft.toLp _) (hright.toLp _) pair)
    =ᵐ[volume] _
  filter_upwards [hweight.coeFn_toLp, coe_planeTensor (hleft.toLp _) (hright.toLp _),
    quasiMeasurePreserving_fst.ae hleft.coeFn_toLp,
    quasiMeasurePreserving_snd.ae hright.coeFn_toLp] with pair hw ht hl hr
  rw [hw, ht, hl, hr]

private theorem fourierInv_planeEquiv (input : Plane → ℂ) (line : Plane) :
    𝓕⁻ (input ∘ planeEquiv.symm) (planeEquiv line) =
      ∫ point : Plane, input point * inverseShearPhase line point := by
  rw [Real.fourierInv_eq', ← measurePreserving_planeEquiv.integral_comp
    planeEquiv.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with point
  have hinner : ⟪planeEquiv point, planeEquiv line⟫ = point.1 * line.1 + point.2 * line.2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [planeEquiv_apply, planePoint, RCLike.inner_apply, conj_trivial]
    change line.1 * point.1 + line.2 * point.2 = _
    ring
  simp only [hinner, Function.comp_apply, MeasurableEquiv.symm_apply_apply, inverseShearPhase,
    smul_eq_mul, mul_comm]

private theorem inverseShearPhase_norm (line point : Plane) :
    ‖inverseShearPhase line point‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem memLp_phasedShearKernel (phase : Fin 3) (leftCutoff rightCutoff : ℝ × ℝ → ℂ)
    (hkernel : Integrable (phasedShearKernel phase leftCutoff rightCutoff)) :
    MemLp (phasedShearKernel phase leftCutoff rightCutoff) 2 volume := by
  let kernel := phasedShearKernel phase leftCutoff rightCutoff
  let bound := ∫ pair, ‖phasedShearSymbol phase leftCutoff rightCutoff pair‖
  have hbound (shift : Plane × Plane) : ‖kernel shift‖ ≤ bound := by
    unfold kernel phasedShearKernel
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    filter_upwards with pair
    simp only [norm_mul, inverseShearPhase_norm, mul_one]
  refine (memLp_two_iff_integrable_sq_norm hkernel.aestronglyMeasurable).mpr ?_
  refine (hkernel.norm.const_mul bound).mono
    (hkernel.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun shift ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity :
    0 ≤ bound * ‖kernel shift‖), pow_two]
  exact mul_le_mul_of_nonneg_right (hbound shift) (norm_nonneg _)

private theorem integrable_phasedShearConvolution (phase : Fin 3)
    (leftCutoff rightCutoff : Plane → ℂ) {left right : Plane → ℂ}
    (hint : Integrable (fun pair : Plane × Plane ↦
      phasedShearSymbol phase leftCutoff rightCutoff pair * (left pair.1 * right pair.2))) :
    Integrable (phasedShearConvolution phase leftCutoff rightCutoff left right) := by
  have hinv : (volume : Measure Plane).IsAddRightInvariant := ⟨fun offset ↦ by
    exact ((measurePreserving_add_right (volume : Measure ℝ) offset.1).prod
      (measurePreserving_add_right (volume : Measure ℝ) offset.2)).map_eq⟩
  let shear := (MeasurableEquiv.shearSubRight Plane).trans MeasurableEquiv.prodComm
  have hpres : MeasurePreserving shear volume volume :=
    measurePreserving_swap.comp (measurePreserving_prod_sub (volume : Measure Plane) volume)
  refine (hpres.integrable_comp_of_integrable hint).integral_prod_right.congr (ae_of_all _ ?_)
  intro output
  apply integral_congr_ae
  filter_upwards with low
  change phasedShearSymbol phase leftCutoff rightCutoff (output - low, low) *
    (left (output - low) * right low) = _
  simp only [phasedShearSymbol, reciprocalShearPhase]
  ring

private noncomputable def pullPlaneLp {map : Plane → EuclideanPlane}
    (hmap : MeasurePreserving map volume volume) : EuclideanPlaneLp →L[ℂ] PlaneLp :=
  (Lp.compMeasurePreservingₗᵢ ℂ map hmap).toContinuousLinearMap

private theorem pullPlaneLp_toLp {map : Plane → EuclideanPlane}
    (hmap : MeasurePreserving map volume volume) {input : EuclideanPlane → ℂ}
    (hinput : MemLp input 2 volume) :
    pullPlaneLp hmap (hinput.toLp _) = (hinput.comp_measurePreserving hmap).toLp _ := rfl

private theorem denseRange_prod_schwartz :
    DenseRange (fun inputs : SchwartzMap EuclideanPlane ℂ × SchwartzMap EuclideanPlane ℂ ↦
      (inputs.1.toLp 2 volume, inputs.2.toLp 2 volume)) := by
  have hdense := SchwartzMap.denseRange_toLpCLM (E := EuclideanPlane) (F := ℂ)
    (p := 2) (μ := volume) ENNReal.ofNat_ne_top
  exact hdense.prodMap hdense

private theorem planeKernel_eq_frequencyPairing (phase : Fin 3)
    (leftCutoff rightCutoff : Plane → ℂ) (line : Plane)
    (hcompact : HasCompactSupport (phasedShearSymbol phase leftCutoff rightCutoff))
    (hsmooth : ContDiff ℝ ∞ (phasedShearSymbol phase leftCutoff rightCutoff))
    {left right leftSpectrum rightSpectrum : Plane → ℂ}
    (hleft : HasPlanarSpectrum left leftSpectrum) (hright : HasPlanarSpectrum right rightSpectrum) :
    (∫ point, inverseShearPhase line point *
        phasedShearConvolution phase leftCutoff rightCutoff leftSpectrum rightSpectrum point) =
      ∫ shift, phasedShearKernel phase leftCutoff rightCutoff shift *
        left (line - shift.1) * right (line - shift.2) := by
  let symbol := phasedShearSymbol phase leftCutoff rightCutoff
  let kernel := phasedShearKernel phase leftCutoff rightCutoff
  obtain ⟨hkernelInt, hinversion⟩ :=
    integrable_phasedShearKernel_and_inversion phase leftCutoff rightCutoff hcompact hsmooth
  have hkernel := memLp_phasedShearKernel phase leftCutoff rightCutoff hkernelInt
  have hsymbol : MemLp symbol 2 volume := hsmooth.continuous.memLp_of_hasCompactSupport hcompact
  let weight (pair : Plane × Plane) := symbol pair *
    (inverseShearPhase line pair.1 * inverseShearPhase line pair.2)
  have hweight : MemLp weight 2 volume := by
    have hphase : Continuous (fun pair : Plane × Plane ↦
        inverseShearPhase line pair.1 * inverseShearPhase line pair.2) := by
      unfold inverseShearPhase
      fun_prop
    refine hsymbol.mono (hsmooth.continuous.mul hphase).aestronglyMeasurable (ae_of_all _ ?_)
    intro pair
    simp only [weight, norm_mul, inverseShearPhase_norm, mul_one, le_refl]
  have hshift := measurePreserving_planeEquiv.comp (measurePreserving_plane_sub_left line)
  let fourier := Lp.fourierTransformₗᵢ EuclideanPlane ℂ
  let pullFrequency := pullPlaneLp measurePreserving_planeEquiv
  let pullPhysical := (pullPlaneLp hshift).comp fourier.symm.toLinearIsometry.toContinuousLinearMap
  let frequency (inputs : EuclideanPlaneLp × EuclideanPlaneLp) :=
    planePairing (hweight.toLp _) (pullFrequency inputs.1, pullFrequency inputs.2)
  let physical (inputs : EuclideanPlaneLp × EuclideanPlaneLp) :=
    planePairing (hkernel.toLp _) (pullPhysical inputs.1, pullPhysical inputs.2)
  have hclosed : IsClosed {inputs | frequency inputs = physical inputs} := by
    apply isClosed_eq
    · exact (continuous_planePairing _).comp
        ((pullFrequency.continuous.comp continuous_fst).prodMk
          (pullFrequency.continuous.comp continuous_snd))
    · exact (continuous_planePairing _).comp
        ((pullPhysical.continuous.comp continuous_fst).prodMk
          (pullPhysical.continuous.comp continuous_snd))
  have hfrequency {first second : EuclideanPlane → ℂ}
      (hfirst : MemLp first 2 volume) (hsecond : MemLp second 2 volume) :
      frequency (hfirst.toLp _, hsecond.toLp _) =
        ∫ point, inverseShearPhase line point * phasedShearConvolution phase leftCutoff rightCutoff
          (first ∘ planeEquiv) (second ∘ planeEquiv) point := by
    have hfirst' := hfirst.comp_measurePreserving measurePreserving_planeEquiv
    have hsecond' := hsecond.comp_measurePreserving measurePreserving_planeEquiv
    have hint := hsymbol.integrable_mul (memLp_mul_coordinates hfirst' hsecond')
    dsimp only [frequency, pullFrequency]
    rw [pullPlaneLp_toLp _ hfirst, pullPlaneLp_toLp _ hsecond,
      planePairing_toLp hweight hfirst' hsecond',
      integral_inverseShearPhase_mul_phasedShearConvolution _ _ _ _ _ _ hint]
    apply integral_congr_ae
    filter_upwards with pair
    unfold weight symbol
    ring
  have hphysical {first second firstSpec secondSpec : EuclideanPlane → ℂ}
      (hfirst : MemLp first 2 volume) (hsecond : MemLp second 2 volume)
      (hfirstSpec : MemLp firstSpec 2 volume) (hsecondSpec : MemLp secondSpec 2 volume)
      (hfirstEq : fourier (hfirst.toLp _) = hfirstSpec.toLp _)
      (hsecondEq : fourier (hsecond.toLp _) = hsecondSpec.toLp _) :
      physical (hfirstSpec.toLp _, hsecondSpec.toLp _) =
        ∫ shift : Plane × Plane, kernel shift * first (planeEquiv (line - shift.1)) *
          second (planeEquiv (line - shift.2)) := by
    change planePairing (hkernel.toLp _) (pullPlaneLp hshift (fourier.symm (hfirstSpec.toLp _)),
      pullPlaneLp hshift (fourier.symm (hsecondSpec.toLp _))) = _
    rw [← hfirstEq, ← hsecondEq, fourier.symm_apply_apply, fourier.symm_apply_apply,
      pullPlaneLp_toLp _ hfirst, pullPlaneLp_toLp _ hsecond,
      planePairing_toLp hkernel (hfirst.comp_measurePreserving hshift)
        (hsecond.comp_measurePreserving hshift)]
    apply integral_congr_ae
    filter_upwards with shift
    simp only [Function.comp_apply, kernel, mul_assoc]
  have heq (inputs : EuclideanPlaneLp × EuclideanPlaneLp) :
      frequency inputs = physical inputs := by
    refine denseRange_prod_schwartz.induction_on inputs hclosed ?_
    rintro ⟨first, second⟩
    change frequency (first.toLp 2 volume, second.toLp 2 volume) =
      physical (first.toLp 2 volume, second.toLp 2 volume)
    have hfirstEq : fourier ((𝓕⁻ first : SchwartzMap EuclideanPlane ℂ).toLp 2 volume) =
        first.toLp 2 volume := by
      change 𝓕 ((𝓕⁻ first : SchwartzMap EuclideanPlane ℂ).toLp 2 volume) = _
      rw [SchwartzMap.toLp_fourier_eq, FourierTransform.fourier_fourierInv_eq]
    have hsecondEq : fourier ((𝓕⁻ second : SchwartzMap EuclideanPlane ℂ).toLp 2 volume) =
        second.toLp 2 volume := by
      change 𝓕 ((𝓕⁻ second : SchwartzMap EuclideanPlane ℂ).toLp 2 volume) = _
      rw [SchwartzMap.toLp_fourier_eq, FourierTransform.fourier_fourierInv_eq]
    change frequency ((first.memLp 2 volume).toLp _, (second.memLp 2 volume).toLp _) =
      physical ((first.memLp 2 volume).toLp _, (second.memLp 2 volume).toLp _)
    rw [hfrequency (first.memLp 2 volume) (second.memLp 2 volume),
      hphysical ((𝓕⁻ first : SchwartzMap EuclideanPlane ℂ).memLp 2 volume)
        ((𝓕⁻ second : SchwartzMap EuclideanPlane ℂ).memLp 2 volume)
        (first.memLp 2 volume) (second.memLp 2 volume) hfirstEq hsecondEq,
      integral_inverseShearPhase_mul_phasedShearConvolution_eq_kernel phase leftCutoff rightCutoff
        (measurePreserving_planeEquiv.integrable_comp_of_integrable first.integrable)
        (measurePreserving_planeEquiv.integrable_comp_of_integrable second.integrable)
        line hkernelInt hinversion]
    apply integral_congr_ae
    filter_upwards with shift
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe]
    simpa only [Function.comp_assoc, MeasurableEquiv.self_comp_symm, Function.comp_id] using
      congrArg₂ (fun firstValue secondValue ↦ kernel shift * firstValue * secondValue)
        (fourierInv_planeEquiv ((first : EuclideanPlane → ℂ) ∘ planeEquiv) (line - shift.1)).symm
        (fourierInv_planeEquiv ((second : EuclideanPlane → ℂ) ∘ planeEquiv) (line - shift.2)).symm
  obtain ⟨hleftInput, hleftSpec, hleftEq⟩ := hleft
  obtain ⟨hrightInput, hrightSpec, hrightEq⟩ := hright
  change MemLp (left ∘ planeEquiv.symm) 2 volume at hleftInput
  change MemLp (right ∘ planeEquiv.symm) 2 volume at hrightInput
  change MemLp (leftSpectrum ∘ planeEquiv.symm) 2 volume at hleftSpec
  change MemLp (rightSpectrum ∘ planeEquiv.symm) 2 volume at hrightSpec
  have hresult := heq (hleftSpec.toLp _, hrightSpec.toLp _)
  rw [hfrequency hleftSpec hrightSpec,
    hphysical hleftInput hrightInput hleftSpec hrightSpec hleftEq hrightEq] at hresult
  simpa only [Function.comp_assoc, MeasurableEquiv.symm_comp_self, Function.comp_id,
    Function.comp_apply, MeasurableEquiv.symm_apply_apply] using hresult

theorem HasPlanarSpectrum.ae_eq_phasedShearKernel (phase : Fin 3)
    {leftCutoff rightCutoff left right leftSpectrum rightSpectrum output : ℝ × ℝ → ℂ}
    (hcompact : HasCompactSupport (phasedShearSymbol phase leftCutoff rightCutoff))
    (hsmooth : ContDiff ℝ ∞ (phasedShearSymbol phase leftCutoff rightCutoff))
    (hleft : HasPlanarSpectrum left leftSpectrum) (hright : HasPlanarSpectrum right rightSpectrum)
    (houtput : HasPlanarSpectrum output
      (phasedShearConvolution phase leftCutoff rightCutoff leftSpectrum rightSpectrum)) :
    output =ᵐ[volume] fun line ↦ ∫ shift, phasedShearKernel phase leftCutoff rightCutoff shift *
      left (line - shift.1) * right (line - shift.2) := by
  let spectrum := phasedShearConvolution phase leftCutoff rightCutoff leftSpectrum rightSpectrum
  have hleftSpec : MemLp (leftSpectrum ∘ planeEquiv.symm) 2 volume := hleft.choose_spec.choose
  have hrightSpec : MemLp (rightSpectrum ∘ planeEquiv.symm) 2 volume := hright.choose_spec.choose
  have hleftMem : MemLp leftSpectrum 2 volume :=
    hleftSpec.comp_measurePreserving measurePreserving_planeEquiv
  have hrightMem : MemLp rightSpectrum 2 volume :=
    hrightSpec.comp_measurePreserving measurePreserving_planeEquiv
  have hsymbol : MemLp (phasedShearSymbol phase leftCutoff rightCutoff) 2 volume :=
    hsmooth.continuous.memLp_of_hasCompactSupport hcompact
  have hint : Integrable spectrum := integrable_phasedShearConvolution phase leftCutoff rightCutoff
    (hsymbol.integrable_mul (memLp_mul_coordinates hleftMem hrightMem))
  obtain ⟨hline, hfreq, htransform⟩ := houtput
  change MemLp (output ∘ planeEquiv.symm) 2 volume at hline
  change MemLp (spectrum ∘ planeEquiv.symm) 2 volume at hfreq
  have hinverse : (𝓕⁻ (hfreq.toLp _) : EuclideanPlaneLp) = hline.toLp _ :=
    (Lp.fourierTransformₗᵢ EuclideanPlane ℂ).symm_apply_eq.mpr htransform.symm
  have heq := hline.coeFn_toLp.symm.trans (hinverse ▸ hfreq.fourierInv_toLp_ae_eq
    ((measurePreserving_planeEquiv.symm planeEquiv).integrable_comp_of_integrable hint))
  filter_upwards [measurePreserving_planeEquiv.quasiMeasurePreserving.ae heq] with line hlineEq
  change output (planeEquiv.symm (planeEquiv line)) = _ at hlineEq
  rw [MeasurableEquiv.symm_apply_apply, fourierInv_planeEquiv] at hlineEq
  exact hlineEq.trans ((integral_congr_ae (ae_of_all _ fun point ↦
    mul_comm (spectrum point) (inverseShearPhase line point))).trans
    (planeKernel_eq_frequencyPairing phase leftCutoff rightCutoff line
      hcompact hsmooth hleft hright))

theorem HasPlanarSpectrum.integral_phasedShearSymbol_eq_kernel (phase : Fin 3)
    (leftCutoff rightCutoff : ℝ × ℝ → ℂ) (line : ℝ × ℝ)
    (hcompact : HasCompactSupport (phasedShearSymbol phase leftCutoff rightCutoff))
    (hsmooth : ContDiff ℝ ∞ (phasedShearSymbol phase leftCutoff rightCutoff))
    {left right leftSpectrum rightSpectrum : ℝ × ℝ → ℂ}
    (hleft : HasPlanarSpectrum left leftSpectrum) (hright : HasPlanarSpectrum right rightSpectrum) :
    let integrand := fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦
      phasedShearSymbol phase leftCutoff rightCutoff pair *
        ((leftSpectrum pair.1 * rightSpectrum pair.2) *
          (inverseShearPhase line pair.1 * inverseShearPhase line pair.2))
    Integrable integrand ∧
      (∫ pair, integrand pair) = ∫ shift, phasedShearKernel phase leftCutoff rightCutoff shift *
        left (line - shift.1) * right (line - shift.2) := by
  have hl : MemLp leftSpectrum 2 volume :=
    hleft.choose_spec.choose.comp_measurePreserving measurePreserving_planeEquiv
  have hr : MemLp rightSpectrum 2 volume :=
    hright.choose_spec.choose.comp_measurePreserving measurePreserving_planeEquiv
  have hsymbol : MemLp (phasedShearSymbol phase leftCutoff rightCutoff) 2 volume :=
    hsmooth.continuous.memLp_of_hasCompactSupport hcompact
  have hs : Integrable (fun pair : Plane × Plane ↦
      phasedShearSymbol phase leftCutoff rightCutoff pair * (leftSpectrum pair.1 *
        rightSpectrum pair.2)) := hsymbol.integrable_mul (memLp_mul_coordinates hl hr)
  refine ⟨?_, ?_⟩
  · have hphase : Continuous (fun pair : Plane × Plane ↦
        inverseShearPhase line pair.1 * inverseShearPhase line pair.2) := by
      unfold inverseShearPhase
      fun_prop
    have hint := hs.mono (hs.aestronglyMeasurable.mul hphase.aestronglyMeasurable)
      (ae_of_all _ fun pair ↦ by
        simp only [Pi.mul_apply, norm_mul, inverseShearPhase_norm, mul_one, le_refl])
    refine hint.congr (ae_of_all _ fun pair ↦ ?_)
    simp only [Pi.mul_apply, mul_assoc]
  · exact (integral_inverseShearPhase_mul_phasedShearConvolution phase _ _ _ _ line hs).symm.trans
      (planeKernel_eq_frequencyPairing phase _ _ line hcompact hsmooth hleft hright)

theorem HasPlanarSpectrum.ae_eq_phasedShearKernel_of_bandCutoffs (phase : Fin 3)
    {leftAngular rightAngular vertical : ℝ → ℝ} {center high low upper : ℝ}
    (hhigh : 0 < high) (hlow : 0 < low)
    (hleft : ContDiff ℝ ∞ leftAngular) (hright : ContDiff ℝ ∞ rightAngular)
    (hvertical : ContDiff ℝ ∞ vertical)
    (hleftSupp : tsupport leftAngular ⊆ Icc (-upper - 1 / 4) (-3 / 4))
    (hrightSupp : tsupport rightAngular ⊆ Icc (-1 / 4) (upper - 3 / 4))
    (hverticalSupp : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4})
    {left right leftSpectrum rightSpectrum output : ℝ × ℝ → ℂ}
    (hleftSpec : HasPlanarSpectrum left leftSpectrum)
    (hrightSpec : HasPlanarSpectrum right rightSpectrum)
    (houtput : HasPlanarSpectrum output (phasedShearConvolution phase
      (shearBandCutoff leftAngular vertical center high)
      (shearBandCutoff rightAngular vertical center low) leftSpectrum rightSpectrum)) :
    output =ᵐ[volume] fun line ↦ ∫ shift, phasedShearKernel phase
      (shearBandCutoff leftAngular vertical center high)
      (shearBandCutoff rightAngular vertical center low) shift *
      left (line - shift.1) * right (line - shift.2) := by
  obtain ⟨hcompact, hsmooth⟩ := hasCompactSupport_contDiff_phasedShearSymbol_of_bandCutoffs
    (center := center) phase hhigh hlow hleft hright hvertical hleftSupp hrightSupp hverticalSupp
  exact HasPlanarSpectrum.ae_eq_phasedShearKernel phase hcompact hsmooth
    hleftSpec hrightSpec houtput

end Erdos352
