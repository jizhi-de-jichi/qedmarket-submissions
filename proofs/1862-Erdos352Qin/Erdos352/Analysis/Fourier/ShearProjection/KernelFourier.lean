module

public import Erdos352.Analysis.Fourier.ShearProjection.BilinearKernel

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

public section

open Function MeasureTheory Set WithLp
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap

namespace Erdos352

private abbrev EuclideanPair := WithLp 2 (ℝ × ℝ)

private abbrev EuclideanPairs := WithLp 2 (EuclideanPair × EuclideanPair)

private def kernelCoordinates : EuclideanPairs ≃L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ EuclideanPair EuclideanPair).trans
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).prodCongr
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ))

private theorem measurePreserving_kernelCoordinates : MeasurePreserving kernelCoordinates :=
  ((WithLp.volume_preserving_ofLp ℝ ℝ).prod (WithLp.volume_preserving_ofLp ℝ ℝ)).comp
    (WithLp.volume_preserving_ofLp EuclideanPair EuclideanPair)

private theorem exp_inner_eq (freq shift : EuclideanPairs) :
    Complex.exp ((2 * Real.pi * ⟪freq, shift⟫ : ℝ) * Complex.I) =
      inverseShearPhase (kernelCoordinates shift).1 (kernelCoordinates freq).1 *
        inverseShearPhase (kernelCoordinates shift).2 (kernelCoordinates freq).2 := by
  rw [inverseShearPhase, inverseShearPhase, ← Complex.exp_add]
  congr 1
  simp only [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
  change (↑(2 * Real.pi * (_ + _)) : ℂ) * Complex.I = _
  simp only [kernelCoordinates, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.prodCongr_apply, WithLp.prodContinuousLinearEquiv_apply]
  push_cast
  ring

private theorem fourierInv_comp_kernelCoordinates (symbol : (ℝ × ℝ) × (ℝ × ℝ) → ℂ)
    (shift : EuclideanPairs) :
    𝓕⁻ (symbol ∘ kernelCoordinates) shift =
      ∫ freq : (ℝ × ℝ) × (ℝ × ℝ), symbol freq *
        (inverseShearPhase (kernelCoordinates shift).1 freq.1 *
          inverseShearPhase (kernelCoordinates shift).2 freq.2) := by
  rw [Real.fourierInv_eq', ← measurePreserving_kernelCoordinates.integral_comp
    kernelCoordinates.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with freq
  rw [exp_inner_eq, smul_eq_mul, mul_comm]
  rfl

theorem hasCompactSupport_contDiff_phasedShearSymbol (phase : Fin 3)
    {leftCutoff rightCutoff : ℝ × ℝ → ℂ}
    (hleftCompact : HasCompactSupport leftCutoff) (hrightCompact : HasCompactSupport rightCutoff)
    (hleftSmooth : ContDiff ℝ ∞ leftCutoff) (hrightSmooth : ContDiff ℝ ∞ rightCutoff)
    (hleftBand : ∀ point ∈ tsupport leftCutoff, point.2 ≠ 0)
    (hrightBand : ∀ point ∈ tsupport rightCutoff, point.2 ≠ 0)
    (hgap : ∀ first ∈ tsupport leftCutoff, ∀ second ∈ tsupport rightCutoff,
      second.1 / second.2 - first.1 / first.2 ≠ 0) :
    HasCompactSupport (phasedShearSymbol phase leftCutoff rightCutoff) ∧
      ContDiff ℝ ∞ (phasedShearSymbol phase leftCutoff rightCutoff) := by
  let symbol := phasedShearSymbol phase leftCutoff rightCutoff
  have hsub : tsupport symbol ⊆ tsupport leftCutoff ×ˢ tsupport rightCutoff := by
    refine closure_minimal ?_ (isClosed_closure.prod isClosed_closure)
    intro pair hpair
    have hleft : leftCutoff pair.1 ≠ 0 := by
      intro hzero
      exact hpair (by simp [symbol, phasedShearSymbol, hzero])
    have hright : rightCutoff pair.2 ≠ 0 := by
      intro hzero
      exact hpair (by simp [symbol, phasedShearSymbol, hzero])
    exact ⟨subset_closure hleft, subset_closure hright⟩
  refine ⟨(hleftCompact.prod hrightCompact).of_isClosed_subset isClosed_closure hsub, ?_⟩
  apply contDiff_iff_contDiffAt.mpr
  intro pair
  by_cases hpair : pair ∈ tsupport symbol
  · obtain ⟨hleft, hright⟩ := hsub hpair
    let gap (entry : (ℝ × ℝ) × (ℝ × ℝ)) := entry.2.1 / entry.2.2 - entry.1.1 / entry.1.2
    let numerator (entry : (ℝ × ℝ) × (ℝ × ℝ)) :=
      ![entry.1.2 + entry.2.2, entry.1.2, entry.2.2] phase
    have hgapSmooth : ContDiffAt ℝ ∞ gap pair := by
      have hfirst : ContDiffAt ℝ ∞ (fun entry : (ℝ × ℝ) × (ℝ × ℝ) ↦
          entry.1.1 / entry.1.2) pair :=
        ContDiffAt.div (by fun_prop) (by fun_prop) (hleftBand pair.1 hleft)
      have hsecond : ContDiffAt ℝ ∞ (fun entry : (ℝ × ℝ) × (ℝ × ℝ) ↦
          entry.2.1 / entry.2.2) pair :=
        ContDiffAt.div (by fun_prop) (by fun_prop) (hrightBand pair.2 hright)
      exact hsecond.sub hfirst
    have hnumSmooth : ContDiffAt ℝ ∞ numerator pair := by
      fin_cases phase
      · change ContDiffAt ℝ ∞ (fun entry : (ℝ × ℝ) × (ℝ × ℝ) ↦ entry.1.2 + entry.2.2) pair
        fun_prop
      · change ContDiffAt ℝ ∞ (fun entry : (ℝ × ℝ) × (ℝ × ℝ) ↦ entry.1.2) pair
        fun_prop
      · change ContDiffAt ℝ ∞ (fun entry : (ℝ × ℝ) × (ℝ × ℝ) ↦ entry.2.2) pair
        fun_prop
    have hgapComplex := Complex.ofRealCLM.contDiff.contDiffAt.comp pair hgapSmooth
    have hnumComplex := Complex.ofRealCLM.contDiff.contDiffAt.comp pair hnumSmooth
    have hgapNe : Complex.ofRealCLM (gap pair) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (hgap _ hleft _ hright)
    have hconst : ContDiffAt ℝ ∞ (fun _ : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (-2 * Real.pi * Complex.I : ℂ)) pair := contDiffAt_const
    have hosc := ((hconst.mul hnumComplex).mul (hgapComplex.inv hgapNe)).cexp
    change ContDiffAt ℝ ∞ (fun entry ↦ (gap entry : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * numerator entry / gap entry) *
      leftCutoff entry.1 * rightCutoff entry.2) pair
    simp only [div_eq_mul_inv]
    exact ((hgapComplex.mul hosc).mul (hleftSmooth.contDiffAt.comp pair
      contDiff_fst.contDiffAt)).mul (hrightSmooth.contDiffAt.comp pair contDiff_snd.contDiffAt)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hpair)

theorem integrable_phasedShearKernel_and_inversion (phase : Fin 3)
    (leftCutoff rightCutoff : ℝ × ℝ → ℂ)
    (hcompact : HasCompactSupport (phasedShearSymbol phase leftCutoff rightCutoff))
    (hsmooth : ContDiff ℝ ∞ (phasedShearSymbol phase leftCutoff rightCutoff)) :
    Integrable (phasedShearKernel phase leftCutoff rightCutoff) ∧
      ∀ pair, phasedShearSymbol phase leftCutoff rightCutoff pair =
        ∫ shift, phasedShearKernel phase leftCutoff rightCutoff shift *
          (inverseShearPhase (-shift.1) pair.1 * inverseShearPhase (-shift.2) pair.2) := by
  let symbol := phasedShearSymbol phase leftCutoff rightCutoff
  have hcompact' : HasCompactSupport (symbol ∘ kernelCoordinates) := by
    change IsCompact (closure (kernelCoordinates.toHomeomorph ⁻¹' support symbol))
    rw [← kernelCoordinates.toHomeomorph.preimage_closure]
    exact kernelCoordinates.toHomeomorph.isCompact_preimage.mpr hcompact
  let schwartz := hcompact'.toSchwartzMap (hsmooth.comp kernelCoordinates.contDiff)
  let kernel := phasedShearKernel phase leftCutoff rightCutoff
  let inverse : 𝓢(EuclideanPairs, ℂ) := 𝓕⁻ schwartz
  have hkernel : (inverse : EuclideanPairs → ℂ) = kernel ∘ kernelCoordinates := by
    change (↑(𝓕⁻ schwartz : 𝓢(EuclideanPairs, ℂ)) : EuclideanPairs → ℂ) = _
    rw [SchwartzMap.fourierInv_coe]
    funext shift
    exact fourierInv_comp_kernelCoordinates symbol shift
  refine ⟨(measurePreserving_kernelCoordinates.integrable_comp_emb
    kernelCoordinates.toHomeomorph.measurableEmbedding).mp (hkernel ▸ inverse.integrable), ?_⟩
  intro pair
  obtain ⟨freq, rfl⟩ := kernelCoordinates.surjective pair
  have hinv : 𝓕 (kernel ∘ kernelCoordinates) freq = symbol (kernelCoordinates freq) := by
    rw [← hkernel, ← SchwartzMap.fourier_coe]
    change (𝓕 (𝓕⁻ schwartz : 𝓢(EuclideanPairs, ℂ)) : 𝓢(EuclideanPairs, ℂ)) freq = _
    rw [FourierTransform.fourier_fourierInv_eq]
    rfl
  change symbol (kernelCoordinates freq) = _
  rw [← hinv, Real.fourier_eq', ← measurePreserving_kernelCoordinates.integral_comp
    kernelCoordinates.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with shift
  rw [show (-2 * Real.pi * ⟪shift, freq⟫ : ℝ) = 2 * Real.pi * ⟪freq, -shift⟫ by
    rw [inner_neg_right, real_inner_comm]; ring,
    exp_inner_eq, smul_eq_mul, mul_comm]
  rw [kernelCoordinates.map_neg]
  rfl

end Erdos352
