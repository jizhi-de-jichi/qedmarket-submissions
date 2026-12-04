module

public import Erdos352.Analysis.Fourier.FrequencyPartition
public import Erdos352.Analysis.Fourier.VerticalCutoff
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform

import Erdos352.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

public section

open Filter MeasureTheory Set
open scoped Convolution FourierTransform RealInnerProductSpace

namespace Real

theorem fourier_add_eq (input : ℝ → ℂ) (freq shift : ℝ) :
    𝓕 input (freq + shift) = 𝓕 (fun ord : ℝ ↦ 𝐞 (-(shift * ord)) • input ord) freq := by
  simp only [fourier_real_eq]
  refine integral_congr_ae (Eventually.of_forall fun ord ↦ ?_)
  dsimp only
  rw [smul_smul, ← fourierChar.map_add_eq_mul]
  exact congrArg (fun angle ↦ 𝐞 angle • input ord) (by ring)

theorem fourierInv_comp_sub_right (spectrum : ℝ → ℂ) (shift ordinate : ℝ) :
    𝓕⁻ (fun freq : ℝ ↦ spectrum (freq - shift)) ordinate =
      𝐞 (shift * ordinate) • 𝓕⁻ spectrum ordinate := by
  rw [fourierInv_eq, fourierInv_eq, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
  rw [← integral_sub_right_eq_self (fun freq : ℝ ↦
    (𝐞 (shift * ordinate) : ℂ) * (𝐞 ⟪freq, ordinate⟫ • spectrum freq)) shift]
  refine integral_congr_ae (Eventually.of_forall fun freq ↦ ?_)
  dsimp only
  rw [← smul_eq_mul, ← Circle.smul_def, smul_smul, ← fourierChar.map_add_eq_mul]
  refine congrArg (fun angle ↦ 𝐞 angle • spectrum (freq - shift)) ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem fourierInv_sum {ι : Type*} (carriers : Finset ι) (spectra : ι → ℝ → ℂ)
    (hspectra : ∀ carrier ∈ carriers, Integrable (spectra carrier)) (ordinate : ℝ) :
    𝓕⁻ (fun freq : ℝ ↦ ∑ carrier ∈ carriers, spectra carrier freq) ordinate =
      ∑ carrier ∈ carriers, 𝓕⁻ (spectra carrier) ordinate := by
  simp_rw [fourierInv_eq, Finset.smul_sum]
  refine integral_finsetSum carriers fun carrier hmem ↦ ?_
  simpa only [inner_neg_right, neg_neg] using
    (fourierIntegral_convergent_iff (-ordinate)).2 (hspectra carrier hmem)

end Real

namespace Erdos352

theorem integrable_fourierChar_smul {input : ℝ → ℂ} (hinput : Integrable input) (shift : ℝ) :
    Integrable (fun ord : ℝ ↦ 𝐞 (shift * ord) • input ord) := by
  refine hinput.mono ?_ (Eventually.of_forall fun ord ↦ le_of_eq (Circle.norm_smul _ _))
  simp only [Circle.smul_def, smul_eq_mul]
  exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_const.mul continuous_id))).aestronglyMeasurable.mul hinput.aestronglyMeasurable

theorem integrable_unitTranslateBump_mul_cutoff {cutoff : ℝ → ℝ} (hcont : Continuous cutoff)
    (scale carrier : ℝ) :
    Integrable (fun freq : ℝ ↦
      (unitTranslateBump freq * cutoff ((freq + carrier) / scale) : ℂ)) := by
  have hcontProd : Continuous (fun freq : ℝ ↦
      (unitTranslateBump freq * cutoff ((freq + carrier) / scale) : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_unitTranslateBump).mul
      (Complex.continuous_ofReal.comp
        (hcont.comp ((continuous_id.add continuous_const).div_const scale)))
  have hsupp : HasCompactSupport (fun freq : ℝ ↦
      (unitTranslateBump freq * cutoff ((freq + carrier) / scale) : ℂ)) := by
    refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun freq hne ↦ ?_) isClosed_Icc)
    have hbump : unitTranslateBump freq ≠ 0 := by
      intro hz
      exact hne (by simp [hz])
    exact support_unitTranslateBump_subset hbump
  exact hcontProd.integrable_of_hasCompactSupport hsupp

theorem integrable_cutoff_mul_unitTranslateBump_sub_mul_fourier {input : ℝ → ℂ}
    (hinput : Integrable input) {cutoff : ℝ → ℝ} (hcont : Continuous cutoff)
    (coarse carrier : ℝ) :
    Integrable (fun freq : ℝ ↦
      (cutoff (freq / coarse) : ℂ) * (unitTranslateBump (freq - carrier) : ℂ) *
        𝓕 input freq) := by
  have hcontFour : Continuous (𝓕 input) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hinput
  have hcontProd : Continuous (fun freq : ℝ ↦
      (cutoff (freq / coarse) : ℂ) * (unitTranslateBump (freq - carrier) : ℂ) *
        𝓕 input freq) :=
    ((Complex.continuous_ofReal.comp (hcont.comp (continuous_id.div_const coarse))).mul
      (Complex.continuous_ofReal.comp
        (continuous_unitTranslateBump.comp (continuous_id.sub continuous_const)))).mul
      hcontFour
  have hsupp : HasCompactSupport (fun freq : ℝ ↦
      (cutoff (freq / coarse) : ℂ) * (unitTranslateBump (freq - carrier) : ℂ) *
        𝓕 input freq) := by
    refine (isCompact_Icc (a := carrier - 1) (b := carrier + 1)).of_isClosed_subset
      isClosed_closure (closure_minimal (fun freq hne ↦ ?_) isClosed_Icc)
    have hbump : unitTranslateBump (freq - carrier) ≠ 0 := by
      intro hz
      exact hne (by simp [hz])
    have hmem := support_unitTranslateBump_subset hbump
    exact ⟨by rw [sub_eq_neg_add]; exact le_sub_iff_add_le.mp hmem.1,
      by rw [add_comm]; exact sub_le_iff_le_add.mp hmem.2⟩
  exact hcontProd.integrable_of_hasCompactSupport hsupp

theorem fourierInv_cutoff_mul_fourier_eq_sum {input : ℝ → ℂ} (hinput : Integrable input)
    {cutoff : ℝ → ℝ} (hcont : Continuous cutoff)
    (hsupp : Function.support cutoff ⊆ Icc (-2) 2)
    {coarse : ℝ} (hcoarse : 0 < coarse) (ordinate : ℝ) :
    𝓕⁻ (fun freq : ℝ ↦ (cutoff (freq / coarse) : ℂ) * 𝓕 input freq) ordinate =
      ∑ carrier ∈ Finset.Icc (-⌊2 * coarse + 1⌋) ⌊2 * coarse + 1⌋,
        𝐞 ((carrier : ℝ) * ordinate) •
          ((𝓕⁻ (fun freq : ℝ ↦
              (unitTranslateBump freq * cutoff ((freq + (carrier : ℝ)) / coarse) : ℂ))) ⋆[
                ContinuousLinearMap.mul ℂ ℂ]
            (fun ord : ℝ ↦ 𝐞 (-((carrier : ℝ) * ord)) • input ord)) ordinate := by
  let carriers : Finset ℤ := Finset.Icc (-⌊2 * coarse + 1⌋) ⌊2 * coarse + 1⌋
  let spectra (carrier : ℤ) (freq : ℝ) : ℂ :=
    (cutoff (freq / coarse) : ℂ) * (unitTranslateBump (freq - (carrier : ℝ)) : ℂ) * 𝓕 input freq
  have hpart : (fun freq : ℝ ↦ (cutoff (freq / coarse) : ℂ) * 𝓕 input freq) =
      fun freq : ℝ ↦ ∑ carrier ∈ carriers, spectra carrier freq := by
    funext freq
    rw [← sum_Icc_floor_ofReal_cutoff_mul_unitTranslateBump_eq hsupp hcoarse freq, Finset.sum_mul]
  rw [hpart, Real.fourierInv_sum carriers spectra
    (fun carrier _ ↦ integrable_cutoff_mul_unitTranslateBump_sub_mul_fourier hinput hcont coarse
      (carrier : ℝ)) ordinate]
  refine Finset.sum_congr rfl fun carrier _ ↦ ?_
  let kernel (ord : ℝ) : ℂ := 𝐞 (-((carrier : ℝ) * ord)) • input ord
  let block (freq : ℝ) : ℂ :=
    (unitTranslateBump freq * cutoff ((freq + (carrier : ℝ)) / coarse) : ℂ)
  let shifted (freq : ℝ) : ℂ := block freq * 𝓕 kernel freq
  have hshift : spectra carrier = fun freq : ℝ ↦ shifted (freq - (carrier : ℝ)) := by
    funext freq
    dsimp only [spectra, shifted, block, kernel]
    rw [sub_add_cancel, ← Real.fourier_add_eq input (freq - (carrier : ℝ)) (carrier : ℝ),
      sub_add_cancel]
    ring
  rw [hshift, Real.fourierInv_comp_sub_right shifted (carrier : ℝ) ordinate]
  congr 1
  have hmul : shifted = fun freq : ℝ ↦ 𝓕 kernel freq * block freq := by
    funext freq
    exact mul_comm _ _
  rw [hmul, Real.fourierInv_mul_fourier_eq_integral
    (integrable_unitTranslateBump_mul_cutoff hcont coarse (carrier : ℝ))
    (by simpa only [neg_mul] using integrable_fourierChar_smul hinput (-(carrier : ℝ))) ordinate,
    convolution_mul_swap]
  refine integral_congr_ae (Eventually.of_forall fun offset ↦ ?_)
  exact mul_comm _ _

theorem ae_verticalFrequencyCutoff_eq_sum {cutoff : ℝ → ℝ} (hcont : Continuous cutoff)
    (hsupp : Function.support cutoff ⊆ Icc (-2) 2)
    {coarse : ℝ} (hcoarse : 0 < coarse) {input : ℝ × ℝ → ℂ} (hinput : Integrable input) :
    ∀ᵐ coord : ℝ ∂volume, ∀ ordinate : ℝ,
      verticalFrequencyCutoff cutoff coarse input (coord, ordinate) =
        ∑ carrier ∈ Finset.Icc (-⌊2 * coarse + 1⌋) ⌊2 * coarse + 1⌋,
          𝐞 ((carrier : ℝ) * ordinate) •
            ((𝓕⁻ (fun freq : ℝ ↦
                (unitTranslateBump freq * cutoff ((freq + (carrier : ℝ)) / coarse) : ℂ))) ⋆[
                  ContinuousLinearMap.mul ℂ ℂ]
              (fun ord : ℝ ↦ 𝐞 (-((carrier : ℝ) * ord)) • input (coord, ord))) ordinate := by
  filter_upwards [hinput.prod_right_ae] with coord hsection ordinate
  exact fourierInv_cutoff_mul_fourier_eq_sum hsection hcont hsupp hcoarse ordinate

end Erdos352
