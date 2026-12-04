module

public import Erdos352.Analysis.Fourier.ShearProjection.Cutoff

import Erdos352.Analysis.Fourier.NonstationaryPhaseIteration
import Erdos352.Analysis.Fourier.ShearProjection.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

public section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace Erdos352

theorem IsShearProjectionCutoff.exists_contDiff_inv_gap_eqOn_tsupport
    {upper : ℝ} {cutoff : ℝ × (ℝ × ℝ) → ℝ} (hcutoff : IsShearProjectionCutoff upper cutoff) :
    ∃ extend : ℝ × (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ extend ∧
      EqOn extend (fun point ↦ (point.1 - point.2.1 / point.2.2)⁻¹) (tsupport cutoff) := by
  obtain ⟨inverse, hdiff, hinverse⟩ :=
    exists_contDiff_eqOn_inv_abs_ge (by norm_num : (0 : ℝ) < 3 / 16)
  let determinant : ℝ × (ℝ × ℝ) → ℝ := fun point ↦ point.1 * point.2.2 - point.2.1
  have hdeterminant : ContDiff ℝ ∞ determinant := by dsimp [determinant]; fun_prop
  refine ⟨fun point ↦ point.2.2 * inverse (determinant point), ?_, ?_⟩
  · exact (contDiff_snd.comp contDiff_snd).mul (hdiff.comp hdeterminant)
  · intro point hp
    obtain ⟨hband, hgap⟩ := hcutoff.2.2.2.2 point hp
    have hxi : point.2.2 ≠ 0 := by
      intro heq
      norm_num [heq] at hband
    have hmul : determinant point = (point.1 - point.2.1 / point.2.2) * point.2.2 := by
      rw [sub_mul, div_mul_cancel₀ _ hxi]
    have habs : (3 : ℝ) / 16 ≤ |determinant point| := calc
      (3 : ℝ) / 16 = (3 / 4) * (1 / 4) := by norm_num
      _ ≤ |point.1 - point.2.1 / point.2.2| * |point.2.2| :=
        mul_le_mul ((le_abs_self _).trans' hgap) hband (by norm_num) (abs_nonneg _)
      _ = |determinant point| := by rw [hmul, abs_mul]
    change point.2.2 * inverse (determinant point) = _
    rw [hinverse habs, hmul]
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hxi, mul_one]

theorem IsShearProjectionCutoff.norm_localizedShearProjectionMultiplier_le
    {upper : ℝ} {cutoff : ℝ × (ℝ × ℝ) → ℝ} (hcutoff : IsShearProjectionCutoff upper cutoff)
    (coord carrier radius : ℝ) (freq : EuclideanSpace ℝ (Fin 2)) :
    ‖localizedShearProjectionMultiplier cutoff coord carrier radius freq‖ ≤ 2 := by
  have hmem := hcutoff.2.2.1 (mem_range_self (f := cutoff)
    (coord, (freq 0 / radius, freq 1 / radius)))
  have hbnd : ‖modulatedShearProjectionMultiplier coord carrier (freq 0, freq 1)‖ ≤ 2 := by
    unfold modulatedShearProjectionMultiplier
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
    norm_num
  unfold localizedShearProjectionMultiplier
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hmem.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hmem.2).trans hbnd

theorem IsShearProjectionCutoff.localizedShearProjectionMultiplier_eq
    {upper : ℝ} {cutoff : ℝ × (ℝ × ℝ) → ℝ} (hcutoff : IsShearProjectionCutoff upper cutoff)
    {coord : ℝ} (hcoord : |coord| ≤ upper) (carrier : ℝ) {radius : ℝ} (hradius : 0 < radius)
    {freq : EuclideanSpace ℝ (Fin 2)} (hband : |freq 1| ∈ Icc (radius / 2) (2 * radius))
    (hratio : freq 0 / freq 1 ∈ Icc (-upper) upper)
    (hgap : coord - freq 0 / freq 1 ∈ Icc 1 upper) :
    localizedShearProjectionMultiplier cutoff coord carrier radius freq =
      modulatedShearProjectionMultiplier coord carrier (freq 0, freq 1) := by
  have hlo : 1 / 2 ≤ |freq 1 / radius| := by
    rw [abs_div, abs_of_pos hradius, le_div_iff₀ hradius]
    linarith [hband.1]
  have hhi : |freq 1 / radius| ≤ 2 := by
    rw [abs_div, abs_of_pos hradius, div_le_iff₀ hradius]
    exact hband.2
  have hscale := div_div_div_cancel_right₀ hradius.ne' (freq 0) (freq 1)
  have hone := hcutoff.2.2.2.1 coord (freq 0 / radius) (freq 1 / radius) hcoord hlo hhi
    (hscale.symm ▸ hratio) (hscale.symm ▸ hgap)
  simp [localizedShearProjectionMultiplier, hone]

theorem IsShearProjectionCutoff.modulatedShearProjection_ae_eq_integral
    {upper : ℝ} {cutoff : ℝ × (ℝ × ℝ) → ℝ} (hcutoff : IsShearProjectionCutoff upper cutoff)
    {input : ℝ × ℝ → ℂ} (hinput : MemLp input 2 volume) {radius : ℝ} (hradius : 0 < radius)
    (hband : VerticallyBandLimited input radius) {left right : Set ℝ}
    (hleft : left ⊆ Icc (-upper) upper) (hright : right ⊆ Icc (-upper) upper)
    (hsep : IsSeparated left right 1 upper) (hsupport : HorizontallySupported input left)
    {coord : ℝ} (hcoord : coord ∈ right) (carrier : ℝ) :
    (fun line : EuclideanSpace ℝ (Fin 2) ↦ modulatedShearProjection coord carrier input
      (line 0, line 1)) =ᵐ[volume] fun line ↦ ∫ offset : EuclideanSpace ℝ (Fin 2),
      (𝓕⁻ (localizedShearProjectionMultiplier cutoff coord carrier radius)) offset *
        shearProjection input ((line - offset) 0, (line - offset) 1) := by
  obtain ⟨spectrum, hbase, hmod, hspec⟩ :=
    exists_hasPlanarSpectrum_modulatedShearProjection_of_isSeparated hinput hradius hband
      hleft hsep hsupport hcoord carrier
  let box : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (2 * radius * (1 + upper))
  have hbox : volume box ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hupper : 0 ≤ upper := (abs_nonneg coord).trans (abs_le.mpr (hright hcoord))
  have hs (freq : EuclideanSpace ℝ (Fin 2)) (hf : spectrum (freq 0, freq 1) ≠ 0) :
      freq ∈ box := by
    obtain ⟨hratio, hb, _⟩ := hspec hf
    have hxi : freq 1 ≠ 0 := by
      intro hz
      have hpos := hb.1
      simp only [hz, abs_zero] at hpos
      linarith
    have htau : ‖freq 0‖ ≤ upper * (2 * radius) := by
      rw [Real.norm_eq_abs, ← div_mul_cancel₀ (freq 0) hxi, abs_mul]
      exact mul_le_mul (abs_le.mpr hratio) hb.2 (abs_nonneg _) hupper
    have hxiNorm : ‖freq 1‖ ≤ 2 * radius := by simpa only [Real.norm_eq_abs] using hb.2
    change dist freq 0 ≤ _
    rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left (by positivity)]
    calc
      _ ≤ (upper * (2 * radius)) ^ 2 + (2 * radius) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hupper (sq_nonneg radius)]
  have hspecLp := hbase.choose_spec.choose
  have hprodLp := hmod.choose_spec.choose
  have hspecInt := memLp_one_iff_integrable.mp (hspecLp.mono_exponent_of_measure_support_ne_top
    (fun freq hf ↦ not_not.mp (mt (hs freq) hf)) hbox (by norm_num))
  have hprodInt := memLp_one_iff_integrable.mp (hprodLp.mono_exponent_of_measure_support_ne_top
    (fun freq hf ↦ by simp [not_not.mp (mt (hs freq) hf)]) hbox (by norm_num))
  refine hbase.ae_eq_integral_of_fourier_eqOn hmod
    (hcutoff.integrable_fourierInv_localizedShearProjectionMultiplier coord carrier hradius.ne')
    hspecInt hprodInt ?_
  rw [hcutoff.fourier_fourierInv_localizedShearProjectionMultiplier coord carrier hradius.ne']
  intro freq hf
  obtain ⟨hratio, hb, hg⟩ := hspec hf
  exact hcutoff.localizedShearProjectionMultiplier_eq
    (abs_le.mpr (hright hcoord)) carrier hradius hb hratio hg

end Erdos352
