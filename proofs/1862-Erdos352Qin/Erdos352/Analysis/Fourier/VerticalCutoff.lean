module

public import Erdos352.Analysis.Fourier.VerticalBand
public import Erdos352.Analysis.Fourier.VerticalEnergy

import Erdos352.Analysis.Fourier.DyadicFrequency
import Erdos352.Analysis.Fourier.VerticalInversion
import Erdos352.Analysis.Integration.LpNorm
import Erdos352.Analysis.Integration.LpSections
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact

public section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal FourierTransform

namespace Erdos352

@[expose] noncomputable def verticalFrequencyCutoff (cutoff : ℝ → ℝ) (radius : ℝ)
    (input : ℝ × ℝ → ℂ) (point : ℝ × ℝ) : ℂ :=
  𝓕⁻ (fun freq : ℝ ↦ (cutoff (freq / radius) : ℂ) *
    verticalFourier input (point.1, freq)) point.2

theorem horizontallySupported_verticalFrequencyCutoff (cutoff : ℝ → ℝ) (radius : ℝ)
    {input : ℝ × ℝ → ℂ} {window : Set ℝ} (hsupport : HorizontallySupported input window) :
    HorizontallySupported (verticalFrequencyCutoff cutoff radius input) window := by
  have hsections : ∀ᵐ coord : ℝ ∂volume,
      ∀ᵐ ord : ℝ ∂volume, coord ∉ window → input (coord, ord) = 0 :=
    ae_ae_of_ae_prod hsupport
  filter_upwards [quasiMeasurePreserving_fst.ae hsections] with point hpoint hnot
  have hzero : (fun ord : ℝ ↦ input (point.1, ord)) =ᵐ[volume] 0 := by
    filter_upwards [hpoint] with ord hord
    exact hord hnot
  have hfourier : ∀ freq : ℝ, verticalFourier input (point.1, freq) = 0 := by
    intro freq
    change 𝓕 (fun ord : ℝ ↦ input (point.1, ord)) freq = 0
    rw [Real.fourier_congr_ae hzero freq]
    simp [Real.fourier_real_eq_integral_exp_smul]
  simp only [verticalFrequencyCutoff, hfourier, mul_zero,
    Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, smul_zero,
    integral_zero]

theorem horizontallySupported_verticalFrequencyCutoff_sub (cutoff : ℝ → ℝ) (index : ℤ)
    {input : ℝ × ℝ → ℂ} {window : Set ℝ} (hsupport : HorizontallySupported input window) :
    HorizontallySupported
      (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ index) input -
        verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (index - 1)) input)
      window :=
  (horizontallySupported_verticalFrequencyCutoff cutoff ((2 : ℝ) ^ index) hsupport).sub
    (horizontallySupported_verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (index - 1)) hsupport)

private lemma verticalFrequencyCutoff_eq_verticalFourierInv (cutoff : ℝ → ℝ) (radius : ℝ)
    (input : ℝ × ℝ → ℂ) :
    verticalFrequencyCutoff cutoff radius input =
      verticalFourierInv (fun point ↦
        (cutoff (point.2 / radius) : ℂ) * verticalFourier input point) := by
  ext point
  rfl

private lemma exists_abs_cutoff_le {cutoff : ℝ → ℝ} (hcont : Continuous cutoff)
    (hsupp : Function.support cutoff ⊆ Icc (-2) 2) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ argument : ℝ, |cutoff argument| ≤ bound := by
  obtain ⟨point, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by norm_num⟩ : (Icc (-2 : ℝ) 2).Nonempty) hcont.abs.continuousOn
  refine ⟨|cutoff point|, abs_nonneg _, fun argument ↦ ?_⟩
  by_cases hzero : cutoff argument = 0
  · simp [hzero]
  · exact hmax (hsupp hzero)

private lemma memLp_cutoff_mul_verticalFourier {cutoff : ℝ → ℝ}
    (hcont : Continuous cutoff) (hsupp : Function.support cutoff ⊆ Icc (-2) 2)
    (radius : ℝ) {input : ℝ × ℝ → ℂ}
    (hinput1 : MemLp input 1 volume) (hinput2 : MemLp input 2 volume) :
    MemLp (fun point : ℝ × ℝ ↦
      (cutoff (point.2 / radius) : ℂ) * verticalFourier input point) 2 volume := by
  have hvf : MemLp (verticalFourier input) 2 volume :=
    memLp_verticalFourier hinput2 (memLp_one_iff_integrable.mp hinput1)
  obtain ⟨bound, _, hbound⟩ := exists_abs_cutoff_le hcont hsupp
  have hmeas : AEStronglyMeasurable (fun point : ℝ × ℝ ↦
      (cutoff (point.2 / radius) : ℂ) * verticalFourier input point) volume :=
    ((Complex.continuous_ofReal.measurable.comp
      (hcont.measurable.comp (measurable_snd.div_const radius))).aestronglyMeasurable).mul
      hvf.aestronglyMeasurable
  refine (hvf.norm.const_mul bound).mono' hmeas ?_
  filter_upwards with point
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _)

private lemma ae_integrable_cutoff_mul_verticalFourier {cutoff : ℝ → ℝ}
    (hcont : Continuous cutoff) (hsupp : Function.support cutoff ⊆ Icc (-2) 2)
    {radius : ℝ} (hradius : 0 < radius) {input : ℝ × ℝ → ℂ}
    (hinput1 : MemLp input 1 volume) (hinput2 : MemLp input 2 volume) :
    ∀ᵐ coord : ℝ ∂volume, Integrable (fun freq : ℝ ↦
      (cutoff (freq / radius) : ℂ) * verticalFourier input (coord, freq)) := by
  have hmem := memLp_cutoff_mul_verticalFourier hcont hsupp radius hinput1 hinput2
  filter_upwards [hmem.prod_right_ae_two] with coord hcoord
  let band : Set ℝ := Icc (-(2 * radius)) (2 * radius)
  have hband : MeasurableSet band := measurableSet_Icc
  let : IsFiniteMeasure (volume.restrict band) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hon : IntegrableOn (fun freq : ℝ ↦
      (cutoff (freq / radius) : ℂ) * verticalFourier input (coord, freq)) band :=
    (hcoord.restrict band).integrable (by norm_num)
  have heq : band.indicator (fun freq : ℝ ↦
      (cutoff (freq / radius) : ℂ) * verticalFourier input (coord, freq)) =
      fun freq : ℝ ↦ (cutoff (freq / radius) : ℂ) * verticalFourier input (coord, freq) := by
    refine indicator_eq_self.mpr fun freq hne ↦ ?_
    have hsup : cutoff (freq / radius) ≠ 0 := by
      intro hz
      exact hne (by simp [hz])
    have habs : |freq / radius| ≤ 2 := abs_le.mpr (hsupp hsup)
    rw [abs_div, abs_of_pos hradius, div_le_iff₀ hradius] at habs
    exact abs_le.mp habs
  simpa only [heq] using hon.integrable_indicator hband

theorem hasVerticalSpectrum_verticalFrequencyCutoff {cutoff : ℝ → ℝ}
    (hcont : Continuous cutoff) (hsupp : Function.support cutoff ⊆ Icc (-2) 2)
    {radius : ℝ} (hradius : 0 < radius) {input : ℝ × ℝ → ℂ}
    (hinput1 : MemLp input 1 volume) (hinput2 : MemLp input 2 volume) :
    HasVerticalSpectrum (verticalFrequencyCutoff cutoff radius input)
      (fun point : ℝ × ℝ ↦ (cutoff (point.2 / radius) : ℂ) * verticalFourier input point) := by
  rw [verticalFrequencyCutoff_eq_verticalFourierInv]
  exact hasVerticalSpectrum_verticalFourierInv_of_ae_integrable
    (memLp_cutoff_mul_verticalFourier hcont hsupp radius hinput1 hinput2)
    (ae_integrable_cutoff_mul_verticalFourier hcont hsupp hradius hinput1 hinput2)

theorem memLp_verticalFrequencyCutoff {cutoff : ℝ → ℝ}
    (hcont : Continuous cutoff) (hsupp : Function.support cutoff ⊆ Icc (-2) 2)
    {radius : ℝ} (hradius : 0 < radius) {input : ℝ × ℝ → ℂ}
    (hinput1 : MemLp input 1 volume) (hinput2 : MemLp input 2 volume) :
    MemLp (verticalFrequencyCutoff cutoff radius input) 2 volume := by
  rw [verticalFrequencyCutoff_eq_verticalFourierInv]
  exact memLp_verticalFourierInv_of_ae_integrable
    (memLp_cutoff_mul_verticalFourier hcont hsupp radius hinput1 hinput2)
    (ae_integrable_cutoff_mul_verticalFourier hcont hsupp hradius hinput1 hinput2)

private lemma cutoff_zpow_sub_eq_zero_of_notMem {cutoff : ℝ → ℝ}
    (hsupp : Function.support cutoff ⊆ Icc (-2) 2)
    (hone : Set.EqOn cutoff (fun _ ↦ 1) (Icc (-1) 1))
    {frequency : ℝ} {index : ℤ}
    (hnot : |frequency| ∉ Icc ((2 : ℝ) ^ index / 2) (2 * (2 : ℝ) ^ index)) :
    cutoff (frequency / (2 : ℝ) ^ index) -
      cutoff (frequency / (2 : ℝ) ^ (index - 1)) = 0 := by
  have hpow_pos : ∀ scale : ℤ, (0 : ℝ) < (2 : ℝ) ^ scale := fun scale ↦ zpow_pos two_pos scale
  have hpow_le : (2 : ℝ) ^ (index - 1) ≤ (2 : ℝ) ^ index :=
    zpow_le_zpow_right₀ one_le_two (by omega)
  have hhalf : (2 : ℝ) ^ index / 2 = (2 : ℝ) ^ (index - 1) := by
    rw [div_eq_mul_inv, ← zpow_sub_one₀ two_ne_zero]
  have hmem_one : ∀ {scale : ℤ}, |frequency| ≤ (2 : ℝ) ^ scale →
      cutoff (frequency / (2 : ℝ) ^ scale) = 1 := by
    intro scale hle
    refine hone (abs_le.mp ?_)
    rw [abs_div, abs_of_pos (hpow_pos scale)]
    exact (div_le_one (hpow_pos scale)).mpr hle
  have hnot_mem_two : ∀ {scale : ℤ}, 2 * (2 : ℝ) ^ scale < |frequency| →
      cutoff (frequency / (2 : ℝ) ^ scale) = 0 := by
    intro scale hlt
    by_contra hzero
    have habs : |frequency / (2 : ℝ) ^ scale| ≤ 2 := abs_le.mpr (hsupp hzero)
    rw [abs_div, abs_of_pos (hpow_pos scale), div_le_iff₀ (hpow_pos scale)] at habs
    linarith
  rw [mem_Icc, not_and_or, not_le, not_le, hhalf] at hnot
  rcases hnot with hlt | hgt
  · rw [hmem_one hlt.le, hmem_one (hlt.le.trans hpow_le), sub_self]
  · have hgt' : 2 * (2 : ℝ) ^ (index - 1) < |frequency| :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_le zero_le_two) hgt
    rw [hnot_mem_two hgt, hnot_mem_two hgt', sub_zero]

theorem verticallyBandLimited_verticalFrequencyCutoff_sub {cutoff : ℝ → ℝ}
    (hcont : Continuous cutoff) (hsupp : Function.support cutoff ⊆ Icc (-2) 2)
    (hone : Set.EqOn cutoff (fun _ ↦ 1) (Icc (-1) 1)) {input : ℝ × ℝ → ℂ}
    (hinput1 : MemLp input 1 volume) (hinput2 : MemLp input 2 volume) (index : ℤ) :
    VerticallyBandLimited
      (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ index) input -
        verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (index - 1)) input)
      ((2 : ℝ) ^ index) := by
  let spectrum (point : ℝ × ℝ) : ℂ :=
    (cutoff (point.2 / (2 : ℝ) ^ index) : ℂ) * verticalFourier input point -
      (cutoff (point.2 / (2 : ℝ) ^ (index - 1)) : ℂ) * verticalFourier input point
  have hspecL2 : MemLp spectrum 2 volume :=
    (memLp_cutoff_mul_verticalFourier hcont hsupp _ hinput1 hinput2).sub
      (memLp_cutoff_mul_verticalFourier hcont hsupp _ hinput1 hinput2)
  have hrel : HasVerticalSpectrum
      (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ index) input -
        verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (index - 1)) input) spectrum :=
    (hasVerticalSpectrum_verticalFrequencyCutoff hcont hsupp (zpow_pos two_pos index)
      hinput1 hinput2).sub
      (hasVerticalSpectrum_verticalFrequencyCutoff hcont hsupp (zpow_pos two_pos (index - 1))
        hinput1 hinput2)
  refine ⟨spectrum, hspecL2, hrel, ae_of_all _ fun point hnot ↦ ?_⟩
  have hdiff := cutoff_zpow_sub_eq_zero_of_notMem hsupp hone hnot
  dsimp only [spectrum]
  rw [← sub_mul, ← Complex.ofReal_sub, hdiff, Complex.ofReal_zero, zero_mul]

private lemma eLpNorm_verticalFrequencyCutoff_sub_eq {cutoff : ℝ → ℝ}
    (hcont : Continuous cutoff) (hsupp : Function.support cutoff ⊆ Icc (-2) 2)
    {input : ℝ × ℝ → ℂ} (hinput1 : MemLp input 1 volume) (hinput2 : MemLp input 2 volume)
    (index : ℤ) :
    eLpNorm (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ index) input - input) 2 volume =
      eLpNorm (fun point : ℝ × ℝ ↦
        ((cutoff (point.2 / (2 : ℝ) ^ index) : ℂ) - 1) * verticalFourier input point) 2 volume := by
  have hint := memLp_one_iff_integrable.mp hinput1
  have hL := memLp_verticalFrequencyCutoff hcont hsupp (zpow_pos two_pos index) hinput1 hinput2
  have hspecL := hasVerticalSpectrum_verticalFrequencyCutoff hcont hsupp
    (zpow_pos two_pos index) hinput1 hinput2
  have hspecIn := hasVerticalSpectrum_verticalFourier hinput2 hint
  have hsub := hspecL.sub hspecIn
  have hspecEq : (fun point : ℝ × ℝ ↦
      (cutoff (point.2 / (2 : ℝ) ^ index) : ℂ) * verticalFourier input point) -
      verticalFourier input =
      fun point : ℝ × ℝ ↦ ((cutoff (point.2 / (2 : ℝ) ^ index) : ℂ) - 1) *
        verticalFourier input point := by
    funext point
    simp only [Pi.sub_apply]
    ring
  rw [hspecEq] at hsub
  have hmemSub : MemLp (fun point : ℝ × ℝ ↦
      ((cutoff (point.2 / (2 : ℝ) ^ index) : ℂ) - 1) * verticalFourier input point) 2 volume := by
    rw [← hspecEq]
    exact (memLp_cutoff_mul_verticalFourier hcont hsupp _ hinput1 hinput2).sub
      (memLp_verticalFourier hinput2 hint)
  exact (hsub.eLpNorm_eq (hL.sub hinput2).aestronglyMeasurable
    hmemSub.aestronglyMeasurable).symm

private lemma tendsto_two_zpow_atTop :
    Tendsto (fun index : ℤ ↦ (2 : ℝ) ^ index) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro bound
  obtain ⟨n, hn⟩ := exists_nat_gt bound
  refine ⟨(n : ℤ), fun index hindex ↦ ?_⟩
  have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ index := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ one_le_two hindex
  linarith

theorem tendsto_eLpNorm_verticalFrequencyCutoff_sub_atTop {cutoff : ℝ → ℝ}
    (hcont : Continuous cutoff) (hsupp : Function.support cutoff ⊆ Icc (-2) 2)
    (hone : Set.EqOn cutoff (fun _ ↦ 1) (Icc (-1) 1)) {input : ℝ × ℝ → ℂ}
    (hinput1 : MemLp input 1 volume) (hinput2 : MemLp input 2 volume) :
    Tendsto (fun index : ℤ ↦
      eLpNorm (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ index) input - input) 2 volume)
      atTop (𝓝 0) := by
  have hint := memLp_one_iff_integrable.mp hinput1
  have hvf := memLp_verticalFourier hinput2 hint
  obtain ⟨bound, hbound_nonneg, hbound⟩ := exists_abs_cutoff_le hcont hsupp
  let integrand (index : ℤ) (point : ℝ × ℝ) : ℝ≥0∞ :=
    ‖((cutoff (point.2 / (2 : ℝ) ^ index) : ℂ) - 1) * verticalFourier input point‖ₑ ^ 2
  let dom (point : ℝ × ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal ((bound + 1) ^ 2) * ‖verticalFourier input point‖ₑ ^ 2
  have hmeas (index : ℤ) : AEMeasurable (integrand index) volume := by
    have hm : AEMeasurable (fun point : ℝ × ℝ ↦
        ((cutoff (point.2 / (2 : ℝ) ^ index) : ℂ) - 1) *
          verticalFourier input point) volume :=
      (((Complex.continuous_ofReal.measurable.comp
        (hcont.measurable.comp (measurable_snd.div_const _))).sub_const 1).aemeasurable).mul
        hvf.aemeasurable
    exact hm.enorm.pow_const 2
  have hle (index : ℤ) : ∀ᵐ point : ℝ × ℝ ∂volume, integrand index point ≤ dom point := by
    filter_upwards with point
    have hnorm : ‖(cutoff (point.2 / (2 : ℝ) ^ index) : ℂ) - 1‖ ≤ bound + 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (hbound _) (by norm_num))
    calc
      integrand index point =
          ‖(cutoff (point.2 / (2 : ℝ) ^ index) : ℂ) - 1‖ₑ ^ 2 *
            ‖verticalFourier input point‖ₑ ^ 2 := by
        simp only [integrand, enorm_mul, mul_pow]
      _ ≤ ENNReal.ofReal ((bound + 1) ^ 2) * ‖verticalFourier input point‖ₑ ^ 2 := by
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
  have hfin : (∫⁻ point, dom point) ≠ ∞ := by
    have hvf_sq : (∫⁻ point, ‖verticalFourier input point‖ₑ ^ 2) =
        eLpNorm (verticalFourier input) 2 volume ^ 2 :=
      lintegral_sq_enorm_eq_eLpNorm_sq hvf.aestronglyMeasurable
    rw [lintegral_const_mul'' _ (hvf.aemeasurable.enorm.pow_const 2), hvf_sq]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hvf.eLpNorm_lt_top)).ne
  have hlim : ∀ᵐ point : ℝ × ℝ ∂volume,
      Tendsto (fun index : ℤ ↦ integrand index point) atTop (𝓝 0) := by
    refine ae_of_all _ fun point ↦ ?_
    have hev : ∀ᶠ index : ℤ in atTop, integrand index point = 0 := by
      filter_upwards [tendsto_two_zpow_atTop.eventually_ge_atTop |point.2|] with index hlePow
      have hpos : (0 : ℝ) < (2 : ℝ) ^ index := zpow_pos two_pos index
      have hmem : point.2 / (2 : ℝ) ^ index ∈ Icc (-1) 1 := by
        refine abs_le.mp ?_
        rw [abs_div, abs_of_pos hpos]
        exact (div_le_one hpos).mpr hlePow
      simp only [integrand, hone hmem, Complex.ofReal_one, sub_self, zero_mul, enorm_zero,
        zero_pow two_ne_zero]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hlint := tendsto_lintegral_filter_of_dominated_convergence' dom
    (Eventually.of_forall hmeas) (Eventually.of_forall hle) hfin hlim
  simp only [lintegral_zero] at hlint
  have hrpow := hlint.ennrpow_const (1 / 2 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hrpow
  refine hrpow.congr fun index ↦ ?_
  rw [eLpNorm_verticalFrequencyCutoff_sub_eq hcont hsupp hinput1 hinput2 index]
  have hsq : (∫⁻ point, integrand index point) =
      eLpNorm (fun point : ℝ × ℝ ↦
        ((cutoff (point.2 / (2 : ℝ) ^ index) : ℂ) - 1) *
          verticalFourier input point) 2 volume ^ 2 := by
    refine lintegral_sq_enorm_eq_eLpNorm_sq ?_
    exact (((Complex.continuous_ofReal.measurable.comp
      (hcont.measurable.comp (measurable_snd.div_const _))).sub_const 1).aestronglyMeasurable).mul
      hvf.aestronglyMeasurable
  rw [hsq, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

theorem tendsto_eLpNorm_verticalFrequencyCutoff_atBot {cutoff : ℝ → ℝ}
    (hcont : Continuous cutoff) (hsupp : Function.support cutoff ⊆ Icc (-2) 2)
    {input : ℝ × ℝ → ℂ} (hinput1 : MemLp input 1 volume) (hinput2 : MemLp input 2 volume) :
    Tendsto (fun index : ℤ ↦
      eLpNorm (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ index) input) 2 volume)
      atBot (𝓝 0) := by
  have hint := memLp_one_iff_integrable.mp hinput1
  have hvf := memLp_verticalFourier hinput2 hint
  obtain ⟨bound, hbound_nonneg, hbound⟩ := exists_abs_cutoff_le hcont hsupp
  let integrand (index : ℤ) (point : ℝ × ℝ) : ℝ≥0∞ :=
    ‖(cutoff (point.2 / (2 : ℝ) ^ index) : ℂ) * verticalFourier input point‖ₑ ^ 2
  let dom (point : ℝ × ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (bound ^ 2) * ‖verticalFourier input point‖ₑ ^ 2
  have hmeas (index : ℤ) : AEMeasurable (integrand index) volume :=
    (memLp_cutoff_mul_verticalFourier hcont hsupp ((2 : ℝ) ^ index)
      hinput1 hinput2).aemeasurable.enorm.pow_const 2
  have hle (index : ℤ) : ∀ᵐ point : ℝ × ℝ ∂volume, integrand index point ≤ dom point := by
    filter_upwards with point
    calc
      integrand index point =
          ‖(cutoff (point.2 / (2 : ℝ) ^ index) : ℂ)‖ₑ ^ 2 *
            ‖verticalFourier input point‖ₑ ^ 2 := by
        simp only [integrand, enorm_mul, mul_pow]
      _ ≤ ENNReal.ofReal (bound ^ 2) * ‖verticalFourier input point‖ₑ ^ 2 := by
        gcongr
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hbound _) 2)
  have hfin : (∫⁻ point, dom point) ≠ ∞ := by
    have hvf_sq : (∫⁻ point, ‖verticalFourier input point‖ₑ ^ 2) =
        eLpNorm (verticalFourier input) 2 volume ^ 2 :=
      lintegral_sq_enorm_eq_eLpNorm_sq hvf.aestronglyMeasurable
    rw [lintegral_const_mul'' _ (hvf.aemeasurable.enorm.pow_const 2), hvf_sq]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hvf.eLpNorm_lt_top)).ne
  have hneZero : ∀ᵐ point : ℝ × ℝ ∂volume, point.2 ≠ 0 := by
    change volume ({point : ℝ × ℝ | ¬ point.2 ≠ 0}) = 0
    have hset : {point : ℝ × ℝ | ¬ point.2 ≠ 0} = (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' {0} := by
      ext point
      simp
    rw [hset]
    exact quasiMeasurePreserving_snd.preimage_null Real.volume_singleton
  have hlim : ∀ᵐ point : ℝ × ℝ ∂volume,
      Tendsto (fun index : ℤ ↦ integrand index point) atBot (𝓝 0) := by
    filter_upwards [hneZero] with point hpt
    have hpow : Tendsto (fun index : ℤ ↦ (2 : ℝ) ^ (-index)) atBot atTop :=
      tendsto_two_zpow_atTop.comp tendsto_neg_atBot_atTop
    have hbound_ev : ∀ᶠ index : ℤ in atBot, 2 / |point.2| < (2 : ℝ) ^ (-index) :=
      hpow.eventually_gt_atTop (2 / |point.2|)
    have hev : ∀ᶠ index : ℤ in atBot, integrand index point = 0 := by
      filter_upwards [hbound_ev] with index hlt
      have hpos : (0 : ℝ) < (2 : ℝ) ^ index := zpow_pos two_pos index
      have hgt : 2 < |point.2 / (2 : ℝ) ^ index| := by
        rw [abs_div, abs_of_pos hpos, div_eq_mul_inv, ← zpow_neg]
        exact (div_lt_iff₀' (abs_pos.mpr hpt)).mp hlt
      have hzero : cutoff (point.2 / (2 : ℝ) ^ index) = 0 := by
        by_contra hne
        have habs : |point.2 / (2 : ℝ) ^ index| ≤ 2 := abs_le.mpr (hsupp hne)
        linarith
      simp only [integrand, hzero, Complex.ofReal_zero, zero_mul, enorm_zero,
        zero_pow two_ne_zero]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hlint := tendsto_lintegral_filter_of_dominated_convergence' dom
    (Eventually.of_forall hmeas) (Eventually.of_forall hle) hfin hlim
  simp only [lintegral_zero] at hlint
  have hrpow := hlint.ennrpow_const (1 / 2 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hrpow
  refine hrpow.congr fun index ↦ ?_
  have hL := memLp_verticalFrequencyCutoff hcont hsupp (zpow_pos two_pos index) hinput1 hinput2
  have hspecL := hasVerticalSpectrum_verticalFrequencyCutoff hcont hsupp
    (zpow_pos two_pos index) hinput1 hinput2
  have hspecMem := memLp_cutoff_mul_verticalFourier hcont hsupp ((2 : ℝ) ^ index) hinput1 hinput2
  have heqNorm : eLpNorm (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ index) input) 2 volume =
      eLpNorm (fun point : ℝ × ℝ ↦
        (cutoff (point.2 / (2 : ℝ) ^ index) : ℂ) * verticalFourier input point) 2 volume :=
    (hspecL.eLpNorm_eq hL.aestronglyMeasurable hspecMem.aestronglyMeasurable).symm
  rw [heqNorm, lintegral_sq_enorm_eq_eLpNorm_sq hspecMem.aestronglyMeasurable,
    ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

theorem tsum_eLpNorm_verticalFrequencyCutoff_sub_sq_mul_weight_le
    (cutoff : ℝ → ℝ) (hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cutoff)
    (hcutoff : Function.support cutoff ⊆ Icc (-2) 2)
    (hone : Set.EqOn cutoff (fun _ ↦ 1) (Icc (-1) 1)) :
    ∃ constant : ℝ≥0∞, constant < ∞ ∧ ∀ input : ℝ × ℝ → ℂ,
      MemLp input 1 volume → MemLp input 2 volume →
      (∑' index : ℤ, ENNReal.ofReal (verticalFrequencyWeight (2 ^ index)) *
        eLpNorm (verticalFrequencyCutoff cutoff (2 ^ index) input -
          verticalFrequencyCutoff cutoff (2 ^ (index - 1)) input) 2 volume ^ 2) ≤
        constant * verticalEnergy 1 1 input := by
  have hcont : Continuous cutoff := hsmooth.continuous
  obtain ⟨bound, hbound_nonneg, hbound⟩ := exists_abs_cutoff_le hcont hcutoff
  let c : ℝ := 3 * (2 : ℝ) ^ (1 / 100 : ℝ) * (2 * bound) ^ 2
  refine ⟨ENNReal.ofReal c, ENNReal.ofReal_lt_top, fun input hinput1 hinput2 ↦ ?_⟩
  have hint := memLp_one_iff_integrable.mp hinput1
  have hvf := memLp_verticalFourier hinput2 hint
  let term (index : ℤ) (point : ℝ × ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (verticalFrequencyWeight ((2 : ℝ) ^ index) *
      |cutoff (point.2 / (2 : ℝ) ^ index) -
        cutoff (point.2 / (2 : ℝ) ^ (index - 1))| ^ 2) *
      ‖verticalFourier input point‖ₑ ^ 2
  have hterm_meas (index : ℤ) : AEMeasurable (term index) volume := by
    have hm : Measurable (fun point : ℝ × ℝ ↦
        ENNReal.ofReal (verticalFrequencyWeight ((2 : ℝ) ^ index) *
          |cutoff (point.2 / (2 : ℝ) ^ index) -
            cutoff (point.2 / (2 : ℝ) ^ (index - 1))| ^ 2)) :=
      ((continuous_abs.measurable.comp
        ((hcont.measurable.comp (measurable_snd.div_const _)).sub
          (hcont.measurable.comp (measurable_snd.div_const _)))).pow_const 2 |>.const_mul
        _).ennreal_ofReal
    exact hm.aemeasurable.mul (hvf.aemeasurable.enorm.pow_const 2)
  have hslice (index : ℤ) :
      ENNReal.ofReal (verticalFrequencyWeight ((2 : ℝ) ^ index)) *
        eLpNorm (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ index) input -
          verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (index - 1)) input) 2 volume ^ 2 =
        ∫⁻ point, term index point := by
    let spec (point : ℝ × ℝ) : ℂ :=
      (cutoff (point.2 / (2 : ℝ) ^ index) : ℂ) * verticalFourier input point -
        (cutoff (point.2 / (2 : ℝ) ^ (index - 1)) : ℂ) * verticalFourier input point
    have hL1 := memLp_verticalFrequencyCutoff hcont hcutoff (zpow_pos two_pos index)
      hinput1 hinput2
    have hL0 := memLp_verticalFrequencyCutoff hcont hcutoff (zpow_pos two_pos (index - 1))
      hinput1 hinput2
    have hspec1 := hasVerticalSpectrum_verticalFrequencyCutoff hcont hcutoff
      (zpow_pos two_pos index) hinput1 hinput2
    have hspec0 := hasVerticalSpectrum_verticalFrequencyCutoff hcont hcutoff
      (zpow_pos two_pos (index - 1)) hinput1 hinput2
    have hspecMem : MemLp spec 2 volume :=
      (memLp_cutoff_mul_verticalFourier hcont hcutoff _ hinput1 hinput2).sub
        (memLp_cutoff_mul_verticalFourier hcont hcutoff _ hinput1 hinput2)
    have heqNorm : eLpNorm (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ index) input -
        verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (index - 1)) input) 2 volume =
        eLpNorm spec 2 volume :=
      ((hspec1.sub hspec0).eLpNorm_eq (hL1.sub hL0).aestronglyMeasurable
        hspecMem.aestronglyMeasurable).symm
    rw [heqNorm, ← lintegral_sq_enorm_eq_eLpNorm_sq hspecMem.aestronglyMeasurable,
      ← lintegral_const_mul'' _ (hspecMem.aemeasurable.enorm.pow_const 2)]
    refine lintegral_congr fun point ↦ ?_
    have hw_nonneg : 0 ≤ verticalFrequencyWeight ((2 : ℝ) ^ index) :=
      verticalFrequencyWeight_nonneg (zpow_pos two_pos index).le
    have hspec_eq : spec point =
        ((cutoff (point.2 / (2 : ℝ) ^ index) -
          cutoff (point.2 / (2 : ℝ) ^ (index - 1)) : ℝ) : ℂ) *
          verticalFourier input point := by
      dsimp only [spec]
      rw [Complex.ofReal_sub, sub_mul]
    rw [hspec_eq, enorm_mul, mul_pow, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), ← mul_assoc, ← ENNReal.ofReal_mul hw_nonneg]
  calc
    (∑' index : ℤ, ENNReal.ofReal (verticalFrequencyWeight ((2 : ℝ) ^ index)) *
        eLpNorm (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ index) input -
          verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (index - 1)) input) 2 volume ^ 2)
        = ∑' index : ℤ, ∫⁻ point, term index point := tsum_congr hslice
    _ = ∫⁻ point, ∑' index : ℤ, term index point := (lintegral_tsum hterm_meas).symm
    _ ≤ ∫⁻ point, ENNReal.ofReal c * ENNReal.ofReal (verticalFrequencyWeight |point.2|) *
          ‖verticalFourier input point‖ₑ ^ 2 := by
        refine lintegral_mono fun point ↦ ?_
        have hsum : (∑' index : ℤ, term index point) =
            (∑' index : ℤ, ENNReal.ofReal (verticalFrequencyWeight ((2 : ℝ) ^ index) *
              |cutoff (point.2 / (2 : ℝ) ^ index) -
                cutoff (point.2 / (2 : ℝ) ^ (index - 1))| ^ 2)) *
              ‖verticalFourier input point‖ₑ ^ 2 := by
          simpa only [term] using ENNReal.tsum_mul_right
        rw [hsum]
        gcongr
        exact tsum_ofReal_verticalFrequencyWeight_mul_sub_sq_le hone hcutoff hbound_nonneg hbound
          point.2
    _ = ENNReal.ofReal c * verticalEnergy 1 1 input := by
        have hmeas_en : AEMeasurable (fun point : ℝ × ℝ ↦
            ENNReal.ofReal (verticalFrequencyWeight (1 * |point.2| / 1) *
              ‖verticalFourier input point‖ ^ 2)) volume :=
          ((measurable_verticalFrequencyWeight.comp
            (((continuous_abs.measurable.comp measurable_snd).const_mul 1).div_const
              1)).aemeasurable.mul
            (hvf.aemeasurable.norm.pow_const 2)).ennreal_ofReal
        rw [verticalEnergy, ← lintegral_const_mul'' _ hmeas_en]
        refine lintegral_congr fun point ↦ ?_
        rw [one_mul, div_one, mul_assoc,
          ENNReal.ofReal_mul (verticalFrequencyWeight_nonneg (abs_nonneg _)),
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end Erdos352
