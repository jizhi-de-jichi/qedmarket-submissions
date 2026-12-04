/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.InversionDerivative

import Erdos352.Analysis.Calculus.CompactDerivativeBounds
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

open MeasureTheory
open scoped ContDiff FourierTransform

namespace Erdos352

@[expose] noncomputable def frequencyBlockSymbol (cutoff bump : ℝ → ℝ)
    (scale carrier frequency : ℝ) : ℝ :=
  bump frequency * cutoff ((frequency + carrier) / scale)

@[simp]
theorem frequencyBlockSymbol_apply (cutoff bump : ℝ → ℝ) (scale carrier frequency : ℝ) :
    frequencyBlockSymbol cutoff bump scale carrier frequency =
      bump frequency * cutoff ((frequency + carrier) / scale) := rfl

theorem support_frequencyBlockSymbol_subset (cutoff bump : ℝ → ℝ) (scale carrier : ℝ) :
    Function.support (frequencyBlockSymbol cutoff bump scale carrier) ⊆ Function.support bump := by
  intro frequency hmem
  simp only [Function.mem_support, ne_eq, frequencyBlockSymbol_apply, mul_eq_zero, not_or] at hmem
  exact hmem.1

theorem contDiff_frequencyBlockSymbol {cutoff bump : ℝ → ℝ} {N : ℕ∞}
    (hcutoff : ContDiff ℝ N cutoff) (hbump : ContDiff ℝ N bump) (scale carrier : ℝ) :
    ContDiff ℝ N (frequencyBlockSymbol cutoff bump scale carrier) := by
  have harg : ContDiff ℝ N (fun frequency : ℝ ↦ (frequency + carrier) / scale) :=
    (contDiff_id.add contDiff_const).div_const scale
  exact hbump.mul (hcutoff.comp harg)

theorem iteratedDeriv_fourierInv_frequencyBlockSymbol {cutoff bump : ℝ → ℝ}
    (hcutoff : Continuous cutoff) (hbump : Continuous bump)
    (hbumpSupport : HasCompactSupport bump) (scale carrier : ℝ) (order : ℕ) :
    iteratedDeriv order
        (𝓕⁻ (fun freq : ℝ ↦ (frequencyBlockSymbol cutoff bump scale carrier freq : ℂ))) =
      𝓕⁻ (fun freq : ℝ ↦
        (2 * Real.pi * Complex.I * freq) ^ order *
          (frequencyBlockSymbol cutoff bump scale carrier freq : ℂ)) := by
  let sym : ℝ → ℂ := fun freq ↦ (frequencyBlockSymbol cutoff bump scale carrier freq : ℂ)
  have hcont_sym : Continuous (frequencyBlockSymbol cutoff bump scale carrier) :=
    hbump.mul (hcutoff.comp ((continuous_id.add continuous_const).div_const scale))
  have hint (m : ℕ) (_ : m ≤ order) :
      Integrable (fun freq : ℝ ↦ freq ^ m • sym freq) := by
    have hcont : Continuous (fun freq : ℝ ↦ freq ^ m • sym freq) :=
      (continuous_id.pow m).smul (Complex.continuous_ofReal.comp hcont_sym)
    have hsupp : HasCompactSupport (fun freq : ℝ ↦ freq ^ m • sym freq) := by
      refine hbumpSupport.mono' fun freq hne ↦ subset_closure ?_
      by_contra hnbump
      have hzero : bump freq = 0 := Function.notMem_support.mp hnbump
      apply hne
      simp [sym, frequencyBlockSymbol, hzero]
    exact hcont.integrable_of_hasCompactSupport hsupp
  rw [show (𝓕⁻ fun freq : ℝ ↦ (frequencyBlockSymbol cutoff bump scale carrier freq : ℂ)) =
      𝓕⁻ sym from rfl,
    Real.iteratedDeriv_fourierInv (N := (order : ℕ∞)) (fun m hm ↦ hint m (by exact_mod_cast hm))
      le_rfl]
  simp only [sym, smul_eq_mul]

private lemma iteratedDeriv_ofReal_eq {g : ℝ → ℝ} {n : ℕ} (hg : ContDiff ℝ n g) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ (g y : ℂ)) x = Complex.ofReal (iteratedDeriv n g x) := by
  induction n generalizing x with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    have hg_n : ContDiff ℝ n g := hg.of_le (Nat.cast_le.mpr (Nat.le_succ n))
    have hfun : iteratedDeriv n (fun y : ℝ ↦ (g y : ℂ)) =
        fun y : ℝ ↦ Complex.ofReal (iteratedDeriv n g y) :=
      funext (ih hg_n)
    have hdiff : DifferentiableAt ℝ (iteratedDeriv n g) x :=
      (hg.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)).differentiableAt
    rw [iteratedDeriv_succ, hfun, iteratedDeriv_succ]
    exact hdiff.hasDerivAt.ofReal_comp.deriv

private lemma norm_iteratedDeriv_frequencyBlockSymbol_le {cutoff bump : ℝ → ℝ}
    (hcutoffSmooth : ContDiff ℝ ∞ cutoff) (hbumpSmooth : ContDiff ℝ ∞ bump)
    {cutoffBound bumpBound : ℝ} (hcutoffNonneg : 0 ≤ cutoffBound) (hbumpNonneg : 0 ≤ bumpBound)
    (hcutoffBound : ∀ i : ℕ, i ≤ 4 → ∀ freq : ℝ, ‖iteratedDeriv i cutoff freq‖ ≤ cutoffBound)
    (hbumpBound : ∀ i : ℕ, i ≤ 4 → ∀ freq : ℝ, ‖iteratedDeriv i bump freq‖ ≤ bumpBound)
    {scale : ℝ} (hscale : 1 ≤ scale) (carrier : ℝ) {order : ℕ} (horder : order ≤ 4)
    (freq : ℝ) :
    ‖iteratedDeriv order (frequencyBlockSymbol cutoff bump scale carrier) freq‖ ≤
      2 ^ 4 * bumpBound * cutoffBound := by
  have hshiftSmooth : ContDiff ℝ ∞ (fun x : ℝ ↦ cutoff ((x + carrier) / scale)) :=
    hcutoffSmooth.comp ((contDiff_id.add contDiff_const).div_const scale)
  have hmul :
      iteratedDeriv order (frequencyBlockSymbol cutoff bump scale carrier) freq =
        ∑ i ∈ Finset.range (order + 1),
          (order.choose i : ℝ) * iteratedDeriv i bump freq *
            iteratedDeriv (order - i) (fun x : ℝ ↦ cutoff ((x + carrier) / scale)) freq := by
    have hbump_at : ContDiffAt ℝ order bump freq :=
      (hbumpSmooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hshift_at : ContDiffAt ℝ order (fun x : ℝ ↦ cutoff ((x + carrier) / scale)) freq :=
      (hshiftSmooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    change iteratedDeriv order (bump * (fun x : ℝ ↦ cutoff ((x + carrier) / scale))) freq = _
    exact iteratedDeriv_mul hbump_at hshift_at
  have hshift_deriv (j : ℕ) (hj : j ≤ 4) :
      ‖iteratedDeriv j (fun x : ℝ ↦ cutoff ((x + carrier) / scale)) freq‖ ≤ cutoffBound := by
    have hfun : (fun x : ℝ ↦ cutoff ((x + carrier) / scale)) =
        fun x : ℝ ↦ (fun y : ℝ ↦ cutoff (scale⁻¹ * y)) (x + carrier) := by
      ext x
      dsimp only
      rw [div_eq_inv_mul]
    have hcutoff_j : ContDiff ℝ j cutoff := hcutoffSmooth.of_le (WithTop.coe_le_coe.mpr le_top)
    rw [hfun, iteratedDeriv_comp_add_const j (fun y : ℝ ↦ cutoff (scale⁻¹ * y)) carrier,
      iteratedDeriv_comp_const_mul hcutoff_j scale⁻¹]
    have hinv_nonneg : 0 ≤ scale⁻¹ := inv_nonneg.mpr (by linarith)
    have hinv_le : scale⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hscale
    calc
      ‖scale⁻¹ ^ j * iteratedDeriv j cutoff (scale⁻¹ * (freq + carrier))‖
          = scale⁻¹ ^ j * ‖iteratedDeriv j cutoff (scale⁻¹ * (freq + carrier))‖ := by
            rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hinv_nonneg j)]
      _ ≤ 1 * cutoffBound := by
            gcongr
            · exact pow_le_one₀ hinv_nonneg hinv_le
            · exact hcutoffBound j hj _
      _ = cutoffBound := one_mul cutoffBound
  rw [hmul]
  calc
    ‖∑ i ∈ Finset.range (order + 1),
        (order.choose i : ℝ) * iteratedDeriv i bump freq *
          iteratedDeriv (order - i) (fun x : ℝ ↦ cutoff ((x + carrier) / scale)) freq‖
        ≤ ∑ i ∈ Finset.range (order + 1),
            ‖(order.choose i : ℝ) * iteratedDeriv i bump freq *
              iteratedDeriv (order - i) (fun x : ℝ ↦ cutoff ((x + carrier) / scale)) freq‖ :=
          norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (order + 1),
          (order.choose i : ℝ) * ‖iteratedDeriv i bump freq‖ *
            ‖iteratedDeriv (order - i) (fun x : ℝ ↦ cutoff ((x + carrier) / scale)) freq‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ i ∈ Finset.range (order + 1), (order.choose i : ℝ) * bumpBound * cutoffBound := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          gcongr
          · exact hbumpBound i (by omega) freq
          · exact hshift_deriv (order - i) (by omega)
    _ = (∑ i ∈ Finset.range (order + 1), (order.choose i : ℝ)) * (bumpBound * cutoffBound) := by
          simp_rw [mul_assoc, ← Finset.sum_mul]
    _ = (2 : ℝ) ^ order * (bumpBound * cutoffBound) := by
          norm_cast
          rw [Nat.sum_range_choose]
    _ ≤ (2 : ℝ) ^ 4 * bumpBound * cutoffBound := by
          rw [mul_assoc ((2 : ℝ) ^ 4)]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) horder) (by positivity)

theorem norm_iteratedDeriv_fourierInv_frequencyBlockSymbol_le
    {cutoff bump : ℝ → ℝ} (hcutoffSmooth : ContDiff ℝ ∞ cutoff)
    (hbumpSmooth : ContDiff ℝ ∞ bump)
    (hcutoffSupport : HasCompactSupport cutoff) (hbumpSupport : HasCompactSupport bump) :
    ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ (scale carrier : ℝ), 1 ≤ scale → ∀ (ordinate : ℝ) {order : ℕ}, order ≤ 2 →
        ‖iteratedDeriv order
            (𝓕⁻ (fun freq : ℝ ↦ (frequencyBlockSymbol cutoff bump scale carrier freq : ℂ)))
            ordinate‖ ≤
          constant * (1 + ordinate ^ 2)⁻¹ ^ 2 := by
  obtain ⟨cutoffBound, hcutoffNonneg, hcutoffFDeriv⟩ :=
    exists_bound_iteratedFDeriv hcutoffSupport hcutoffSmooth 4
  obtain ⟨bumpBound, hbumpNonneg, hbumpFDeriv⟩ :=
    exists_bound_iteratedFDeriv hbumpSupport hbumpSmooth 4
  have hcutoffBound : ∀ i : ℕ, i ≤ 4 → ∀ freq : ℝ, ‖iteratedDeriv i cutoff freq‖ ≤ cutoffBound :=
    fun i hi freq ↦ by
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hcutoffFDeriv i hi freq
  have hbumpBound : ∀ i : ℕ, i ≤ 4 → ∀ freq : ℝ, ‖iteratedDeriv i bump freq‖ ≤ bumpBound :=
    fun i hi freq ↦ by
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hbumpFDeriv i hi freq
  obtain ⟨radius, hradiusPos, hball⟩ := hbumpSupport.isCompact.isBounded.subset_closedBall_lt 0 0
  have hradius : 0 ≤ radius := hradiusPos.le
  have hsuppBump : Function.support bump ⊆ Set.Icc (-radius) radius := by
    intro freq hfreq
    have hmem : freq ∈ Metric.closedBall (0 : ℝ) radius := hball (subset_closure hfreq)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hmem
    exact hmem
  let derivBound : ℝ := 2 ^ 4 * bumpBound * cutoffBound
  have hderivBound : 0 ≤ derivBound := by positivity
  refine ⟨4 * (2 * Real.pi) ^ 2 * (3 + 6 ^ 4 * 15) * radius * max 1 radius ^ 2 * derivBound,
    by positivity, ?_⟩
  intro scale carrier hscale ordinate order horder
  let sym : ℝ → ℂ := fun freq ↦ (frequencyBlockSymbol cutoff bump scale carrier freq : ℂ)
  have hsymSmooth : ContDiff ℝ 4 sym := by
    have hreal : ContDiff ℝ 4 (frequencyBlockSymbol cutoff bump scale carrier) :=
      contDiff_frequencyBlockSymbol (hcutoffSmooth.of_le (WithTop.coe_le_coe.mpr le_top))
        (hbumpSmooth.of_le (WithTop.coe_le_coe.mpr le_top)) scale carrier
    simpa only [sym, Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.contDiff.comp hreal
  have hsymSupport : Function.support sym ⊆ Set.Icc (-radius) radius := by
    intro freq hfreq
    have hmem : freq ∈ Function.support (frequencyBlockSymbol cutoff bump scale carrier) := by
      simpa only [sym, Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using hfreq
    exact hsuppBump (support_frequencyBlockSymbol_subset cutoff bump scale carrier hmem)
  have hsymDeriv : ∀ m : ℕ, m ≤ 4 → ∀ freq : ℝ, ‖iteratedDeriv m sym freq‖ ≤ derivBound := by
    intro m hm freq
    have hreal : ContDiff ℝ m (frequencyBlockSymbol cutoff bump scale carrier) :=
      contDiff_frequencyBlockSymbol (hcutoffSmooth.of_le (WithTop.coe_le_coe.mpr le_top))
        (hbumpSmooth.of_le (WithTop.coe_le_coe.mpr le_top)) scale carrier
    rw [show iteratedDeriv m sym freq =
        Complex.ofReal (iteratedDeriv m (frequencyBlockSymbol cutoff bump scale carrier) freq) from
      iteratedDeriv_ofReal_eq hreal freq]
    rw [Complex.norm_real]
    exact norm_iteratedDeriv_frequencyBlockSymbol_le hcutoffSmooth hbumpSmooth hcutoffNonneg
      hbumpNonneg hcutoffBound hbumpBound hscale carrier hm freq
  exact Real.norm_iteratedDeriv_fourierInv_le_of_support_subset_Icc hradius hderivBound hsymSmooth
    hsymSupport hsymDeriv ordinate horder

end Erdos352
