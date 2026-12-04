module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open MeasureTheory
open scoped ContDiff FourierTransform

namespace Real

theorem hasDerivAt_fourierInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} (hf : Integrable f) (hf' : Integrable (fun x : ℝ ↦ x • f x)) (w : ℝ) :
    HasDerivAt (𝓕⁻ f) (𝓕⁻ (fun x : ℝ ↦ (2 * π * Complex.I * x) • f x) w) w := by
  have hfun : (𝓕⁻ f) = fun y ↦ 𝓕 f (-y) := funext (fourierInv_eq_fourier_neg f)
  have hcomp : HasDerivAt (fun y ↦ 𝓕 f (-y))
      (-𝓕 (fun x : ℝ ↦ (-2 * π * Complex.I * x) • f x) (-w)) w := by
    simpa only [Function.comp_def, neg_smul, one_smul] using
      (hasDerivAt_fourier hf hf' (-w)).scomp w (hasDerivAt_neg w)
  rw [hfun]
  convert hcomp using 1
  rw [fourierInv_eq_fourier_neg, fourier_eq, fourier_eq, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← smul_neg, ← neg_smul]
  congr 2
  ring

theorem deriv_fourierInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} (hf : Integrable f) (hf' : Integrable (fun x : ℝ ↦ x • f x)) :
    deriv (𝓕⁻ f) = 𝓕⁻ (fun x : ℝ ↦ (2 * π * Complex.I * x) • f x) := by
  ext w
  exact (hasDerivAt_fourierInv hf hf' w).deriv

theorem iteratedDeriv_fourierInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {N : ℕ∞} {n : ℕ}
    (hf : ∀ (m : ℕ), m ≤ N → Integrable (fun x : ℝ ↦ x ^ m • f x)) (hn : n ≤ N) :
    iteratedDeriv n (𝓕⁻ f) = 𝓕⁻ (fun x : ℝ ↦ (2 * π * Complex.I * x) ^ n • f x) := by
  ext w
  have hfun : (𝓕⁻ f) = fun y ↦ 𝓕 f (-y) := funext (fourierInv_eq_fourier_neg f)
  rw [hfun, iteratedDeriv_comp_neg, iteratedDeriv_fourier hf hn,
    fourierInv_eq_fourier_neg, fourier_eq, fourier_eq, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_comm ((-1 : ℝ) ^ n)]
  congr 1
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  rw [← mul_pow]
  congr 1
  ring

theorem pow_mul_norm_iteratedDeriv_fourierInv_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K N : ℕ∞} {f : ℝ → E} (hf : ContDiff ℝ N f)
    (h'f : ∀ (k n : ℕ), k ≤ K → n ≤ N →
      Integrable (fun v : ℝ ↦ ‖v‖ ^ k * ‖iteratedDeriv n f v‖))
    {k n : ℕ} (hk : k ≤ K) (hn : n ≤ N) (w : ℝ) :
    ‖w‖ ^ n * ‖iteratedDeriv k (𝓕⁻ f) w‖ ≤ (2 * π) ^ k * (2 * k + 2) ^ n *
      ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (n + 1),
        ∫ v : ℝ, ‖v‖ ^ p.1 * ‖iteratedDeriv p.2 f v‖ := by
  have hfun : (𝓕⁻ f) = fun y ↦ 𝓕 f (-y) := funext (fourierInv_eq_fourier_neg f)
  have h'f' : ∀ (k n : ℕ), k ≤ K → n ≤ N →
      Integrable (fun v : ℝ ↦ ‖v‖ ^ k * ‖iteratedFDeriv ℝ n f v‖) := by
    intro a b ha hb
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using h'f a b ha hb
  have hderiv : ‖iteratedDeriv k (𝓕⁻ f) w‖ = ‖iteratedFDeriv ℝ k (𝓕 f) (-w)‖ := by
    rw [hfun, iteratedDeriv_comp_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rw [hderiv, ← norm_neg w]
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
    pow_mul_norm_iteratedFDeriv_fourier_le hf h'f' hk hn (-w)

theorem norm_iteratedDeriv_fourierInv_le_of_support_subset_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {radius derivBound : ℝ} (hradius : 0 ≤ radius) (hbound : 0 ≤ derivBound)
    (hf : ContDiff ℝ 4 f) (hsupport : Function.support f ⊆ Set.Icc (-radius) radius)
    (hderiv : ∀ m : ℕ, m ≤ 4 → ∀ v : ℝ, ‖iteratedDeriv m f v‖ ≤ derivBound)
    (w : ℝ) {order : ℕ} (horder : order ≤ 2) :
    ‖iteratedDeriv order (𝓕⁻ f) w‖ ≤
      (4 * (2 * π) ^ 2 * (3 + 6 ^ 4 * 15) * radius * max 1 radius ^ 2 * derivBound) *
        (1 + w ^ 2)⁻¹ ^ 2 := by
  have htsupport : tsupport f ⊆ Set.Icc (-radius) radius :=
    closure_minimal hsupport isClosed_Icc
  have hsupp_deriv (m : ℕ) : Function.support (iteratedDeriv m f) ⊆ Set.Icc (-radius) radius := by
    intro v hv
    apply htsupport
    apply support_iteratedFDeriv_subset (𝕜 := ℝ) m
    rw [Function.mem_support, ne_eq, ← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      norm_eq_zero]
    exact hv
  have hterm_le (p1 p2 : ℕ) (hp1 : p1 ≤ 2) (hp2 : p2 ≤ 4) (v : ℝ) :
      ‖v‖ ^ p1 * ‖iteratedDeriv p2 f v‖ ≤
        Set.indicator (Set.Icc (-radius) radius)
          (fun _ ↦ max 1 radius ^ 2 * derivBound) v := by
    by_cases hv : v ∈ Set.Icc (-radius) radius
    · rw [Set.indicator_of_mem hv]
      have hnorm_v : ‖v‖ ≤ max 1 radius := by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_right 1 radius)) hv.1,
          le_trans hv.2 (le_max_right 1 radius)⟩
      have hpow_le : ‖v‖ ^ p1 ≤ max 1 radius ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hnorm_v p1).trans
          (pow_le_pow_right₀ (le_max_left 1 radius) hp1)
      exact mul_le_mul hpow_le (hderiv p2 hp2 v) (norm_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hv]
      have hzero : iteratedDeriv p2 f v = 0 := by
        by_contra hne
        exact hv (hsupp_deriv p2 hne)
      simp only [hzero, norm_zero, mul_zero, le_refl]
  have hint_deriv (k m : ℕ) (hk : k ≤ 2) (hm : m ≤ 4) :
      Integrable (fun v : ℝ ↦ ‖v‖ ^ k * ‖iteratedDeriv m f v‖) := by
    have hcont : Continuous (fun v : ℝ ↦ ‖v‖ ^ k * ‖iteratedDeriv m f v‖) :=
      (continuous_norm.pow k).mul ((hf.continuous_iteratedDeriv m (by exact_mod_cast hm)).norm)
    have hint_ind : Integrable (Set.indicator (Set.Icc (-radius) radius)
        (fun _ ↦ max 1 radius ^ 2 * derivBound)) := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
      exact integrableOn_const (hs := measure_Icc_lt_top.ne)
    refine hint_ind.mono hcont.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
      Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)]
    exact hterm_le k m hk hm v
  have hint_le (p1 p2 : ℕ) (hp1 : p1 ≤ 2) (hp2 : p2 ≤ 4) :
      ∫ v : ℝ, ‖v‖ ^ p1 * ‖iteratedDeriv p2 f v‖ ≤
        2 * radius * max 1 radius ^ 2 * derivBound := by
    have hint_ind : Integrable (Set.indicator (Set.Icc (-radius) radius)
        (fun _ ↦ max 1 radius ^ 2 * derivBound)) := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
      exact integrableOn_const (hs := measure_Icc_lt_top.ne)
    calc
      ∫ v : ℝ, ‖v‖ ^ p1 * ‖iteratedDeriv p2 f v‖
          ≤ ∫ v : ℝ, Set.indicator (Set.Icc (-radius) radius)
              (fun _ ↦ max 1 radius ^ 2 * derivBound) v :=
            integral_mono (hint_deriv p1 p2 hp1 hp2) hint_ind (hterm_le p1 p2 hp1 hp2)
      _ = volume.real (Set.Icc (-radius) radius) * (max 1 radius ^ 2 * derivBound) := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
      _ = 2 * radius * max 1 radius ^ 2 * derivBound := by
            rw [Real.volume_real_Icc, sub_neg_eq_add, ← two_mul, max_eq_left (by linarith)]
            ring
  have hle_zero := pow_mul_norm_iteratedDeriv_fourierInv_le (K := 2) (N := 4)
    (hf.of_le (by norm_num)) (fun a b ha hb ↦ hint_deriv a b (by exact_mod_cast ha)
      (by exact_mod_cast hb)) (by exact_mod_cast horder) (by norm_num) (n := 0) w
  have hle_four := pow_mul_norm_iteratedDeriv_fourierInv_le (K := 2) (N := 4)
    (hf.of_le (by norm_num)) (fun a b ha hb ↦ hint_deriv a b (by exact_mod_cast ha)
      (by exact_mod_cast hb)) (by exact_mod_cast horder) (by norm_num) (n := 4) w
  have hM_nonneg : 0 ≤ 2 * radius * max 1 radius ^ 2 * derivBound := by positivity
  have hpi_ge : 1 ≤ 2 * π := by linarith [Real.two_le_pi]
  have hsum_zero :
      (∑ p ∈ Finset.range (order + 1) ×ˢ Finset.range 1,
          ∫ v : ℝ, ‖v‖ ^ p.1 * ‖iteratedDeriv p.2 f v‖) ≤
        3 * (2 * radius * max 1 radius ^ 2 * derivBound) := by
    calc
      ∑ p ∈ Finset.range (order + 1) ×ˢ Finset.range 1,
          ∫ v : ℝ, ‖v‖ ^ p.1 * ‖iteratedDeriv p.2 f v‖
          ≤ ∑ _p ∈ Finset.range (order + 1) ×ˢ Finset.range 1,
              (2 * radius * max 1 radius ^ 2 * derivBound) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            simp only [Finset.mem_product, Finset.mem_range] at hp
            exact hint_le p.1 p.2 (by omega) (by omega)
      _ = ((order + 1 : ℕ) : ℝ) * (2 * radius * max 1 radius ^ 2 * derivBound) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (2 * radius * max 1 radius ^ 2 * derivBound) := by
            gcongr
            exact_mod_cast Nat.succ_le_succ horder
  have hsum_four :
      (∑ p ∈ Finset.range (order + 1) ×ˢ Finset.range 5,
          ∫ v : ℝ, ‖v‖ ^ p.1 * ‖iteratedDeriv p.2 f v‖) ≤
        15 * (2 * radius * max 1 radius ^ 2 * derivBound) := by
    calc
      ∑ p ∈ Finset.range (order + 1) ×ˢ Finset.range 5,
          ∫ v : ℝ, ‖v‖ ^ p.1 * ‖iteratedDeriv p.2 f v‖
          ≤ ∑ _p ∈ Finset.range (order + 1) ×ˢ Finset.range 5,
              (2 * radius * max 1 radius ^ 2 * derivBound) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            simp only [Finset.mem_product, Finset.mem_range] at hp
            exact hint_le p.1 p.2 (by omega) (by omega)
      _ = ((order + 1) * 5 : ℕ) * (2 * radius * max 1 radius ^ 2 * derivBound) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 15 * (2 * radius * max 1 radius ^ 2 * derivBound) := by
            gcongr
            norm_cast
            omega
  have hzero_bound : ‖iteratedDeriv order (𝓕⁻ f) w‖ ≤
      (2 * π) ^ 2 * 3 * (2 * radius * max 1 radius ^ 2 * derivBound) := by
    calc
      ‖iteratedDeriv order (𝓕⁻ f) w‖ = ‖w‖ ^ 0 * ‖iteratedDeriv order (𝓕⁻ f) w‖ := by
        rw [pow_zero, one_mul]
      _ ≤ (2 * π) ^ order * (2 * order + 2) ^ 0 *
            ∑ p ∈ Finset.range (order + 1) ×ˢ Finset.range 1,
              ∫ v : ℝ, ‖v‖ ^ p.1 * ‖iteratedDeriv p.2 f v‖ := hle_zero
      _ ≤ (2 * π) ^ 2 * 1 * (3 * (2 * radius * max 1 radius ^ 2 * derivBound)) := by
            rw [pow_zero, mul_one, mul_one]
            exact mul_le_mul (pow_le_pow_right₀ hpi_ge horder) hsum_zero
              (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity) (by positivity)
      _ = (2 * π) ^ 2 * 3 * (2 * radius * max 1 radius ^ 2 * derivBound) := by ring
  have hfour_bound : ‖w‖ ^ 4 * ‖iteratedDeriv order (𝓕⁻ f) w‖ ≤
      (2 * π) ^ 2 * 6 ^ 4 * 15 * (2 * radius * max 1 radius ^ 2 * derivBound) := by
    calc
      ‖w‖ ^ 4 * ‖iteratedDeriv order (𝓕⁻ f) w‖
          ≤ (2 * π) ^ order * (2 * order + 2) ^ 4 *
              ∑ p ∈ Finset.range (order + 1) ×ˢ Finset.range 5,
                ∫ v : ℝ, ‖v‖ ^ p.1 * ‖iteratedDeriv p.2 f v‖ := hle_four
      _ ≤ (2 * π) ^ 2 * 6 ^ 4 * (15 * (2 * radius * max 1 radius ^ 2 * derivBound)) := by
            refine mul_le_mul (mul_le_mul (pow_le_pow_right₀ hpi_ge horder)
              (pow_le_pow_left₀ (by positivity) (by norm_cast; omega) 4)
              (by positivity) (by positivity)) hsum_four
              (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity) (by positivity)
      _ = (2 * π) ^ 2 * 6 ^ 4 * 15 * (2 * radius * max 1 radius ^ 2 * derivBound) := by ring
  have hpoly : (1 + w ^ 2) ^ 2 ≤ 2 * (1 + ‖w‖ ^ 4) := by
    have hnorm4 : ‖w‖ ^ 4 = w ^ 4 := by
      rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [hnorm4]
    nlinarith [sq_nonneg (1 - w ^ 2)]
  have hprod : (1 + w ^ 2) ^ 2 * ‖iteratedDeriv order (𝓕⁻ f) w‖ ≤
      4 * (2 * π) ^ 2 * (3 + 6 ^ 4 * 15) * radius * max 1 radius ^ 2 * derivBound := by
    calc
      (1 + w ^ 2) ^ 2 * ‖iteratedDeriv order (𝓕⁻ f) w‖
          ≤ 2 * (1 + ‖w‖ ^ 4) * ‖iteratedDeriv order (𝓕⁻ f) w‖ :=
            mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
      _ = 2 * (‖iteratedDeriv order (𝓕⁻ f) w‖ + ‖w‖ ^ 4 * ‖iteratedDeriv order (𝓕⁻ f) w‖) := by
            ring
      _ ≤ 2 * ((2 * π) ^ 2 * 3 * (2 * radius * max 1 radius ^ 2 * derivBound) +
              (2 * π) ^ 2 * 6 ^ 4 * 15 * (2 * radius * max 1 radius ^ 2 * derivBound)) := by
            gcongr
      _ = 4 * (2 * π) ^ 2 * (3 + 6 ^ 4 * 15) * radius * max 1 radius ^ 2 * derivBound := by
            ring
  have hpos : 0 < (1 + w ^ 2) ^ 2 := by positivity
  calc
    ‖iteratedDeriv order (𝓕⁻ f) w‖
        = ((1 + w ^ 2) ^ 2 * ‖iteratedDeriv order (𝓕⁻ f) w‖) * ((1 + w ^ 2) ^ 2)⁻¹ := by
          field_simp [hpos.ne']
    _ ≤ (4 * (2 * π) ^ 2 * (3 + 6 ^ 4 * 15) * radius * max 1 radius ^ 2 * derivBound) *
          (1 + w ^ 2)⁻¹ ^ 2 := by
          rw [inv_pow]
          exact mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hpos.le)

end Real
