/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.FrequencyBlockKernel
public import Erdos352.Analysis.Fourier.ShearProjection.Kernel
public import Mathlib.Analysis.Fourier.AddCircle

import Erdos352.Analysis.Fourier.IntervalCoefficients
import Erdos352.Analysis.Fourier.InversionDerivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open MeasureTheory Set Filter
open scoped ContDiff FourierTransform Topology

namespace Erdos352

private lemma hasDerivAt_iteratedDeriv_fourierInv_frequencyBlockSymbol
    {cutoff bump : ℝ → ℝ} (hcutoff : Continuous cutoff) (hbump : Continuous bump)
    (hbumpSupport : HasCompactSupport bump) (scale carrier : ℝ) (order : ℕ) (ordinate : ℝ) :
    HasDerivAt
      (iteratedDeriv order
        (𝓕⁻ (fun freq : ℝ ↦ (frequencyBlockSymbol cutoff bump scale carrier freq : ℂ))))
      (iteratedDeriv (order + 1)
        (𝓕⁻ (fun freq : ℝ ↦ (frequencyBlockSymbol cutoff bump scale carrier freq : ℂ)))
        ordinate)
      ordinate := by
  let sym : ℝ → ℂ := fun freq ↦ (frequencyBlockSymbol cutoff bump scale carrier freq : ℂ)
  let base : ℝ → ℂ := fun freq ↦ (2 * Real.pi * Complex.I * freq) ^ order * sym freq
  have hcont_sym : Continuous sym :=
    Complex.continuous_ofReal.comp
      (hbump.mul (hcutoff.comp ((continuous_id.add continuous_const).div_const scale)))
  have hsupp_sym : tsupport sym ⊆ tsupport bump := by
    refine closure_minimal ?_ isClosed_closure
    intro freq hfreq
    apply subset_closure
    rw [Function.mem_support] at hfreq ⊢
    intro hzero
    apply hfreq
    simp [sym, frequencyBlockSymbol, hzero]
  have hint_base : Integrable base := by
    have hcont : Continuous base :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_id)).pow order).mul
        hcont_sym
    have hsupp : HasCompactSupport base := by
      refine hbumpSupport.mono' fun freq hfreq ↦ hsupp_sym (subset_closure ?_)
      rw [Function.mem_support] at hfreq ⊢
      intro hzero
      apply hfreq
      simp [base, hzero]
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hint_mul : Integrable (fun freq : ℝ ↦ freq • base freq) := by
    have hcont : Continuous (fun freq : ℝ ↦ freq • base freq) :=
      continuous_id.smul
        (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_id)).pow order).mul
          hcont_sym)
    have hsupp : HasCompactSupport (fun freq : ℝ ↦ freq • base freq) := by
      refine hbumpSupport.mono' fun freq hfreq ↦ hsupp_sym (subset_closure ?_)
      rw [Function.mem_support] at hfreq ⊢
      intro hzero
      apply hfreq
      simp [base, hzero]
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hderiv := Real.hasDerivAt_fourierInv hint_base hint_mul ordinate
  rw [iteratedDeriv_fourierInv_frequencyBlockSymbol hcutoff hbump hbumpSupport scale carrier order,
    iteratedDeriv_fourierInv_frequencyBlockSymbol hcutoff hbump hbumpSupport scale carrier
      (order + 1)]
  refine hderiv.congr_deriv ?_
  have hfrequency : (fun freq : ℝ ↦ (2 * Real.pi * Complex.I * freq) • base freq) =
      (fun freq ↦ (2 * Real.pi * Complex.I * freq) ^ (order + 1) * sym freq) := by
    funext freq
    dsimp only [base]
    rw [smul_eq_mul, pow_succ']
    ring
  rw [hfrequency]

private lemma continuous_iteratedDeriv_fourierInv_frequencyBlockSymbol
    {cutoff bump : ℝ → ℝ} (hcutoff : Continuous cutoff) (hbump : Continuous bump)
    (hbumpSupport : HasCompactSupport bump) (scale carrier : ℝ) (order : ℕ) :
    Continuous
      (iteratedDeriv order
        (𝓕⁻ (fun freq : ℝ ↦ (frequencyBlockSymbol cutoff bump scale carrier freq : ℂ)))) :=
  continuous_iff_continuousAt.mpr fun ordinate ↦
    (hasDerivAt_iteratedDeriv_fourierInv_frequencyBlockSymbol hcutoff hbump hbumpSupport scale
      carrier order ordinate).continuousAt

private lemma displacement_hasDerivAt_first {coord center width shift parameter : ℝ}
    (hgap : coord - (center + width * parameter) ≠ 0) :
    HasDerivAt (fun p : ℝ ↦ shift / (coord - (center + width * p)))
      (shift * width / (coord - (center + width * parameter)) ^ 2) parameter := by
  have hlin : HasDerivAt (fun p : ℝ ↦ coord - (center + width * p)) (-width) parameter := by
    have hmul : HasDerivAt (fun p : ℝ ↦ width * p) width parameter := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id parameter).const_mul width
    simpa only [neg_add_rev] using (hmul.const_add center).const_sub coord
  have hinv := (hlin.inv hgap).const_mul shift
  have hfunction : (fun p : ℝ ↦ shift / (coord - (center + width * p))) =
      (fun p ↦ shift * (coord - (center + width * p))⁻¹) := by
    funext p
    exact div_eq_mul_inv _ _
  rw [hfunction]
  exact hinv.congr_deriv (by rw [neg_neg, ← mul_div_assoc])

private lemma displacement_hasDerivAt_second {coord center width shift parameter : ℝ}
    (hgap : coord - (center + width * parameter) ≠ 0) :
    HasDerivAt (fun p : ℝ ↦ shift * width / (coord - (center + width * p)) ^ 2)
      (2 * shift * width ^ 2 / (coord - (center + width * parameter)) ^ 3) parameter := by
  have hlin : HasDerivAt (fun p : ℝ ↦ coord - (center + width * p)) (-width) parameter := by
    have hmul : HasDerivAt (fun p : ℝ ↦ width * p) width parameter := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id parameter).const_mul width
    simpa only [neg_add_rev] using (hmul.const_add center).const_sub coord
  have hsq : HasDerivAt (fun p : ℝ ↦ (coord - (center + width * p)) ^ 2)
      (2 * (coord - (center + width * parameter)) * (-width)) parameter := by
    simp only [pow_two]
    exact (hlin.mul hlin).congr_deriv (by ring)
  have hinv := (hsq.inv (pow_ne_zero 2 hgap)).const_mul (shift * width)
  have hfunction : (fun p : ℝ ↦ shift * width / (coord - (center + width * p)) ^ 2) =
      (fun p ↦ shift * width * ((coord - (center + width * p)) ^ 2)⁻¹) := by
    funext p
    exact div_eq_mul_inv _ _
  rw [hfunction]
  exact hinv.congr_deriv (by field_simp [hgap] <;> ring)

private lemma displacement_bounds {coord center width shift parameter : ℝ}
    (hwidth_nonneg : 0 ≤ width) (hwidth_le : width ≤ 1 / 16)
    (hgap : 1 / 2 ≤ coord - (center + width * parameter))
    (hshift : shift ∈ Set.Icc (0 : ℝ) 1) :
    |shift / (coord - (center + width * parameter))| ≤ 2 ∧
      |shift * width / (coord - (center + width * parameter)) ^ 2| ≤ 1 ∧
      |2 * shift * width ^ 2 / (coord - (center + width * parameter)) ^ 3| ≤ 1 := by
  have hgap_pos : 0 < coord - (center + width * parameter) := by linarith
  have hshift_nonneg : 0 ≤ shift := hshift.1
  have hshift_le : shift ≤ 1 := hshift.2
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (div_nonneg hshift_nonneg hgap_pos.le), div_le_iff₀ hgap_pos]
    nlinarith
  · rw [abs_of_nonneg (div_nonneg (mul_nonneg hshift_nonneg hwidth_nonneg) (sq_nonneg _)),
      div_le_iff₀ (sq_pos_of_pos hgap_pos)]
    have hsq : (1 / 4 : ℝ) ≤ (coord - (center + width * parameter)) ^ 2 := by nlinarith
    have hnum : shift * width ≤ 1 / 16 := by nlinarith
    linarith
  · rw [abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hshift_nonneg)
        (sq_nonneg width)) (pow_pos hgap_pos 3).le),
      div_le_iff₀ (pow_pos hgap_pos 3)]
    have hcube : (1 / 8 : ℝ) ≤ (coord - (center + width * parameter)) ^ 3 := by
      have hsq : (1 / 4 : ℝ) ≤ (coord - (center + width * parameter)) ^ 2 := by nlinarith
      nlinarith
    have hw2 : width ^ 2 ≤ 1 / 256 := by nlinarith
    have hnum : 2 * shift * width ^ 2 ≤ 1 / 128 := by nlinarith
    linarith

private lemma window_bounds_and_vanishing {window : ℝ → ℝ}
    (hwindowSmooth : ContDiff ℝ ∞ window)
    (hwindowSupport : Function.support window ⊆ Set.Ioo (-2 : ℝ) 2) :
    ∃ windowBound : ℝ, 0 ≤ windowBound ∧
      (∀ parameter : ℝ, ‖window parameter‖ ≤ windowBound) ∧
      (∀ parameter ∈ Set.Icc (-2 : ℝ) 2, ‖deriv window parameter‖ ≤ windowBound) ∧
      (∀ parameter ∈ Set.Icc (-2 : ℝ) 2, ‖iteratedDeriv 2 window parameter‖ ≤ windowBound) ∧
      window (-2) = 0 ∧ window 2 = 0 ∧ deriv window (-2) = 0 ∧ deriv window 2 = 0 := by
  have hcont0 : Continuous window := hwindowSmooth.continuous
  have hcont1 : Continuous (deriv window) := by
    simpa only [iteratedDeriv_one] using
      hwindowSmooth.continuous_iteratedDeriv 1 (by simp)
  have hcont2 : Continuous (iteratedDeriv 2 window) :=
    hwindowSmooth.continuous_iteratedDeriv 2 (by simp)
  obtain ⟨B0, hB0⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-2 : ℝ) 2)).exists_bound_of_continuousOn
      hcont0.continuousOn
  obtain ⟨B1, hB1⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-2 : ℝ) 2)).exists_bound_of_continuousOn
      hcont1.continuousOn
  obtain ⟨B2, hB2⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-2 : ℝ) 2)).exists_bound_of_continuousOn
      hcont2.continuousOn
  let windowBound : ℝ := max 0 (max B0 (max B1 B2))
  have hnn : 0 ≤ windowBound := le_max_left 0 _
  have hm2 : window (-2) = 0 :=
    Function.notMem_support.mp fun h ↦ lt_irrefl (-2 : ℝ) (hwindowSupport h).1
  have hp2 : window 2 = 0 :=
    Function.notMem_support.mp fun h ↦ lt_irrefl (2 : ℝ) (hwindowSupport h).2
  have hderiv_closure {s : Set ℝ} (hs : IsOpen s) (hdisj : Disjoint s (Set.Ioo (-2 : ℝ) 2)) :
      closure s ⊆ {parameter : ℝ | deriv window parameter = 0} := by
    refine closure_minimal (fun parameter hmem ↦ ?_) (isClosed_eq hcont1 continuous_const)
    have hev : window =ᶠ[𝓝 parameter] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hs.mem_nhds hmem) fun x hx ↦
        Function.notMem_support.mp fun hsupp ↦ hdisj.le_bot ⟨hx, hwindowSupport hsupp⟩
    exact hev.deriv_eq.trans (deriv_const parameter (0 : ℝ))
  have hdm2 : deriv window (-2) = 0 := by
    have hcl := hderiv_closure isOpen_Iio (Set.disjoint_left.mpr fun _ hx hy ↦ lt_asymm hx hy.1)
    rw [closure_Iio] at hcl
    exact hcl (Set.mem_Iic.mpr le_rfl)
  have hdp2 : deriv window 2 = 0 := by
    have hcl := hderiv_closure isOpen_Ioi (Set.disjoint_left.mpr fun _ hx hy ↦ lt_asymm hx hy.2)
    rw [closure_Ioi] at hcl
    exact hcl (Set.mem_Ici.mpr le_rfl)
  refine ⟨windowBound, hnn, ?_, ?_, ?_, hm2, hp2, hdm2, hdp2⟩
  · intro parameter
    by_cases hmem : parameter ∈ Set.Icc (-2 : ℝ) 2
    · exact (hB0 parameter hmem).trans
        ((le_max_left B0 _).trans (le_max_right 0 _))
    · have hnot : parameter ∉ Function.support window :=
        fun h ↦ hmem (Ioo_subset_Icc_self (hwindowSupport h))
      rw [Function.notMem_support.mp hnot, norm_zero]
      exact hnn
  · intro parameter hmem
    exact (hB1 parameter hmem).trans
      (((le_max_left B1 B2).trans (le_max_right B0 _)).trans (le_max_right 0 _))
  · intro parameter hmem
    exact (hB2 parameter hmem).trans
      (((le_max_right B1 B2).trans (le_max_right B0 _)).trans (le_max_right 0 _))

theorem norm_fourierCoeffOn_window_mul_fourierInv_frequencyBlockSymbol_le
    {window cutoff bump : ℝ → ℝ}
    (hwindowSmooth : ContDiff ℝ ∞ window)
    (hwindowSupport : Function.support window ⊆ Set.Ioo (-2 : ℝ) 2)
    (hcutoffSmooth : ContDiff ℝ ∞ cutoff)
    (hbumpSmooth : ContDiff ℝ ∞ bump)
    (hcutoffSupport : HasCompactSupport cutoff)
    (hbumpSupport : HasCompactSupport bump) :
    ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ (coarse carrier coord center width shift ordinate : ℝ) (index : ℤ),
        1 ≤ coarse →
        0 ≤ width →
        width ≤ 1 / 16 →
        (∀ parameter ∈ Set.Icc (-2 : ℝ) 2, 1 / 2 ≤ coord - (center + width * parameter)) →
        shift ∈ Set.Icc (0 : ℝ) 1 →
        ‖fourierCoeffOn (by norm_num : (-2 : ℝ) < 2)
            (fun parameter ↦ (window parameter : ℂ) *
              (𝓕⁻ (fun frequency : ℝ ↦
                (frequencyBlockSymbol cutoff bump coarse carrier frequency : ℂ)))
                (ordinate - shift / (coord - (center + width * parameter))))
            index‖ ≤
          constant * coarseProjectionKernel ordinate / (1 + |(index : ℝ)|) ^ 2 := by
  obtain ⟨kernelBound, hkernelNonneg, hkernelBound⟩ :=
    norm_iteratedDeriv_fourierInv_frequencyBlockSymbol_le hcutoffSmooth hbumpSmooth
      hcutoffSupport hbumpSupport
  obtain ⟨windowBound, hwindowNonneg, hwin0, hwin1, hwin2, hm2, hp2, hdm2, hdp2⟩ :=
    window_bounds_and_vanishing hwindowSmooth hwindowSupport
  let c0 : ℝ := 4 * (1 + (2 - (-2 : ℝ)) ^ 2) * (5 * windowBound * (50 * Real.pi * kernelBound))
  refine ⟨c0, by positivity, ?_⟩
  intro coarse carrier coord center width shift ordinate index hcoarse hwidth_nonneg hwidth_le
    hgap hshift
  let kernel : ℝ → ℂ :=
    𝓕⁻ (fun freq : ℝ ↦ (frequencyBlockSymbol cutoff bump coarse carrier freq : ℂ))
  let disp : ℝ → ℝ := fun p ↦ shift / (coord - (center + width * p))
  let disp' : ℝ → ℝ := fun p ↦ shift * width / (coord - (center + width * p)) ^ 2
  let disp'' : ℝ → ℝ := fun p ↦ 2 * shift * width ^ 2 / (coord - (center + width * p)) ^ 3
  let arg : ℝ → ℝ := fun p ↦ ordinate - disp p
  let K : ℝ → ℂ := fun p ↦ kernel (arg p)
  let K' : ℝ → ℂ := fun p ↦ ((-disp' p : ℝ) : ℂ) * iteratedDeriv 1 kernel (arg p)
  let K'' : ℝ → ℂ := fun p ↦
    ((-disp'' p : ℝ) : ℂ) * iteratedDeriv 1 kernel (arg p) +
      ((-disp' p : ℝ) : ℂ) * (((-disp' p : ℝ) : ℂ) * iteratedDeriv 2 kernel (arg p))
  let inputFn : ℝ → ℂ := fun p ↦ (window p : ℂ) * K p
  let derivFn : ℝ → ℂ := fun p ↦ ((deriv window p : ℝ) : ℂ) * K p + (window p : ℂ) * K' p
  let secondFn : ℝ → ℂ := fun p ↦
    ((iteratedDeriv 2 window p : ℝ) : ℂ) * K p +
      2 * ((deriv window p : ℝ) : ℂ) * K' p + (window p : ℂ) * K'' p
  have hgap_ne (p : ℝ) (hp : p ∈ Set.Icc (-2 : ℝ) 2) :
      coord - (center + width * p) ≠ 0 := by
    have := hgap p hp
    linarith
  have harg_deriv (p : ℝ) (hp : p ∈ Set.Icc (-2 : ℝ) 2) :
      HasDerivAt arg (-disp' p) p :=
    (displacement_hasDerivAt_first (hgap_ne p hp)).const_sub ordinate
  have hK_deriv (p : ℝ) (hp : p ∈ Set.Icc (-2 : ℝ) 2) : HasDerivAt K (K' p) p := by
    have hk := hasDerivAt_iteratedDeriv_fourierInv_frequencyBlockSymbol hcutoffSmooth.continuous
      hbumpSmooth.continuous hbumpSupport coarse carrier 0 (arg p)
    rw [iteratedDeriv_zero, zero_add] at hk
    have hcomp : HasDerivAt (fun x : ℝ ↦ kernel (arg x))
        ((-disp' p) • iteratedDeriv 1 kernel (arg p)) p := hk.scomp p (harg_deriv p hp)
    simpa only [K, K', Complex.real_smul] using hcomp
  have hK'_deriv (p : ℝ) (hp : p ∈ Set.Icc (-2 : ℝ) 2) : HasDerivAt K' (K'' p) p := by
    have hd' : HasDerivAt (fun x : ℝ ↦ ((-disp' x : ℝ) : ℂ)) ((-disp'' p : ℝ) : ℂ) p :=
      (displacement_hasDerivAt_second (hgap_ne p hp)).neg.ofReal_comp
    have hk1 := hasDerivAt_iteratedDeriv_fourierInv_frequencyBlockSymbol hcutoffSmooth.continuous
      hbumpSmooth.continuous hbumpSupport coarse carrier 1 (arg p)
    have hcomp1 : HasDerivAt (fun x : ℝ ↦ iteratedDeriv 1 kernel (arg x))
        (((-disp' p : ℝ) : ℂ) * iteratedDeriv 2 kernel (arg p)) p := by
      have hcomp : HasDerivAt (fun x : ℝ ↦ iteratedDeriv 1 kernel (arg x))
          ((-disp' p) • iteratedDeriv 2 kernel (arg p)) p := hk1.scomp p (harg_deriv p hp)
      simpa only [Complex.real_smul] using hcomp
    exact hd'.mul hcomp1
  have hw_deriv (p : ℝ) :
      HasDerivAt (fun x : ℝ ↦ (window x : ℂ)) ((deriv window p : ℝ) : ℂ) p :=
    (hwindowSmooth.differentiable (by simp) p).hasDerivAt.ofReal_comp
  have hw'_deriv (p : ℝ) :
      HasDerivAt (fun x : ℝ ↦ ((deriv window x : ℝ) : ℂ))
        ((iteratedDeriv 2 window p : ℝ) : ℂ) p := by
    have hdiff : DifferentiableAt ℝ (deriv window) p := by
      rw [← iteratedDeriv_one]
      exact hwindowSmooth.differentiable_iteratedDeriv 1 (by simp) p
    have h2 : iteratedDeriv 2 window p = deriv (deriv window) p := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    exact hdiff.hasDerivAt.ofReal_comp
  have hinput_deriv (p : ℝ) (hp : p ∈ Set.Icc (-2 : ℝ) 2) :
      HasDerivAt inputFn (derivFn p) p :=
    (hw_deriv p).mul (hK_deriv p hp)
  have hderiv_deriv (p : ℝ) (hp : p ∈ Set.Icc (-2 : ℝ) 2) :
      HasDerivAt derivFn (secondFn p) p := by
    have h1 := (hw'_deriv p).mul (hK_deriv p hp)
    have h2 := (hw_deriv p).mul (hK'_deriv p hp)
    exact (h1.add h2).congr_deriv (by ring)
  have hcont_second : ContinuousOn secondFn (Set.Icc (-2 : ℝ) 2) := by
    have hcont_gap : Continuous (fun p : ℝ ↦ coord - (center + width * p)) := by fun_prop
    have hcont_disp : ContinuousOn disp (Set.Icc (-2 : ℝ) 2) :=
      continuousOn_const.div hcont_gap.continuousOn hgap_ne
    have hcont_disp' : ContinuousOn disp' (Set.Icc (-2 : ℝ) 2) :=
      continuousOn_const.div (hcont_gap.pow 2).continuousOn
        (fun p hp ↦ pow_ne_zero 2 (hgap_ne p hp))
    have hcont_disp'' : ContinuousOn disp'' (Set.Icc (-2 : ℝ) 2) :=
      continuousOn_const.div (hcont_gap.pow 3).continuousOn
        (fun p hp ↦ pow_ne_zero 3 (hgap_ne p hp))
    have hcont_arg : ContinuousOn arg (Set.Icc (-2 : ℝ) 2) := continuousOn_const.sub hcont_disp
    have hcont_k0 : Continuous kernel := by
      simpa only [iteratedDeriv_zero] using
        continuous_iteratedDeriv_fourierInv_frequencyBlockSymbol hcutoffSmooth.continuous
          hbumpSmooth.continuous hbumpSupport coarse carrier 0
    have hcont_k1 : Continuous (iteratedDeriv 1 kernel) :=
      continuous_iteratedDeriv_fourierInv_frequencyBlockSymbol hcutoffSmooth.continuous
        hbumpSmooth.continuous hbumpSupport coarse carrier 1
    have hcont_k2 : Continuous (iteratedDeriv 2 kernel) :=
      continuous_iteratedDeriv_fourierInv_frequencyBlockSymbol hcutoffSmooth.continuous
        hbumpSmooth.continuous hbumpSupport coarse carrier 2
    have hcont_w : Continuous (fun p : ℝ ↦ (window p : ℂ)) :=
      Complex.continuous_ofReal.comp hwindowSmooth.continuous
    have hcont_w' : Continuous (fun p : ℝ ↦ ((deriv window p : ℝ) : ℂ)) := by
      refine Complex.continuous_ofReal.comp ?_
      simpa only [iteratedDeriv_one] using
        hwindowSmooth.continuous_iteratedDeriv 1 (by simp)
    have hcont_w'' : Continuous (fun p : ℝ ↦ ((iteratedDeriv 2 window p : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hwindowSmooth.continuous_iteratedDeriv 2 (by simp))
    have hcont_K : ContinuousOn K (Set.Icc (-2 : ℝ) 2) := hcont_k0.comp_continuousOn hcont_arg
    have hcont_K' : ContinuousOn K' (Set.Icc (-2 : ℝ) 2) :=
      (Complex.continuous_ofReal.comp_continuousOn hcont_disp'.neg).mul
        (hcont_k1.comp_continuousOn hcont_arg)
    have hcont_K'' : ContinuousOn K'' (Set.Icc (-2 : ℝ) 2) :=
      ((Complex.continuous_ofReal.comp_continuousOn hcont_disp''.neg).mul
        (hcont_k1.comp_continuousOn hcont_arg)).add
        ((Complex.continuous_ofReal.comp_continuousOn hcont_disp'.neg).mul
          ((Complex.continuous_ofReal.comp_continuousOn hcont_disp'.neg).mul
            (hcont_k2.comp_continuousOn hcont_arg)))
    exact ((hcont_w''.continuousOn.mul hcont_K).add
      ((continuousOn_const.mul hcont_w'.continuousOn).mul hcont_K')).add
      (hcont_w.continuousOn.mul hcont_K'')
  have hsecond_int : IntervalIntegrable secondFn volume (-2) 2 := by
    rw [← Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hcont_second
    exact hcont_second.intervalIntegrable
  have hper : inputFn (-2) = inputFn 2 := by
    simp only [inputFn, hm2, hp2, Complex.ofReal_zero, zero_mul]
  have hper' : derivFn (-2) = derivFn 2 := by
    simp only [derivFn, hm2, hp2, hdm2, hdp2, Complex.ofReal_zero, zero_mul, add_zero]
  have hkernel_ord (order : ℕ) (horder : order ≤ 2) (p : ℝ) (hp : p ∈ Set.Icc (-2 : ℝ) 2) :
      ‖iteratedDeriv order kernel (arg p)‖ ≤
        (50 * Real.pi * kernelBound) * coarseProjectionKernel ordinate := by
    obtain ⟨hdisp, _, _⟩ := displacement_bounds hwidth_nonneg hwidth_le (hgap p hp) hshift
    have hdist : |arg p - ordinate| ≤ 2 := by
      simpa only [arg, sub_sub_cancel_left, abs_neg] using hdisp
    have hshift_le := coarseProjectionKernel_le_of_abs_sub_le hdist
    have hker := hkernelBound coarse carrier hcoarse (arg p) horder
    calc
      ‖iteratedDeriv order kernel (arg p)‖
          ≤ kernelBound * (1 + (arg p) ^ 2)⁻¹ ^ 2 := hker
      _ = (kernelBound * (Real.pi / 2)) * coarseProjectionKernel (arg p) := by
            unfold coarseProjectionKernel
            field_simp [Real.pi_ne_zero]
      _ ≤ (kernelBound * (Real.pi / 2)) *
            ((2 * (1 + (2 : ℝ) ^ 2)) ^ 2 * coarseProjectionKernel ordinate) := by
            gcongr
      _ = (50 * Real.pi * kernelBound) * coarseProjectionKernel ordinate := by ring
  let M : ℝ := 5 * windowBound * (50 * Real.pi * kernelBound) * coarseProjectionKernel ordinate
  have hbound_ker_pos : 0 ≤ (50 * Real.pi * kernelBound) * coarseProjectionKernel ordinate :=
    mul_nonneg (by positivity) (coarseProjectionKernel_nonneg ordinate)
  have hnorm_in (p : ℝ) (hp : p ∈ Set.Icc (-2 : ℝ) 2) : ‖inputFn p‖ ≤ M := by
    have hk0 := hkernel_ord 0 (by omega) p hp
    rw [iteratedDeriv_zero] at hk0
    calc
      ‖inputFn p‖ = ‖window p‖ * ‖K p‖ := by
        rw [norm_mul, Complex.norm_real]
      _ ≤ windowBound * ((50 * Real.pi * kernelBound) * coarseProjectionKernel ordinate) :=
        mul_le_mul (hwin0 p) hk0 (norm_nonneg _) hwindowNonneg
      _ ≤ M := by
        dsimp only [M]
        nlinarith
  have hnorm_sec (p : ℝ) (hp : p ∈ Set.Icc (-2 : ℝ) 2) : ‖secondFn p‖ ≤ M := by
    obtain ⟨_, hd1, hd2⟩ := displacement_bounds hwidth_nonneg hwidth_le (hgap p hp) hshift
    have hk0 := hkernel_ord 0 (by omega) p hp
    rw [iteratedDeriv_zero] at hk0
    have hk1 := hkernel_ord 1 (by omega) p hp
    have hk2 := hkernel_ord 2 (by omega) p hp
    have hK' : ‖K' p‖ ≤ (50 * Real.pi * kernelBound) * coarseProjectionKernel ordinate := by
      calc
        ‖K' p‖ = |disp' p| * ‖iteratedDeriv 1 kernel (arg p)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
        _ ≤ 1 * ((50 * Real.pi * kernelBound) * coarseProjectionKernel ordinate) :=
          mul_le_mul hd1 hk1 (norm_nonneg _) zero_le_one
        _ = (50 * Real.pi * kernelBound) * coarseProjectionKernel ordinate := one_mul _
    have hK'' : ‖K'' p‖ ≤ 2 * ((50 * Real.pi * kernelBound) * coarseProjectionKernel ordinate) := by
      calc
        ‖K'' p‖ ≤ ‖((-disp'' p : ℝ) : ℂ) * iteratedDeriv 1 kernel (arg p)‖ +
            ‖((-disp' p : ℝ) : ℂ) *
              (((-disp' p : ℝ) : ℂ) * iteratedDeriv 2 kernel (arg p))‖ :=
          norm_add_le _ _
        _ = |disp'' p| * ‖iteratedDeriv 1 kernel (arg p)‖ +
            |disp' p| * (|disp' p| * ‖iteratedDeriv 2 kernel (arg p)‖) := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
        _ ≤ 1 * ((50 * Real.pi * kernelBound) * coarseProjectionKernel ordinate) +
            1 * (1 * ((50 * Real.pi * kernelBound) * coarseProjectionKernel ordinate)) := by
          gcongr
        _ = 2 * ((50 * Real.pi * kernelBound) * coarseProjectionKernel ordinate) := by ring
    calc
      ‖secondFn p‖ ≤ ‖((iteratedDeriv 2 window p : ℝ) : ℂ) * K p‖ +
          ‖2 * ((deriv window p : ℝ) : ℂ) * K' p‖ + ‖(window p : ℂ) * K'' p‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
      _ = ‖iteratedDeriv 2 window p‖ * ‖K p‖ +
          2 * ‖deriv window p‖ * ‖K' p‖ + ‖window p‖ * ‖K'' p‖ := by
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real]
      _ ≤ windowBound * ((50 * Real.pi * kernelBound) * coarseProjectionKernel ordinate) +
          2 * windowBound * ((50 * Real.pi * kernelBound) * coarseProjectionKernel ordinate) +
          windowBound * (2 * ((50 * Real.pi * kernelBound) * coarseProjectionKernel ordinate)) := by
        gcongr
        · exact hwin2 p hp
        · exact hwin1 p hp
        · exact hwin0 p
      _ = M := by
        dsimp only [M]
        ring
  have hmain := norm_fourierCoeffOn_le_of_hasDerivAt (by norm_num : (-2 : ℝ) < 2)
    hinput_deriv hderiv_deriv hsecond_int hper hper' hnorm_in hnorm_sec index
  refine hmain.trans_eq ?_
  dsimp only [c0, M]
  ring

theorem norm_fourierCoeffOn_window_mul_integral_fourierInv_frequencyBlockSymbol_le
    {window cutoff bump : ℝ → ℝ}
    (hwindowSmooth : ContDiff ℝ ∞ window)
    (hwindowSupport : Function.support window ⊆ Set.Ioo (-2 : ℝ) 2)
    (hcutoffSmooth : ContDiff ℝ ∞ cutoff)
    (hbumpSmooth : ContDiff ℝ ∞ bump)
    (hcutoffSupport : HasCompactSupport cutoff)
    (hbumpSupport : HasCompactSupport bump) :
    ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ (coarse carrier coord center width shift ordinate : ℝ)
        (input : ℝ → ℝ) (index : ℤ),
        1 ≤ coarse →
        0 ≤ width →
        width ≤ 1 / 16 →
        (∀ parameter ∈ Set.Icc (-2 : ℝ) 2, 1 / 2 ≤ coord - (center + width * parameter)) →
        shift ∈ Set.Icc (0 : ℝ) 1 →
        Integrable input →
        (∀ᵐ ordinate' : ℝ ∂volume, 0 ≤ input ordinate') →
        ‖fourierCoeffOn (by norm_num : (-2 : ℝ) < 2)
            (fun parameter ↦ (window parameter : ℂ) * ∫ ordinate' : ℝ,
              (𝓕⁻ (fun frequency : ℝ ↦
                (frequencyBlockSymbol cutoff bump coarse carrier frequency : ℂ)))
                (ordinate - shift / (coord - (center + width * parameter)) - ordinate') *
                (Complex.exp (-2 * Real.pi * Complex.I * carrier * ordinate') *
                  (input ordinate' : ℂ)))
            index‖ ≤
          constant *
            (∫ ordinate' : ℝ, coarseProjectionKernel (ordinate - ordinate') * input ordinate') /
            (1 + |(index : ℝ)|) ^ 2 := by
  obtain ⟨kernelBound, hkernelNonneg, hkernelBound⟩ :=
    norm_iteratedDeriv_fourierInv_frequencyBlockSymbol_le hcutoffSmooth hbumpSmooth
      hcutoffSupport hbumpSupport
  obtain ⟨windowBound, hwindowNonneg, hwin0, _, _, _, _, _, _⟩ :=
    window_bounds_and_vanishing hwindowSmooth hwindowSupport
  obtain ⟨constant, hconstNonneg, hpt⟩ :=
    norm_fourierCoeffOn_window_mul_fourierInv_frequencyBlockSymbol_le hwindowSmooth hwindowSupport
      hcutoffSmooth hbumpSmooth hcutoffSupport hbumpSupport
  refine ⟨constant, hconstNonneg, ?_⟩
  intro coarse carrier coord center width shift ordinate input index hcoarse hwidth_nonneg
    hwidth_le hgap hshift hinput hnonneg
  let kernel : ℝ → ℂ :=
    𝓕⁻ (fun freq : ℝ ↦ (frequencyBlockSymbol cutoff bump coarse carrier freq : ℂ))
  let disp : ℝ → ℝ := fun p ↦ shift / (coord - (center + width * p))
  let phase : ℝ → ℂ := fun ordinate' ↦
    Complex.exp (-2 * Real.pi * Complex.I * carrier * ordinate') * (input ordinate' : ℂ)
  let joint : ℝ → ℝ → ℂ := fun p ordinate' ↦
    fourier (-index) (p : AddCircle (2 - (-2 : ℝ))) •
      ((window p : ℂ) * (kernel (ordinate - disp p - ordinate') * phase ordinate'))
  have hphase_norm (ordinate' : ℝ) : ‖phase ordinate'‖ = ‖input ordinate'‖ := by
    have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * carrier * ordinate')‖ = 1 := by
      rw [show (-2 * Real.pi * Complex.I * carrier * ordinate') =
          ((- (2 * Real.pi * carrier * ordinate') : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hexp, one_mul, Complex.norm_real]
  have hphase_int : Integrable phase := by
    have hcont : Continuous (fun ordinate' : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * carrier * ordinate')) := by fun_prop
    refine (Complex.ofRealCLM.integrable_comp hinput).bdd_mul (c := 1)
      hcont.aestronglyMeasurable (ae_of_all _ fun ordinate' ↦ ?_)
    rw [show (-2 * Real.pi * Complex.I * carrier * ordinate') =
        ((- (2 * Real.pi * carrier * ordinate') : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hkernel_bdd (w : ℝ) : ‖kernel w‖ ≤ kernelBound := by
    have hle := hkernelBound coarse carrier hcoarse w (order := 0) (by omega)
    rw [iteratedDeriv_zero] at hle
    have hinv : (1 + w ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg w])
    have hinvSq : (1 + w ^ 2)⁻¹ ^ 2 ≤ 1 := by
      nlinarith [inv_nonneg.mpr (by positivity : 0 ≤ 1 + w ^ 2), hinv]
    exact hle.trans (mul_le_of_le_one_right hkernelNonneg hinvSq)
  have hcont_kernel : Continuous kernel := by
    simpa only [iteratedDeriv_zero] using
      continuous_iteratedDeriv_fourierInv_frequencyBlockSymbol hcutoffSmooth.continuous
        hbumpSmooth.continuous hbumpSupport coarse carrier 0
  have : Fact (volume (Set.uIoc (-2 : ℝ) 2) < ⊤) := ⟨by
    rw [Set.uIoc_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    exact measure_Ioc_lt_top⟩
  have hmeas_joint :
      AEStronglyMeasurable (Function.uncurry joint)
        ((volume.restrict (Set.uIoc (-2 : ℝ) 2)).prod volume) := by
    have h1 : Measurable (fun z : ℝ × ℝ ↦
        fourier (-index) (z.1 : AddCircle (2 - (-2 : ℝ))) •
          ((window z.1 : ℂ) * kernel (ordinate - disp z.1 - z.2))) := by
      have hf : Continuous (fun p : ℝ ↦ fourier (-index) (p : AddCircle (2 - (-2 : ℝ)))) :=
        (fourier (-index)).continuous.comp (AddCircle.continuous_mk' _)
      have hw : Continuous (fun p : ℝ ↦ (window p : ℂ)) :=
        Complex.continuous_ofReal.comp hwindowSmooth.continuous
      have hdisp : Measurable disp :=
        measurable_const.div (measurable_const.sub (measurable_const.add
          (measurable_const.mul measurable_id)))
      have hk : Measurable (fun z : ℝ × ℝ ↦ kernel (ordinate - disp z.1 - z.2)) :=
        hcont_kernel.measurable.comp
          ((measurable_const.sub (hdisp.comp measurable_fst)).sub measurable_snd)
      exact (hf.measurable.comp measurable_fst).smul
        ((hw.measurable.comp measurable_fst).mul hk)
    have h2 : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ phase z.2)
        ((volume.restrict (Set.uIoc (-2 : ℝ) 2)).prod volume) :=
      (hphase_int.comp_snd (volume.restrict (Set.uIoc (-2 : ℝ) 2))).aestronglyMeasurable
    refine (h1.aestronglyMeasurable.mul h2).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [Function.uncurry, joint, Pi.mul_apply]
    simp only [smul_mul_assoc, mul_assoc]
  have hint_joint :
      Integrable (Function.uncurry joint)
        ((volume.restrict (Set.uIoc (-2 : ℝ) 2)).prod volume) := by
    have hmaj : Integrable (fun z : ℝ × ℝ ↦ (windowBound * kernelBound) * ‖phase z.2‖)
        ((volume.restrict (Set.uIoc (-2 : ℝ) 2)).prod volume) :=
      (hphase_int.norm.const_mul (windowBound * kernelBound)).comp_snd _
    refine hmaj.mono hmeas_joint (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hwindowNonneg hkernelNonneg) (norm_nonneg _))]
    dsimp only [Function.uncurry, joint]
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, norm_mul, norm_mul, Complex.norm_real]
    have hm : ‖window z.1‖ * (‖kernel (ordinate - disp z.1 - z.2)‖ * ‖phase z.2‖) ≤
        windowBound * (kernelBound * ‖phase z.2‖) := by
      gcongr
      · exact hwin0 z.1
      · exact hkernel_bdd _
    exact hm.trans_eq (by ring)
  have hcoeff_pt (ordinate' : ℝ) :
      fourierCoeffOn (by norm_num : (-2 : ℝ) < 2)
          (fun parameter ↦ (window parameter : ℂ) *
            kernel (ordinate - disp parameter - ordinate'))
          index * phase ordinate' =
        (1 / (2 - (-2 : ℝ))) •
          ∫ parameter in (-2 : ℝ)..2, joint parameter ordinate' := by
    rw [fourierCoeffOn_eq_integral]
    have hpull2 :
        (∫ parameter in (-2 : ℝ)..2, joint parameter ordinate') =
          (∫ parameter in (-2 : ℝ)..2,
            fourier (-index) (parameter : AddCircle (2 - (-2 : ℝ))) •
              ((window parameter : ℂ) * kernel (ordinate - disp parameter - ordinate'))) *
            phase ordinate' := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun parameter _ ↦ ?_
      dsimp only [joint]
      rw [← mul_assoc, smul_mul_assoc]
    rw [hpull2, smul_mul_assoc]
  have hcoeff_eq :
      fourierCoeffOn (by norm_num : (-2 : ℝ) < 2)
          (fun parameter ↦ (window parameter : ℂ) * ∫ ordinate' : ℝ,
            kernel (ordinate - disp parameter - ordinate') * phase ordinate')
          index =
        ∫ ordinate' : ℝ,
          fourierCoeffOn (by norm_num : (-2 : ℝ) < 2)
            (fun parameter ↦ (window parameter : ℂ) *
              kernel (ordinate - disp parameter - ordinate'))
            index * phase ordinate' := by
    rw [fourierCoeffOn_eq_integral]
    have hpull1 :
        (∫ parameter in (-2 : ℝ)..2,
          fourier (-index) (parameter : AddCircle (2 - (-2 : ℝ))) •
            ((window parameter : ℂ) * ∫ ordinate' : ℝ,
              kernel (ordinate - disp parameter - ordinate') * phase ordinate')) =
          ∫ parameter in (-2 : ℝ)..2, ∫ ordinate' : ℝ, joint parameter ordinate' := by
      refine intervalIntegral.integral_congr fun parameter _ ↦ ?_
      rw [← integral_const_mul, ← integral_smul]
    rw [hpull1, intervalIntegral_integral_swap hint_joint, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun ordinate' ↦ ?_)
    exact (hcoeff_pt ordinate').symm
  have hrhs_int : Integrable (fun ordinate' : ℝ ↦
      (constant / (1 + |(index : ℝ)|) ^ 2) *
        (coarseProjectionKernel (ordinate - ordinate') * input ordinate')) := by
    have hcpk : Integrable (fun ordinate' : ℝ ↦
        coarseProjectionKernel (ordinate - ordinate') * input ordinate') := by
      refine hinput.bdd_mul (c := 2 / Real.pi) ?_ (ae_of_all _ fun ordinate' ↦ ?_)
      · exact (continuous_coarseProjectionKernel.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (coarseProjectionKernel_nonneg _)]
        unfold coarseProjectionKernel
        have hinv : (1 + (ordinate - ordinate') ^ 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [sq_nonneg (ordinate - ordinate')])
        have hinvSq : (1 + (ordinate - ordinate') ^ 2)⁻¹ ^ 2 ≤ 1 := by
          nlinarith [inv_nonneg.mpr (by positivity : 0 ≤ 1 + (ordinate - ordinate') ^ 2), hinv]
        exact mul_le_of_le_one_right (by positivity) hinvSq
    exact hcpk.const_mul _
  have hlhs_int : Integrable (fun ordinate' : ℝ ↦
      ‖fourierCoeffOn (by norm_num : (-2 : ℝ) < 2)
          (fun parameter ↦ (window parameter : ℂ) *
            kernel (ordinate - disp parameter - ordinate'))
          index * phase ordinate'‖) := by
    have hint_swap : Integrable (fun ordinate' : ℝ ↦
        (1 / (2 - (-2 : ℝ))) •
          ∫ parameter in (-2 : ℝ)..2, joint parameter ordinate') volume := by
      have hint_base := (hint_joint.swap.integral_prod_left).smul (1 / (2 - (-2 : ℝ)))
      refine hint_base.congr (ae_of_all _ fun ordinate' ↦ ?_)
      dsimp only [Function.uncurry, Function.comp_apply, Prod.swap, Pi.smul_apply]
      rw [Set.uIoc_of_le (by norm_num : (-2 : ℝ) ≤ 2),
        ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    refine hint_swap.norm.congr (ae_of_all _ fun ordinate' ↦ ?_)
    dsimp only
    rw [hcoeff_pt ordinate']
  rw [hcoeff_eq]
  calc
    ‖∫ ordinate' : ℝ,
        fourierCoeffOn (by norm_num : (-2 : ℝ) < 2)
          (fun parameter ↦ (window parameter : ℂ) *
            kernel (ordinate - disp parameter - ordinate'))
          index * phase ordinate'‖
        ≤ ∫ ordinate' : ℝ,
            ‖fourierCoeffOn (by norm_num : (-2 : ℝ) < 2)
              (fun parameter ↦ (window parameter : ℂ) *
                kernel (ordinate - disp parameter - ordinate'))
              index * phase ordinate'‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ ordinate' : ℝ, (constant / (1 + |(index : ℝ)|) ^ 2) *
          (coarseProjectionKernel (ordinate - ordinate') * input ordinate') := by
          refine integral_mono_ae hlhs_int hrhs_int ?_
          filter_upwards [hnonneg] with ordinate' hord_nonneg
          have hbound_pt := hpt coarse carrier coord center width shift (ordinate - ordinate') index
            hcoarse hwidth_nonneg hwidth_le hgap hshift
          simp_rw [sub_right_comm ordinate ordinate'] at hbound_pt
          rw [norm_mul, hphase_norm, Real.norm_of_nonneg hord_nonneg]
          calc
            ‖fourierCoeffOn (by norm_num : (-2 : ℝ) < 2)
                (fun parameter ↦ (window parameter : ℂ) *
                  kernel (ordinate - disp parameter - ordinate'))
                index‖ * input ordinate'
                ≤ (constant * coarseProjectionKernel (ordinate - ordinate') /
                    (1 + |(index : ℝ)|) ^ 2) * input ordinate' :=
                  mul_le_mul_of_nonneg_right hbound_pt hord_nonneg
            _ = (constant / (1 + |(index : ℝ)|) ^ 2) *
                  (coarseProjectionKernel (ordinate - ordinate') * input ordinate') := by
                  ring
    _ = constant *
          (∫ ordinate' : ℝ, coarseProjectionKernel (ordinate - ordinate') * input ordinate') /
          (1 + |(index : ℝ)|) ^ 2 := by
          rw [integral_const_mul]
          ring

theorem norm_fourierCoeffOn_window_mul_integral_fourierInv_frequencyBlockSymbol_unshifted_le
    {window cutoff bump : ℝ → ℝ}
    (hwindowSmooth : ContDiff ℝ ∞ window)
    (hwindowSupport : Function.support window ⊆ Set.Ioo (-2 : ℝ) 2)
    (hcutoffSmooth : ContDiff ℝ ∞ cutoff)
    (hbumpSmooth : ContDiff ℝ ∞ bump)
    (hcutoffSupport : HasCompactSupport cutoff)
    (hbumpSupport : HasCompactSupport bump) :
    ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ (coarse carrier ordinate : ℝ) (input : ℝ → ℝ) (index : ℤ),
        1 ≤ coarse →
        Integrable input →
        (∀ᵐ ordinate' : ℝ ∂volume, 0 ≤ input ordinate') →
        ‖fourierCoeffOn (by norm_num : (-2 : ℝ) < 2)
            (fun parameter ↦ (window parameter : ℂ) * ∫ ordinate' : ℝ,
              (𝓕⁻ (fun frequency : ℝ ↦
                (frequencyBlockSymbol cutoff bump coarse carrier frequency : ℂ)))
                (ordinate - ordinate') *
                (Complex.exp (-2 * Real.pi * Complex.I * carrier * ordinate') *
                  (input ordinate' : ℂ)))
            index‖ ≤
          constant *
            (∫ ordinate' : ℝ, coarseProjectionKernel (ordinate - ordinate') * input ordinate') /
            (1 + |(index : ℝ)|) ^ 2 := by
  obtain ⟨constant, hconstNonneg, hshifted⟩ :=
    norm_fourierCoeffOn_window_mul_integral_fourierInv_frequencyBlockSymbol_le
      hwindowSmooth hwindowSupport hcutoffSmooth hbumpSmooth hcutoffSupport hbumpSupport
  refine ⟨constant, hconstNonneg, ?_⟩
  intro coarse carrier ordinate input index hcoarse hinput hnonneg
  have h := hshifted coarse carrier 1 0 0 0 ordinate input index hcoarse le_rfl (by norm_num)
    (fun _ _ ↦ by norm_num) ⟨le_rfl, zero_le_one⟩ hinput hnonneg
  simpa only [zero_div, sub_zero] using h

end Erdos352
