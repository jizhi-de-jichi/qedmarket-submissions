module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Erdos352.Analysis.Fourier.NonstationaryPhaseFamily
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Erdos352

private theorem exists_norm_integral_cexp_mul_le_of_contDiff_family_snd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {parameters : Set E}
    (hparameters : IsCompact parameters) {box : ℝ} (hbox : 0 ≤ box)
    {amplitude : E × (ℝ × ℝ) → ℂ} {perturbation : E × (ℝ × ℝ) → ℝ}
    (hamplitude : ContDiff ℝ ∞ amplitude) (hperturbation : ContDiff ℝ ∞ perturbation)
    (hsupp : ∀ param ∈ parameters, ∀ point : ℝ × ℝ,
      amplitude (param, point) ≠ 0 → |point.1| ≤ box ∧ |point.2| ≤ box) :
    ∃ displacementBound constant : ℝ, 0 ≤ displacementBound ∧ 0 ≤ constant ∧
      ∀ param ∈ parameters, ∀ scale : ℝ, 0 < scale → ∀ displacement : ℝ × ℝ,
        displacementBound ≤ |displacement.2| →
        ‖∫ point : ℝ × ℝ, Complex.exp ((↑(scale * (displacement.1 * point.1 +
          displacement.2 * point.2 + perturbation (param, point))) : ℂ) * Complex.I) *
          amplitude (param, point)‖ ≤ constant / (scale * |displacement.2|) ^ (3 : ℕ) := by
  let edge := box + 1
  have hedge : 0 < edge := by dsimp [edge]; linarith
  have hinterval : -edge ≤ edge := by linarith
  let reorder : (E × ℝ) × ℝ → E × (ℝ × ℝ) := fun point ↦ (point.1.1, (point.1.2, point.2))
  have hreorder : ContDiff ℝ ∞ reorder := by dsimp [reorder]; fun_prop
  have hend (param : E) (hp : param ∈ parameters) (outer endpoint : ℝ)
      (hendpoint : box < |endpoint|) :
      (fun inner ↦ amplitude (reorder ((param, outer), inner))) =ᶠ[𝓝 endpoint] 0 := by
    have hopen : IsOpen {point : ℝ | box < |point|} := isOpen_lt continuous_const continuous_abs
    have hhood := hopen.mem_nhds (show endpoint ∈ {point : ℝ | box < |point|} from hendpoint)
    filter_upwards [hhood] with inner hinner
    by_contra hn
    exact (not_lt_of_ge (hsupp param hp (outer, inner) hn).2) hinner
  obtain ⟨bound, coefficient, hbound, hcoefficient, hslice⟩ :=
    exists_norm_intervalIntegral_cexp_mul_le_of_contDiff_family
      (hparameters.prod (isCompact_Icc (a := -edge) (b := edge))) hinterval
      (hamplitude.comp hreorder) (hperturbation.comp hreorder)
      (fun param hp ↦ ⟨hend param.1 hp.1 param.2 (-edge)
        (by rw [abs_neg, abs_of_pos hedge]; linarith),
        hend param.1 hp.1 param.2 edge (by rw [abs_of_pos hedge]; linarith)⟩)
  refine ⟨bound, coefficient * (edge - -edge), hbound,
    mul_nonneg hcoefficient (sub_nonneg.mpr hinterval), ?_⟩
  intro param hp scale hs displacement hdisp
  let integrand : ℝ × ℝ → ℂ := fun point ↦
    Complex.exp ((↑(scale * (displacement.1 * point.1 + displacement.2 * point.2 +
      perturbation (param, point))) : ℂ) * Complex.I) * amplitude (param, point)
  have hcontinuous : Continuous integrand := by
    have ha : Continuous (fun point : ℝ × ℝ ↦ amplitude (param, point)) :=
      hamplitude.continuous.comp (continuous_const.prodMk continuous_id)
    have hg : Continuous (fun point : ℝ × ℝ ↦ perturbation (param, point)) :=
      hperturbation.continuous.comp (continuous_const.prodMk continuous_id)
    dsimp only [integrand]
    fun_prop (disch := assumption)
  have hsuppIntegrand : Function.support integrand ⊆ Icc (-box) box ×ˢ Icc (-box) box := by
    intro point hpoint
    have hne : amplitude (param, point) ≠ 0 := by
      intro hzero
      exact hpoint (by simp [integrand, hzero])
    obtain ⟨hleft, hright⟩ := hsupp param hp point hne
    exact ⟨abs_le.mp hleft, abs_le.mp hright⟩
  have hcompact : HasCompactSupport integrand :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure
      (closure_minimal hsuppIntegrand (isClosed_Icc.prod isClosed_Icc))
  have hint : Integrable integrand ((volume : Measure ℝ).prod volume) :=
    hcontinuous.integrable_of_hasCompactSupport hcompact
  have hsubset : Icc (-box) box ⊆ Ioc (-edge) edge := by
    intro point hpoint
    exact ⟨by linarith [hpoint.1], by linarith [hpoint.2]⟩
  rw [show (∫ point, integrand point) = ∫ outer : ℝ, ∫ inner : ℝ, integrand (outer, inner)
    from integral_prod integrand hint]
  have houter : (∫ outer : ℝ, ∫ inner : ℝ, integrand (outer, inner)) =
      ∫ outer in Ioc (-edge) edge, ∫ inner : ℝ, integrand (outer, inner) := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro outer hout
    have hzero (inner : ℝ) : integrand (outer, inner) = 0 := by
      by_contra hn
      exact hout (hsubset (hsuppIntegrand hn).1)
    simp only [hzero, integral_zero]
  rw [houter]
  refine (norm_setIntegral_le_of_norm_le_const
    (C := coefficient / (scale * |displacement.2|) ^ 3)
    ((measure_mono Ioc_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top))
      (fun outer houterPoint ↦ ?_)).trans_eq ?_
  · have hinter : (∫ inner : ℝ, integrand (outer, inner)) =
        ∫ inner in -edge..edge, integrand (outer, inner) := by
      rw [intervalIntegral.integral_of_le hinterval]
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro inner hin
      by_contra hn
      exact hin (hsubset (hsuppIntegrand hn).2)
    rw [hinter]
    let outerPhase := Complex.exp ((↑(scale * (displacement.1 * outer)) : ℂ) * Complex.I)
    let innerIntegrand : ℝ → ℂ := fun inner ↦
      Complex.exp ((↑(scale * (displacement.2 * inner + perturbation (param, (outer, inner)))) : ℂ)
        * Complex.I) * amplitude (param, (outer, inner))
    have hphase (inner : ℝ) : integrand (outer, inner) = outerPhase * innerIntegrand inner := by
      dsimp only [integrand, outerPhase, innerIntegrand]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp only [hphase, intervalIntegral.integral_const_mul, norm_mul, outerPhase,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hslice (param, outer) ⟨hp, Ioc_subset_Icc_self houterPoint⟩ scale displacement.2 hs hdisp
  · rw [Real.volume_real_Ioc_of_le hinterval]
    ring

theorem exists_norm_integral_cexp_mul_le_of_contDiff_family_prod
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {parameters : Set E}
    (hparameters : IsCompact parameters) {box : ℝ} (hbox : 0 ≤ box)
    {amplitude : E × (ℝ × ℝ) → ℂ} {perturbation : E × (ℝ × ℝ) → ℝ}
    (hamplitude : ContDiff ℝ ∞ amplitude) (hperturbation : ContDiff ℝ ∞ perturbation)
    (hsupp : ∀ param ∈ parameters, ∀ point : ℝ × ℝ,
      amplitude (param, point) ≠ 0 → |point.1| ≤ box ∧ |point.2| ≤ box) :
    ∃ displacementBound constant : ℝ, 0 ≤ displacementBound ∧ 0 ≤ constant ∧
      ∀ param ∈ parameters, ∀ scale : ℝ, 0 < scale → ∀ displacement : ℝ × ℝ,
        displacementBound ≤ ‖displacement‖ →
        ‖∫ point : ℝ × ℝ, Complex.exp ((↑(scale * (displacement.1 * point.1 +
          displacement.2 * point.2 + perturbation (param, point))) : ℂ) * Complex.I) *
          amplitude (param, point)‖ ≤ constant / (scale * ‖displacement‖) ^ (3 : ℕ) := by
  obtain ⟨boundSnd, constSnd, hbSnd, hcSnd, hsnd⟩ :=
    exists_norm_integral_cexp_mul_le_of_contDiff_family_snd hparameters hbox hamplitude
      hperturbation hsupp
  let swap : E × (ℝ × ℝ) → E × (ℝ × ℝ) := fun point ↦ (point.1, point.2.2, point.2.1)
  have hswap : ContDiff ℝ ∞ swap := by dsimp [swap]; fun_prop
  obtain ⟨boundFst, constFst, hbFst, hcFst, hfst⟩ :=
    exists_norm_integral_cexp_mul_le_of_contDiff_family_snd hparameters hbox
      (hamplitude.comp hswap) (hperturbation.comp hswap)
      (fun param hp point hn ↦ (hsupp param hp point.swap hn).symm)
  refine ⟨max boundFst boundSnd, max constFst constSnd, hbFst.trans (le_max_left _ _),
    hcFst.trans (le_max_left _ _), ?_⟩
  intro param hp scale hs displacement hbound
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hbound ⊢
  rcases le_total |displacement.1| |displacement.2| with horder | horder
  · rw [max_eq_right horder] at hbound ⊢
    exact (hsnd param hp scale hs displacement ((le_max_right _ _).trans hbound)).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  · rw [max_eq_left horder] at hbound ⊢
    have hmain := hfst param hp scale hs displacement.swap ((le_max_left _ _).trans hbound)
    rw [Measure.volume_eq_prod, ← integral_prod_swap]
    simpa only [Measure.volume_eq_prod, Function.comp_def, swap, Prod.swap,
      add_comm (displacement.1 * _) (displacement.2 * _)] using
      hmain.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

end Erdos352
