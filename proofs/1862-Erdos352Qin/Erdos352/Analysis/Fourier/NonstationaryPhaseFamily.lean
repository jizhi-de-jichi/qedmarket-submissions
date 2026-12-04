module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Erdos352.Analysis.Fourier.NonstationaryPhaseSpeed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv

public section

open Filter Set
open scoped ContDiff Topology

namespace Erdos352

private noncomputable def sliceDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (family : E × ℝ → F) (point : E × ℝ) : F :=
  fderiv ℝ family point (0, 1)

private theorem contDiff_sliceDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {family : E × ℝ → F} (hf : ContDiff ℝ ∞ family) :
    ContDiff ℝ ∞ (sliceDeriv family) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem hasDerivAt_sliceDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {family : E × ℝ → F} (hf : ContDiff ℝ ∞ family)
    (param : E) (point : ℝ) :
    HasDerivAt (fun value ↦ family (param, value)) (sliceDeriv family (param, point)) point :=
  (hf.differentiable (by simp) (param, point)).hasFDerivAt.comp_hasDerivAt point
    ((hasDerivAt_const point param).prodMk (hasDerivAt_id point))

private theorem exists_norm_bound_on_compact {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] {domain : Set E} (hcompact : IsCompact domain)
    {family : E → F} (hf : Continuous family) :
    ∃ bound : ℝ, 1 ≤ bound ∧ ∀ point ∈ domain, ‖family point‖ ≤ bound := by
  obtain ⟨bound, hbound⟩ := (hcompact.image hf.norm).bddAbove
  exact ⟨max 1 bound, le_max_left _ _, fun point hp ↦
    (hbound (mem_image_of_mem _ hp)).trans (le_max_right _ _)⟩

theorem exists_norm_intervalIntegral_cexp_mul_le_of_contDiff_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {parameters : Set E}
    (hparameters : IsCompact parameters) {lower upper : ℝ} (hinterval : lower ≤ upper)
    {amplitude : E × ℝ → ℂ} {perturbation : E × ℝ → ℝ}
    (hamplitude : ContDiff ℝ ∞ amplitude) (hperturbation : ContDiff ℝ ∞ perturbation)
    (hend : ∀ param ∈ parameters,
      (fun point ↦ amplitude (param, point)) =ᶠ[𝓝 lower] 0 ∧
      (fun point ↦ amplitude (param, point)) =ᶠ[𝓝 upper] 0) :
    ∃ linearBound constant : ℝ, 0 ≤ linearBound ∧ 0 ≤ constant ∧
      ∀ param ∈ parameters, ∀ scale linear : ℝ, 0 < scale → linearBound ≤ |linear| →
        ‖∫ point in lower..upper,
          Complex.exp ((↑(scale * (linear * point + perturbation (param, point))) : ℂ) *
            Complex.I) * amplitude (param, point)‖ ≤ constant / (scale * |linear|) ^ (3 : ℕ) := by
  have hcA₁ := contDiff_sliceDeriv hamplitude
  have hcA₂ := contDiff_sliceDeriv hcA₁
  have hcA₃ := contDiff_sliceDeriv hcA₂
  have hcG₁ := contDiff_sliceDeriv hperturbation
  have hcG₂ := contDiff_sliceDeriv hcG₁
  have hcG₃ := contDiff_sliceDeriv hcG₂
  have hcG₄ := contDiff_sliceDeriv hcG₃
  have hcompact := hparameters.prod (isCompact_Icc (a := lower) (b := upper))
  obtain ⟨boundA, hbA, hA⟩ := exists_norm_bound_on_compact hcompact
    (((hamplitude.continuous.prodMk hcA₁.continuous).prodMk hcA₂.continuous).prodMk hcA₃.continuous)
  obtain ⟨boundG, hbG, hG⟩ := exists_norm_bound_on_compact hcompact
    (((hcG₁.continuous.prodMk hcG₂.continuous).prodMk hcG₃.continuous).prodMk hcG₄.continuous)
  refine ⟨2 * boundG, 24 * boundA * 96 ^ (3 : ℕ) * (upper - lower), by positivity,
    mul_nonneg (by positivity) (sub_nonneg.mpr hinterval), ?_⟩
  intro param hp scale linear hs hl
  let toComplex : ℝ → ℂ := fun value ↦ (value : ℂ) * Complex.I
  have hnorm (value : ℝ) : ‖toComplex value‖ = |value| := by
    simp [toComplex, Complex.norm_real, Real.norm_eq_abs]
  have hderiv {family : ℝ → ℝ} {speed point : ℝ} (hd : HasDerivAt family speed point) :
      HasDerivAt (fun value ↦ toComplex (family value)) (toComplex speed) point :=
    hd.ofReal_comp.mul_const Complex.I
  have hdA (point : ℝ) := hasDerivAt_sliceDeriv hamplitude param point
  have hdA₁ (point : ℝ) := hasDerivAt_sliceDeriv hcA₁ param point
  have hdA₂ (point : ℝ) := hasDerivAt_sliceDeriv hcA₂ param point
  have hdG (point : ℝ) := hasDerivAt_sliceDeriv hperturbation param point
  have hdG₁ (point : ℝ) := hasDerivAt_sliceDeriv hcG₁ param point
  have hdG₂ (point : ℝ) := hasDerivAt_sliceDeriv hcG₂ param point
  have hdG₃ (point : ℝ) := hasDerivAt_sliceDeriv hcG₃ param point
  have hz {point : ℝ} (ht : (fun value ↦ amplitude (param, value)) =ᶠ[𝓝 point] 0) :
      amplitude (param, point) = 0 ∧ sliceDeriv amplitude (param, point) = 0 ∧
        sliceDeriv (sliceDeriv amplitude) (param, point) = 0 := by
    have hfirst : (fun value ↦ sliceDeriv amplitude (param, value)) =ᶠ[𝓝 point] 0 := by
      filter_upwards [ht.deriv] with value hv
      have hzero : deriv (0 : ℝ → ℂ) value = 0 := deriv_const value (0 : ℂ)
      simpa only [(hdA value).deriv, Pi.zero_apply, hzero] using hv
    have hsecond := hfirst.deriv_eq
    rw [(hdA₁ point).deriv] at hsecond
    exact ⟨ht.eq_of_nhds, hfirst.eq_of_nhds, by simpa using hsecond⟩
  obtain ⟨hlo, hlo₁, hlo₂⟩ := hz (hend param hp).1
  obtain ⟨hhi, hhi₁, hhi₂⟩ := hz (hend param hp).2
  have hlpos : 0 < |linear| := by linarith
  let speedLower := scale * |linear| / 2
  have hspeedLower : 0 < speedLower := by dsimp [speedLower]; positivity
  have hassist (point : ℝ) (ht : point ∈ Icc lower upper) :
      ‖sliceDeriv perturbation (param, point)‖ ≤ boundG ∧
      ‖sliceDeriv (sliceDeriv perturbation) (param, point)‖ ≤ boundG ∧
      ‖sliceDeriv (sliceDeriv (sliceDeriv perturbation)) (param, point)‖ ≤ boundG ∧
      ‖sliceDeriv (sliceDeriv (sliceDeriv (sliceDeriv perturbation))) (param, point)‖ ≤ boundG := by
    simpa only [Prod.norm_def, max_le_iff, and_assoc] using hG (param, point) ⟨hp, ht⟩
  have hGscale {value : ℝ} (hv : ‖value‖ ≤ boundG) :
      ‖toComplex (scale * value)‖ ≤ 1 * speedLower := by
    rw [hnorm, abs_mul, abs_of_pos hs, ← Real.norm_eq_abs]
    have hb : boundG ≤ |linear| / 2 := le_div_iff₀' (by norm_num : (0 : ℝ) < 2) |>.mpr hl
    simpa only [speedLower, one_mul, mul_div_assoc] using
      mul_le_mul_of_nonneg_left (hv.trans hb) hs.le
  have hspeed point (ht : point ∈ Icc lower upper) :
      speedLower ≤ ‖toComplex (scale * (linear + sliceDeriv perturbation (param, point)))‖ := by
    obtain ⟨hfirst, -⟩ := hassist point ht
    rw [hnorm, abs_mul, abs_of_pos hs]
    have htriangle := abs_sub_le (linear + sliceDeriv perturbation (param, point))
      0 (sliceDeriv perturbation (param, point))
    have hsum : |linear| / 2 ≤ |linear + sliceDeriv perturbation (param, point)| := by
      rw [Real.norm_eq_abs] at hfirst
      simp only [add_sub_cancel_right, sub_zero, zero_sub, abs_neg] at htriangle
      linarith
    simpa only [speedLower, mul_div_assoc] using mul_le_mul_of_nonneg_left hsum hs.le
  have hconstant :
      Continuous (fun value : ℝ ↦ toComplex
        (scale * sliceDeriv (sliceDeriv (sliceDeriv (sliceDeriv perturbation)))
          (param, value))) := by
    exact (Complex.continuous_ofReal.comp (continuous_const.mul
      (hcG₄.continuous.comp (continuous_const.prodMk continuous_id)))).mul continuous_const
  have hlinear (point : ℝ) : HasDerivAt (fun value : ℝ ↦ linear * value) linear point := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id point).const_mul linear
  have hbound := norm_intervalIntegral_cexp_mul_le_of_speed_lower_bound_third hinterval
    (fun point _ ↦ hderiv (HasDerivAt.const_mul scale ((hlinear point).add (hdG point))))
    (fun point _ ↦ hderiv (HasDerivAt.const_mul scale ((hdG₁ point).const_add linear)))
    (fun point _ ↦ hderiv ((hdG₂ point).const_mul scale))
    (fun point _ ↦ hderiv ((hdG₃ point).const_mul scale))
    hconstant.continuousOn
    (fun point _ ↦ hdA point) (fun point _ ↦ hdA₁ point) (fun point _ ↦ hdA₂ point)
    (hcA₃.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun point _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    hlo hhi hlo₁ hhi₁ hlo₂ hhi₂ hspeedLower hspeed
    (fun point ht ↦ ⟨hGscale (hassist point ht).2.1, hGscale (hassist point ht).2.2.1,
      hGscale (hassist point ht).2.2.2⟩)
    (fun point ht ↦ by
      simpa only [Prod.norm_def, max_le_iff, and_assoc] using hA (param, point) ⟨hp, ht⟩)
  refine hbound.trans_eq ?_
  dsimp [speedLower]
  field_simp [hs.ne', hlpos.ne']
  ring

end Erdos352
