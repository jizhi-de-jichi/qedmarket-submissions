/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Mathlib.Data.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Set

namespace Erdos352

theorem abs_inv_cube_sub_inv_cube_bounds {lower upper first second : ℝ}
    (hlower : 0 < lower) (hfirst : lower ≤ first) (hsecond : lower ≤ second)
    (hfirst' : first ≤ upper) (hsecond' : second ≤ upper) :
    3 * lower ^ 2 / upper ^ 6 * |second - first| ≤ |(first ^ 3)⁻¹ - (second ^ 3)⁻¹| ∧
    |(first ^ 3)⁻¹ - (second ^ 3)⁻¹| ≤ 3 * upper ^ 2 / lower ^ 6 * |second - first| := by
  have hfirstPos := hlower.trans_le hfirst
  have hsecondPos := hlower.trans_le hsecond
  have hupper := hfirstPos.trans_le hfirst'
  let coefficient := (second ^ 2 + second * first + first ^ 2) / (first ^ 3 * second ^ 3)
  have hcoefficient : 0 ≤ coefficient := by
    dsimp only [coefficient]
    positivity
  have hid : (first ^ 3)⁻¹ - (second ^ 3)⁻¹ = coefficient * (second - first) := by
    dsimp only [coefficient]
    field_simp [hfirstPos.ne', hsecondPos.ne']
    ring
  have hlowNum : 3 * lower ^ 2 ≤ second ^ 2 + second * first + first ^ 2 := by
    calc
      _ = lower ^ 2 + lower * lower + lower ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hhighNum : second ^ 2 + second * first + first ^ 2 ≤ 3 * upper ^ 2 := by
    calc
      _ ≤ upper ^ 2 + upper * upper + upper ^ 2 := by gcongr
      _ = _ := by ring
  have hlowDen : lower ^ 6 ≤ first ^ 3 * second ^ 3 := by
    calc
      _ = lower ^ 3 * lower ^ 3 := by ring
      _ ≤ _ := by gcongr
  have hhighDen : first ^ 3 * second ^ 3 ≤ upper ^ 6 := by
    calc
      _ ≤ upper ^ 3 * upper ^ 3 := by gcongr
      _ = _ := by ring
  rw [hid, abs_mul, abs_of_nonneg hcoefficient]
  exact ⟨mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hlowNum
      (by positivity) hhighDen) (abs_nonneg _),
    mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hhighNum
      (by positivity) hlowDen) (abs_nonneg _)⟩

private theorem exists_sub_eq_mul_deriv_of_segment {function derivative : ℝ → ℝ}
    {domain : Set ℝ} (hconvex : Convex ℝ domain) {first second : ℝ}
    (hfirst : first ∈ domain) (hsecond : second ∈ domain)
    (hderiv : ∀ point ∈ domain, HasDerivAt function (derivative point) point) :
    ∃ point ∈ domain, function second - function first =
      (second - first) * derivative point := by
  let path (param : ℝ) := first + param * (second - first)
  have hpath param (hparam : param ∈ Icc (0 : ℝ) 1) : path param ∈ domain :=
    hconvex.add_smul_sub_mem hfirst hsecond hparam
  have hcomp param (hparam : param ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (function ∘ path) (derivative (path param) * (second - first)) param := by
    have hpathDeriv : HasDerivAt path (second - first) param := by
      simpa only [path, id_eq, one_mul] using
        ((hasDerivAt_id param).mul_const (second - first)).const_add first
    exact (hderiv _ (hpath _ hparam)).comp param hpathDeriv
  obtain ⟨param, hparam, heq⟩ := exists_hasDerivAt_eq_slope (function ∘ path)
    (fun param ↦ derivative (path param) * (second - first)) zero_lt_one
    (fun param hparam ↦ (hcomp param hparam).continuousAt.continuousWithinAt)
    (fun param hparam ↦ hcomp param (Ioo_subset_Icc_self hparam))
  refine ⟨path param, hpath param (Ioo_subset_Icc_self hparam), ?_⟩
  have hlast : first + (second - first) = second := by ring
  rw [mul_comm]
  simpa only [Function.comp_apply, path, zero_mul, add_zero, one_mul, hlast,
    sub_zero, div_one] using heq.symm

private theorem exists_sub_sub_eq_mul_secondDeriv {function derivative secondDeriv : ℝ → ℝ}
    {lower upper first second shift : ℝ}
    (hfirst : first ∈ Icc lower upper) (hsecond : second ∈ Icc lower upper)
    (hfirstShift : first + shift ∈ Icc lower upper)
    (hsecondShift : second + shift ∈ Icc lower upper)
    (hderiv : ∀ point ∈ Icc lower upper, HasDerivAt function (derivative point) point)
    (hsecondDeriv : ∀ point ∈ Icc lower upper,
      HasDerivAt derivative (secondDeriv point) point) :
    ∃ point ∈ Icc lower upper,
      function (second + shift) - function second - (function (first + shift) - function first) =
        (second - first) * shift * secondDeriv point := by
  let domain := Icc lower upper ∩ (· + shift) ⁻¹' Icc lower upper
  have hdomain : Convex ℝ domain := by
    have hshift : Convex ℝ ((· + shift) ⁻¹' Icc lower upper) := by
      have heq : ((· + shift) ⁻¹' Icc lower upper) = Icc (lower - shift) (upper - shift) := by
        ext point
        simp only [mem_preimage, mem_Icc, sub_le_iff_le_add, le_sub_iff_add_le]
      rw [heq]
      exact convex_Icc _ _
    exact (convex_Icc _ _).inter hshift
  have hcomp point (hpoint : point ∈ domain) :
      HasDerivAt (fun coord ↦ function (coord + shift) - function coord)
        (derivative (point + shift) - derivative point) point := by
    exact ((hderiv (point + shift) hpoint.2).comp_add_const point shift).sub (hderiv point hpoint.1)
  obtain ⟨middle, hmiddle, heq⟩ := exists_sub_eq_mul_deriv_of_segment hdomain
    (show first ∈ domain from ⟨hfirst, hfirstShift⟩)
    (show second ∈ domain from ⟨hsecond, hsecondShift⟩) hcomp
  obtain ⟨point, hpoint, hderivEq⟩ := exists_sub_eq_mul_deriv_of_segment (convex_Icc lower upper)
    hmiddle.1 hmiddle.2 hsecondDeriv
  refine ⟨point, hpoint, ?_⟩
  rw [heq, hderivEq, mul_assoc, add_sub_cancel_left]

theorem abs_zpow_sub_zpow_sub_bounds {lower upper first second shift : ℝ}
    (hlower : 0 < lower) (hfirst : first ∈ Icc lower upper) (hsecond : second ∈ Icc lower upper)
    (hfirstShift : first + shift ∈ Icc lower upper)
    (hsecondShift : second + shift ∈ Icc lower upper) (order : ℕ) :
    (order : ℝ) * (order + 1) / upper ^ (order + 2) * |(second - first) * shift| ≤
        |(second + shift) ^ (-(order : ℤ)) - second ^ (-(order : ℤ)) -
          ((first + shift) ^ (-(order : ℤ)) - first ^ (-(order : ℤ)))| ∧
      |(second + shift) ^ (-(order : ℤ)) - second ^ (-(order : ℤ)) -
          ((first + shift) ^ (-(order : ℤ)) - first ^ (-(order : ℤ)))| ≤
        (order : ℝ) * (order + 1) / lower ^ (order + 2) * |(second - first) * shift| := by
  let function (point : ℝ) := point ^ (-(order : ℤ))
  let derivative (point : ℝ) := -(order : ℝ) * point ^ (-(order : ℤ) - 1)
  let secondDeriv (point : ℝ) := (order : ℝ) * (order + 1) * point ^ (-(order : ℤ) - 2)
  have hderiv point (hpoint : point ∈ Icc lower upper) :
      HasDerivAt function (derivative point) point := by
    simpa only [function, derivative, Int.cast_neg, Int.cast_natCast] using
      hasDerivAt_zpow (-(order : ℤ)) point (Or.inl (hlower.trans_le hpoint.1).ne')
  have hsecondDeriv point (hpoint : point ∈ Icc lower upper) :
      HasDerivAt derivative (secondDeriv point) point := by
    have hpointPos := hlower.trans_le hpoint.1
    have hexponent : -(order : ℤ) - 1 - 1 = -(order : ℤ) - 2 := by ring
    refine ((hasDerivAt_zpow (-(order : ℤ) - 1) point (Or.inl hpointPos.ne')).const_mul
      (-(order : ℝ))).congr_deriv ?_
    simp only [secondDeriv, hexponent, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
    ring
  obtain ⟨point, hpoint, heq⟩ := exists_sub_sub_eq_mul_secondDeriv hfirst hsecond hfirstShift
    hsecondShift hderiv hsecondDeriv
  have hpointPos := hlower.trans_le hpoint.1
  have hupper := hpointPos.trans_le hpoint.2
  have hcast : -(order : ℤ) - 2 = -((order + 2 : ℕ) : ℤ) := by
    push_cast
    ring
  have hformula : secondDeriv point = (order : ℝ) * (order + 1) / point ^ (order + 2) := by
    simp only [secondDeriv, hcast, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have hcoefficient : 0 ≤ (order : ℝ) * (order + 1) := by positivity
  have hdiff : (second + shift) ^ (-(order : ℤ)) - second ^ (-(order : ℤ)) -
      ((first + shift) ^ (-(order : ℤ)) - first ^ (-(order : ℤ))) =
        (second - first) * shift * ((order : ℝ) * (order + 1) / point ^ (order + 2)) := by
    simpa only [function, hformula] using heq
  have hnonneg : 0 ≤ (order : ℝ) * (order + 1) / point ^ (order + 2) :=
    div_nonneg hcoefficient (by positivity)
  simp only [hdiff, abs_mul, abs_of_nonneg hnonneg]
  constructor
  · rw [mul_comm (_ * _) (_ / _)]
    gcongr
    exact hpoint.2
  · rw [mul_comm (_ / _) _]
    gcongr
    exact hpoint.1

end Erdos352
