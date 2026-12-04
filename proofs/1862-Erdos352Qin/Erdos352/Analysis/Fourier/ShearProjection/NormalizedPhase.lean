module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Erdos352.Analysis.Fourier.NonstationaryPhaseIteration
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Set
open scoped ContDiff

namespace Erdos352

theorem exists_contDiff_split_reciprocalShearPhase :
    ∃ (highPhase : ℝ × (ℝ × ℝ) → ℝ)
      (lowPhase : (ℝ × (ℝ × (ℝ × ℝ))) × ((ℝ × ℝ) × ℝ) → ℝ),
      ContDiff ℝ ∞ highPhase ∧ ContDiff ℝ ∞ lowPhase ∧
      ∀ {anchor ratio highHorizontal highVertical lowHorizontal lowVertical : ℝ}
        (sign : ℝ), 0 ≤ ratio → ratio ≤ 1 / 64 →
        1 / 4 ≤ |highVertical| → 1 / 4 ≤ |lowVertical| →
        |lowHorizontal / lowVertical| ≤ 2 →
        1 / 2 ≤ anchor + ratio * (lowHorizontal / lowVertical) -
          highHorizontal / highVertical →
        (highVertical + sign * ratio * lowVertical) /
            (anchor + ratio * (lowHorizontal / lowVertical) - highHorizontal / highVertical) =
          highPhase (anchor, highHorizontal, highVertical) +
            ratio * lowPhase ((anchor, ratio, highHorizontal, highVertical),
              (lowHorizontal, lowVertical), sign) := by
  obtain ⟨reciprocal, hsmooth, hreciprocal⟩ :=
    exists_contDiff_eqOn_inv_abs_ge (by norm_num : (0 : ℝ) < 1 / 4)
  let affineGap (point : ℝ × (ℝ × ℝ)) := point.1 - point.2.1 * reciprocal point.2.2
  have hsmoothGap : ContDiff ℝ ∞ affineGap := by
    unfold affineGap
    fun_prop
  let base (point : (ℝ × (ℝ × (ℝ × ℝ))) × ((ℝ × ℝ) × ℝ)) :=
    affineGap (point.1.1, point.1.2.2)
  let scaledRight (point : (ℝ × (ℝ × (ℝ × ℝ))) × ((ℝ × ℝ) × ℝ)) :=
    point.2.1.1 * reciprocal point.2.1.2
  let gap (point : (ℝ × (ℝ × (ℝ × ℝ))) × ((ℝ × ℝ) × ℝ)) :=
    base point + point.1.2.1 * scaledRight point
  have hsmoothBase : ContDiff ℝ ∞ base := hsmoothGap.comp (by fun_prop)
  have hsmoothRight : ContDiff ℝ ∞ scaledRight := by
    unfold scaledRight
    fun_prop
  have hsmoothFull : ContDiff ℝ ∞ gap := by
    unfold gap
    fun_prop
  refine ⟨fun point ↦ point.2.2 * reciprocal (affineGap point),
    fun point ↦ (point.2.2 * point.2.1.2 * base point - point.1.2.2.2 * scaledRight point) *
      reciprocal (base point) * reciprocal (gap point), ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · intro anchor ratio highHorizontal highVertical lowHorizontal lowVertical sign hratio
      hratioUpper hhigh hlow hright hgap
    let first := anchor - highHorizontal / highVertical
    let second := lowHorizontal / lowVertical
    have hfull : 1 / 2 ≤ first + ratio * second := by
      dsimp only [first, second]
      linarith only [hgap]
    have hbase : 1 / 4 ≤ first := by
      have hterm : ratio * second ≤ 1 / 32 := calc
        _ ≤ ratio * 2 := mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans hright) hratio
        _ ≤ _ := by linarith only [hratioUpper]
      linarith only [hfull, hterm]
    have hfirst : reciprocal first = first⁻¹ :=
      hreciprocal ((hbase.trans (le_abs_self _)) : 1 / 4 ≤ |first|)
    have hsecond : reciprocal (first + ratio * second) = (first + ratio * second)⁻¹ :=
      hreciprocal (show 1 / 4 ≤ |first + ratio * second| from by
        linarith only [hfull, le_abs_self (first + ratio * second)])
    dsimp only [affineGap, base, scaledRight, gap]
    simp only [hreciprocal hhigh, hreciprocal hlow, ← div_eq_mul_inv]
    change _ = highVertical * reciprocal first + ratio *
      ((sign * lowVertical * first - highVertical * second) * reciprocal first *
        reciprocal (first + ratio * second))
    rw [hfirst, hsecond, show anchor + ratio * (lowHorizontal / lowVertical) -
      highHorizontal / highVertical = first + ratio * second by dsimp [first, second]; ring]
    have hfirstNe : first ≠ 0 := by linarith only [hbase]
    have hfullNe : first + ratio * second ≠ 0 := by linarith only [hfull]
    field_simp
    ring

end Erdos352
