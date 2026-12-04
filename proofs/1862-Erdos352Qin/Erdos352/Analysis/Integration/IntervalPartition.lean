/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

public section

open Set

namespace Erdos352

theorem exists_finset_Ico_cover_of_subset_Icc {radius width : ℝ} (hwidth : 0 < width) :
    ∃ indices : Finset ℤ, ∀ center : ℝ,
      Icc (center - radius) (center + radius) ⊆
        ⋃ index ∈ indices, Ico (center + (index : ℝ) * width)
          (center + ((index : ℝ) + 1) * width) := by
  refine ⟨Finset.Icc ⌊-radius / width⌋ ⌊radius / width⌋, ?_⟩
  intro center point hpoint
  let index := ⌊(point - center) / width⌋
  have hlow : -radius ≤ point - center := by linarith [hpoint.1]
  have hhigh : point - center ≤ radius := by linarith [hpoint.2]
  have hindex : index ∈ Finset.Icc ⌊-radius / width⌋ ⌊radius / width⌋ := by
    apply Finset.mem_Icc.mpr
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hlow hwidth.le),
      Int.floor_mono (div_le_div_of_nonneg_right hhigh hwidth.le)⟩
  have hleft : (index : ℝ) * width ≤ point - center :=
    (le_div_iff₀ hwidth).mp (Int.floor_le _)
  have hright : point - center < ((index : ℝ) + 1) * width :=
    (div_lt_iff₀ hwidth).mp (Int.lt_floor_add_one _)
  exact mem_iUnion.mpr ⟨index, mem_iUnion.mpr ⟨hindex, ⟨by linarith, by linarith⟩⟩⟩

theorem pairwise_disjoint_Ico_int_mul {width : ℝ} (hwidth : 0 ≤ width) (center : ℝ) :
    Pairwise fun first second : ℤ ↦
      Disjoint (Ico (center + (first : ℝ) * width) (center + ((first : ℝ) + 1) * width))
        (Ico (center + (second : ℝ) * width) (center + ((second : ℝ) + 1) * width)) := by
  intro first second hne
  have horder : ∀ {left right : ℤ}, left < right →
      Disjoint (Ico (center + (left : ℝ) * width) (center + ((left : ℝ) + 1) * width))
        (Ico (center + (right : ℝ) * width) (center + ((right : ℝ) + 1) * width)) := by
    intro left right hlt
    apply Set.disjoint_left.mpr
    intro point hleft hright
    have hstep : (left : ℝ) + 1 ≤ (right : ℝ) := by
      exact_mod_cast (show left + 1 ≤ right by omega)
    have hend := add_le_add_right (mul_le_mul_of_nonneg_right hstep hwidth) center
    exact (not_lt_of_ge (hend.trans hright.1)) hleft.2
  exact (lt_or_gt_of_ne hne).elim horder (fun hgt ↦ (horder hgt).symm)

end Erdos352
