module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

public section

open scoped ENNReal

namespace Erdos352

theorem tsum_ofReal_min_rpow_div_zpow_le {exponent frequency : ℝ}
    (hexponent : 0 < exponent) (hfrequency : 0 < frequency) :
    (∑' scale : ℤ, ENNReal.ofReal (min ((frequency / (2 : ℝ) ^ scale) ^ exponent)
      ((frequency / (2 : ℝ) ^ scale) ^ (-exponent)))) ≤
      ENNReal.ofReal (2 * (1 - (2 : ℝ) ^ (-exponent))⁻¹) := by
  obtain ⟨offset, hlow, hhigh⟩ := exists_mem_Ico_zpow hfrequency (one_lt_two : (1 : ℝ) < 2)
  let ratio := (2 : ℝ) ^ (-exponent)
  have hratio : 0 ≤ ratio := Real.rpow_nonneg (by norm_num) _
  have hratio_lt : ratio < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hexponent)
  let weight (scale : ℤ) : ℝ≥0∞ := ENNReal.ofReal
    (min ((frequency / (2 : ℝ) ^ scale) ^ exponent)
      ((frequency / (2 : ℝ) ^ scale) ^ (-exponent)))
  let shifted (scale : ℤ) := weight ((offset + 1) + scale)
  have hpos (index : ℕ) : shifted index ≤ ENNReal.ofReal (ratio ^ index) := by
    have hbase := zpow_pos (two_pos (α := ℝ)) (offset + 1)
    have hpow : 0 < (2 : ℝ) ^ index := pow_pos two_pos _
    have hquot :
        frequency / (2 : ℝ) ^ ((offset + 1) + (index : ℤ)) ≤ ((2 : ℝ) ^ index)⁻¹ := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, ← div_div]
      simpa only [one_div] using div_le_div_of_nonneg_right ((div_le_one hbase).2 hhigh.le) hpow.le
    apply ENNReal.ofReal_le_ofReal
    refine (min_le_left _ _).trans ?_
    calc
      _ ≤ (((2 : ℝ) ^ index)⁻¹) ^ exponent :=
        Real.rpow_le_rpow (by positivity) hquot hexponent.le
      _ = ratio ^ index := by
        rw [← Real.rpow_neg_eq_inv_rpow]
        exact (Real.rpow_pow_comm (by positivity) _ _).symm
  have hneg (index : ℕ) : shifted (-(index + 1 : ℤ)) ≤ ENNReal.ofReal (ratio ^ index) := by
    have hbase := zpow_pos (two_pos (α := ℝ)) offset
    have hshift : (offset + 1) + -((index : ℤ) + 1) = offset - index := by omega
    have hquot : (2 : ℝ) ^ index ≤ frequency / (2 : ℝ) ^ (offset - index) := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_div_eq_mul_div]
      exact (le_div_iff₀ hbase).2 (mul_le_mul_of_nonneg_left hlow
        (by positivity : 0 ≤ (2 : ℝ) ^ index) |>.trans_eq (mul_comm _ _))
    simp only [shifted, hshift, weight]
    apply ENNReal.ofReal_le_ofReal
    refine (min_le_right _ _).trans ?_
    calc
      _ ≤ ((2 : ℝ) ^ index) ^ (-exponent) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hquot (neg_nonpos.mpr hexponent.le)
      _ = ratio ^ index := (Real.rpow_pow_comm (by positivity) _ _).symm
  change (∑' scale : ℤ, weight scale) ≤ _
  rw [← (Equiv.addLeft (offset + 1)).tsum_eq weight, ← tsum_nat_add_neg_add_one ENNReal.summable]
  refine (ENNReal.tsum_le_tsum fun index ↦ add_le_add (hpos index) (hneg index)).trans ?_
  rw [ENNReal.tsum_add, ← ENNReal.ofReal_tsum_of_nonneg (fun index ↦ pow_nonneg hratio index)
    (summable_geometric_of_lt_one hratio hratio_lt), tsum_geometric_of_lt_one hratio hratio_lt,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul]

end Erdos352
