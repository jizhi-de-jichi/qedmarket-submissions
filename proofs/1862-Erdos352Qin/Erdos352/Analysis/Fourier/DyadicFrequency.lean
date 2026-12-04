module

public import Erdos352.Analysis.Fourier.VerticalEnergy

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

public section

open scoped ENNReal
open Set

namespace Erdos352

theorem verticalFrequencyWeight_nonneg {frequency : ℝ} (hfrequency : 0 ≤ frequency) :
    0 ≤ verticalFrequencyWeight frequency := by
  unfold verticalFrequencyWeight
  split
  · exact le_rfl
  · exact le_min (Real.rpow_nonneg hfrequency _) (Real.rpow_nonneg hfrequency _)

theorem verticalFrequencyWeight_le_of_half_le_of_le_two_mul {radius frequency : ℝ}
    (hradius : 0 < radius) (hlow : radius / 2 ≤ frequency)
    (hhigh : frequency ≤ 2 * radius) :
    verticalFrequencyWeight radius ≤ (2 : ℝ) ^ (1 / 100 : ℝ) *
      verticalFrequencyWeight frequency := by
  have hfreq : 0 < frequency := lt_of_lt_of_le (half_pos hradius) hlow
  rw [verticalFrequencyWeight, ite_eq_right hradius.ne', verticalFrequencyWeight,
    ite_eq_right hfreq.ne']
  have htwo_nonneg : 0 ≤ (2 : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_nonneg zero_le_two _
  rw [mul_min_of_nonneg _ _ htwo_nonneg]
  refine le_min ?_ ?_
  · refine (min_le_left _ _).trans ?_
    have hle : radius ≤ 2 * frequency := by linarith
    calc
      radius ^ (1 / 100 : ℝ) ≤ (2 * frequency) ^ (1 / 100 : ℝ) :=
        Real.rpow_le_rpow hradius.le hle (by norm_num)
      _ = (2 : ℝ) ^ (1 / 100 : ℝ) * frequency ^ (1 / 100 : ℝ) :=
        Real.mul_rpow zero_le_two hfreq.le
  · refine (min_le_right _ _).trans ?_
    have hle : (2 * radius) ^ (-1 / 100 : ℝ) ≤ frequency ^ (-1 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hfreq hhigh (by norm_num)
    have hmul : (2 : ℝ) ^ (1 / 100 : ℝ) * (2 * radius) ^ (-1 / 100 : ℝ) =
        radius ^ (-1 / 100 : ℝ) := by
      rw [Real.mul_rpow zero_le_two hradius.le, ← mul_assoc, ← Real.rpow_add two_pos]
      norm_num
    calc
      radius ^ (-1 / 100 : ℝ) = (2 : ℝ) ^ (1 / 100 : ℝ) * (2 * radius) ^ (-1 / 100 : ℝ) :=
        hmul.symm
      _ ≤ (2 : ℝ) ^ (1 / 100 : ℝ) * frequency ^ (-1 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left hle htwo_nonneg

private lemma dyadic_cutoff_sub_ne_zero_bounds {cutoff : ℝ → ℝ}
    (hone : Set.EqOn cutoff (fun _ ↦ 1) (Icc (-1) 1))
    (hsupport : Function.support cutoff ⊆ Icc (-2) 2) {frequency : ℝ} {index : ℤ}
    (hne : cutoff (frequency / (2 : ℝ) ^ index) -
      cutoff (frequency / (2 : ℝ) ^ (index - 1)) ≠ 0) :
    (2 : ℝ) ^ (index - 1) < |frequency| ∧ |frequency| ≤ 2 * (2 : ℝ) ^ index := by
  have hpow_le : (2 : ℝ) ^ (index - 1) ≤ (2 : ℝ) ^ index :=
    zpow_le_zpow_right₀ one_le_two (by omega)
  have hmem_one : ∀ {scale : ℤ}, |frequency| ≤ (2 : ℝ) ^ scale →
      cutoff (frequency / (2 : ℝ) ^ scale) = 1 := by
    intro scale hle
    refine hone (abs_le.mp ?_)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ scale := zpow_pos two_pos scale
    have habs : |(2 : ℝ) ^ scale| = (2 : ℝ) ^ scale := abs_of_pos hpos
    rw [abs_div, habs]
    exact (div_le_one hpos).mpr hle
  have hnot_mem_two : ∀ {scale : ℤ}, 2 * (2 : ℝ) ^ scale < |frequency| →
      cutoff (frequency / (2 : ℝ) ^ scale) = 0 := by
    intro scale hlt
    by_contra hzero
    have hmem : frequency / (2 : ℝ) ^ scale ∈ Icc (-2) 2 := hsupport hzero
    have habs_div : |frequency / (2 : ℝ) ^ scale| ≤ 2 := abs_le.mpr hmem
    have hpos : (0 : ℝ) < (2 : ℝ) ^ scale := zpow_pos two_pos scale
    have habs : |(2 : ℝ) ^ scale| = (2 : ℝ) ^ scale := abs_of_pos hpos
    rw [abs_div, habs, div_le_iff₀ hpos] at habs_div
    linarith
  constructor
  · by_contra! hle
    exact hne (by rw [hmem_one hle, hmem_one (hle.trans hpow_le), sub_self])
  · by_contra! hlt
    have hlt' : 2 * (2 : ℝ) ^ (index - 1) < |frequency| :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_le zero_le_two) hlt
    exact hne (by rw [hnot_mem_two hlt, hnot_mem_two hlt', sub_zero])

theorem tsum_ofReal_verticalFrequencyWeight_mul_sub_sq_le
    {cutoff : ℝ → ℝ} {bound : ℝ}
    (hone : Set.EqOn cutoff (fun _ ↦ 1) (Icc (-1) 1))
    (hsupport : Function.support cutoff ⊆ Icc (-2) 2)
    (hbound_nonneg : 0 ≤ bound) (hbound : ∀ argument, |cutoff argument| ≤ bound)
    (frequency : ℝ) :
    (∑' index : ℤ, ENNReal.ofReal
      (verticalFrequencyWeight ((2 : ℝ) ^ index) *
        |cutoff (frequency / (2 : ℝ) ^ index) -
          cutoff (frequency / (2 : ℝ) ^ (index - 1))| ^ 2)) ≤
      ENNReal.ofReal (3 * (2 : ℝ) ^ (1 / 100 : ℝ) * (2 * bound) ^ 2) *
        ENNReal.ofReal (verticalFrequencyWeight |frequency|) := by
  by_cases hfreq : frequency = 0
  · subst hfreq
    simp
  obtain ⟨bin, hbin_low, hbin_high⟩ := exists_mem_Ico_zpow (abs_pos.mpr hfreq) one_lt_two
  have houtside : ∀ index ∉ Finset.Icc (bin - 1) (bin + 1),
      ENNReal.ofReal (verticalFrequencyWeight ((2 : ℝ) ^ index) *
        |cutoff (frequency / (2 : ℝ) ^ index) -
          cutoff (frequency / (2 : ℝ) ^ (index - 1))| ^ 2) = 0 := by
    intro index hnot
    suffices hdiff : cutoff (frequency / (2 : ℝ) ^ index) -
        cutoff (frequency / (2 : ℝ) ^ (index - 1)) = 0 by
      simp [hdiff]
    by_contra hne
    obtain ⟨hlow, hhigh⟩ := dyadic_cutoff_sub_ne_zero_bounds hone hsupport hne
    have hlt : (2 : ℝ) ^ (index - 1) < (2 : ℝ) ^ (bin + 1) := hlow.trans hbin_high
    have hle : (2 : ℝ) ^ bin ≤ (2 : ℝ) ^ (index + 1) := by
      rw [zpow_add_one₀ two_ne_zero, mul_comm _ (2 : ℝ)]
      exact hbin_low.trans hhigh
    have hidx_lt : index - 1 < bin + 1 := (zpow_lt_zpow_iff_right₀ one_lt_two).mp hlt
    have hidx_le : bin ≤ index + 1 := (zpow_le_zpow_iff_right₀ one_lt_two).mp hle
    exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hterm : ∀ index : ℤ,
      ENNReal.ofReal (verticalFrequencyWeight ((2 : ℝ) ^ index) *
        |cutoff (frequency / (2 : ℝ) ^ index) -
          cutoff (frequency / (2 : ℝ) ^ (index - 1))| ^ 2) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (1 / 100 : ℝ) * (2 * bound) ^ 2 *
          verticalFrequencyWeight |frequency|) := by
    intro index
    by_cases hdiff : cutoff (frequency / (2 : ℝ) ^ index) -
        cutoff (frequency / (2 : ℝ) ^ (index - 1)) = 0
    · simp [hdiff]
    obtain ⟨hlow, hhigh⟩ := dyadic_cutoff_sub_ne_zero_bounds hone hsupport hdiff
    have hhalf : (2 : ℝ) ^ index / 2 ≤ |frequency| := by
      rw [div_eq_mul_inv, ← zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact hlow.le
    have hweight : verticalFrequencyWeight ((2 : ℝ) ^ index) ≤
        (2 : ℝ) ^ (1 / 100 : ℝ) * verticalFrequencyWeight |frequency| :=
      verticalFrequencyWeight_le_of_half_le_of_le_two_mul (zpow_pos two_pos index) hhalf hhigh
    have hsub_abs : |cutoff (frequency / (2 : ℝ) ^ index) -
        cutoff (frequency / (2 : ℝ) ^ (index - 1))| ≤ 2 * bound := by
      calc
        |cutoff (frequency / (2 : ℝ) ^ index) -
            cutoff (frequency / (2 : ℝ) ^ (index - 1))|
            ≤ |cutoff (frequency / (2 : ℝ) ^ index)| +
              |cutoff (frequency / (2 : ℝ) ^ (index - 1))| := abs_sub _ _
        _ ≤ bound + bound := add_le_add (hbound _) (hbound _)
        _ = 2 * bound := (two_mul bound).symm
    have hsub_sq : |cutoff (frequency / (2 : ℝ) ^ index) -
        cutoff (frequency / (2 : ℝ) ^ (index - 1))| ^ 2 ≤ (2 * bound) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hsub_abs 2
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      verticalFrequencyWeight ((2 : ℝ) ^ index) *
          |cutoff (frequency / (2 : ℝ) ^ index) -
            cutoff (frequency / (2 : ℝ) ^ (index - 1))| ^ 2
          ≤ ((2 : ℝ) ^ (1 / 100 : ℝ) * verticalFrequencyWeight |frequency|) *
            (2 * bound) ^ 2 :=
        mul_le_mul hweight hsub_sq (sq_nonneg _)
          (mul_nonneg (Real.rpow_nonneg zero_le_two _)
            (verticalFrequencyWeight_nonneg (abs_nonneg _)))
      _ = (2 : ℝ) ^ (1 / 100 : ℝ) * (2 * bound) ^ 2 *
          verticalFrequencyWeight |frequency| := by ring
  calc
    (∑' index : ℤ, ENNReal.ofReal
        (verticalFrequencyWeight ((2 : ℝ) ^ index) *
          |cutoff (frequency / (2 : ℝ) ^ index) -
            cutoff (frequency / (2 : ℝ) ^ (index - 1))| ^ 2))
        = ∑ index ∈ Finset.Icc (bin - 1) (bin + 1), ENNReal.ofReal
            (verticalFrequencyWeight ((2 : ℝ) ^ index) *
              |cutoff (frequency / (2 : ℝ) ^ index) -
                cutoff (frequency / (2 : ℝ) ^ (index - 1))| ^ 2) :=
          tsum_eq_sum houtside
    _ ≤ ∑ _index ∈ Finset.Icc (bin - 1) (bin + 1),
          ENNReal.ofReal ((2 : ℝ) ^ (1 / 100 : ℝ) * (2 * bound) ^ 2 *
            verticalFrequencyWeight |frequency|) :=
          Finset.sum_le_sum fun index _ ↦ hterm index
    _ = ENNReal.ofReal (3 : ℝ) * ENNReal.ofReal ((2 : ℝ) ^ (1 / 100 : ℝ) * (2 * bound) ^ 2 *
            verticalFrequencyWeight |frequency|) := by
          rw [Finset.sum_const, Int.card_Icc]
          have hcard : ((bin + 1 + 1 - (bin - 1)).toNat : ℝ≥0∞) = ENNReal.ofReal 3 := by
            have h3 : (bin + 1 + 1 - (bin - 1)).toNat = 3 := by omega
            rw [h3]
            norm_num
          rw [nsmul_eq_mul, hcard]
    _ = ENNReal.ofReal (3 * (2 : ℝ) ^ (1 / 100 : ℝ) * (2 * bound) ^ 2) *
          ENNReal.ofReal (verticalFrequencyWeight |frequency|) := by
          have hcoeff : 0 ≤ 3 * (2 : ℝ) ^ (1 / 100 : ℝ) * (2 * bound) ^ 2 :=
            mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg zero_le_two _))
              (pow_nonneg (mul_nonneg zero_le_two hbound_nonneg) 2)
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hcoeff]
          congr 1
          ring

theorem verticalFrequencyWeight_pos {frequency : ℝ} (hfrequency : 0 < frequency) :
    0 < verticalFrequencyWeight frequency := by
  rw [verticalFrequencyWeight, ite_eq_right hfrequency.ne']
  exact lt_min (Real.rpow_pos_of_pos hfrequency _) (Real.rpow_pos_of_pos hfrequency _)

theorem verticalFrequencyWeight_zpow_pos (index : ℤ) :
    0 < verticalFrequencyWeight ((2 : ℝ) ^ index) :=
  verticalFrequencyWeight_pos (zpow_pos two_pos index)

theorem verticalFrequencyWeight_eq_rpow_of_le_one {frequency : ℝ}
    (hpos : 0 < frequency) (hle : frequency ≤ 1) :
    verticalFrequencyWeight frequency = frequency ^ (1 / 100 : ℝ) := by
  rw [verticalFrequencyWeight, ite_eq_right hpos.ne']
  exact min_eq_left
    (Real.rpow_le_rpow_of_exponent_ge hpos hle (by norm_num : (-1 / 100 : ℝ) ≤ 1 / 100))

theorem verticalFrequencyWeight_eq_rpow_neg_of_one_le {frequency : ℝ}
    (hle : 1 ≤ frequency) :
    verticalFrequencyWeight frequency = frequency ^ (-1 / 100 : ℝ) := by
  have hpos : 0 < frequency := lt_of_lt_of_le zero_lt_one hle
  rw [verticalFrequencyWeight, ite_eq_right hpos.ne']
  exact min_eq_right
    (Real.rpow_le_rpow_of_exponent_le hle (by norm_num : (-1 / 100 : ℝ) ≤ 1 / 100))

theorem le_rpow_div_rpow_of_mul_sq_le {weight value energy : ℝ≥0∞}
    (hweight_pos : 0 < weight) (hweight_top : weight < ⊤)
    (hle : weight * value ^ 2 ≤ energy) :
    value ≤ energy.rpow (1 / 2) / weight.rpow (1 / 2) := by
  have hw_ne_zero : weight.rpow (1 / 2) ≠ 0 :=
    (ENNReal.rpow_pos hweight_pos hweight_top.ne).ne'
  have hw_ne_top : weight.rpow (1 / 2) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hweight_top.ne).ne
  refine (ENNReal.le_div_iff_mul_le (Or.inl hw_ne_zero) (Or.inl hw_ne_top)).2 ?_
  have hrpow : (weight * value ^ 2).rpow (1 / 2) ≤ energy.rpow (1 / 2) :=
    ENNReal.rpow_le_rpow hle (by norm_num)
  have hmul : (weight * value ^ 2).rpow (1 / 2) = value * weight.rpow (1 / 2) := by
    change (weight * value ^ 2) ^ (1 / 2 : ℝ) = value * weight ^ (1 / 2 : ℝ)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast value 2,
      ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
      mul_comm]
  exact hmul ▸ hrpow

private lemma sqrt_zpow_div_sqrt_verticalFrequencyWeight_eq {index : ℤ} (hindex : index ≤ 0) :
    Real.sqrt ((2 : ℝ) ^ index) / Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ index)) =
      ((2 : ℝ) ^ index) ^ (99 / 200 : ℝ) := by
  let radius : ℝ := (2 : ℝ) ^ index
  have hpos : 0 < radius := zpow_pos two_pos index
  have hle : radius ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two hindex
  have hweight : verticalFrequencyWeight radius = radius ^ (1 / 100 : ℝ) :=
    verticalFrequencyWeight_eq_rpow_of_le_one hpos hle
  change Real.sqrt radius / Real.sqrt (verticalFrequencyWeight radius) = radius ^ (99 / 200 : ℝ)
  rw [hweight, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le,
    ← Real.rpow_sub hpos]
  norm_num

private lemma summable_sqrt_zpow_div_sqrt_verticalFrequencyWeight_nonpos :
    Summable (fun index : {index : ℤ // index ≤ 0} ↦
      Real.sqrt ((2 : ℝ) ^ index.1) /
        Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ index.1))) := by
  let equiv : ℕ ≃ {index : ℤ // index ≤ 0} :=
    { toFun := fun n ↦ ⟨-(n : ℤ), by omega⟩
      invFun := fun index ↦ (-index.1).toNat
      left_inv := fun n ↦ by simp
      right_inv := fun ⟨index, hindex⟩ ↦ by
        ext
        dsimp
        omega }
  refine equiv.summable_iff.mp ?_
  let ratio : ℝ := (2 : ℝ) ^ (-(99 / 200 : ℝ))
  have hratio_nonneg : 0 ≤ ratio := Real.rpow_nonneg zero_le_two _
  have hratio_lt : ratio < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hterm (n : ℕ) :
      Real.sqrt ((2 : ℝ) ^ (equiv n).1) /
          Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ (equiv n).1)) =
        ratio ^ n := by
    rw [sqrt_zpow_div_sqrt_verticalFrequencyWeight_eq (equiv n).2]
    change ((2 : ℝ) ^ (-(n : ℤ))) ^ (99 / 200 : ℝ) = ratio ^ n
    rw [← Real.rpow_intCast (2 : ℝ) (-(n : ℤ)), ← Real.rpow_mul zero_le_two, Int.cast_neg,
      Int.cast_natCast, neg_mul_comm, mul_comm (n : ℝ), Real.rpow_mul_natCast zero_le_two]
  exact (summable_geometric_of_lt_one hratio_nonneg hratio_lt).congr fun n ↦ (hterm n).symm

theorem tsum_ofReal_sqrt_zpow_mul_div_sqrt_verticalFrequencyWeight_lt_top :
    (∑' pair : {pair : ℤ × ℤ // pair.1 ≤ 0 ∧ pair.2 ≤ 0},
      ENNReal.ofReal
        (Real.sqrt ((2 : ℝ) ^ pair.1.1 * (2 : ℝ) ^ pair.1.2) /
          Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ pair.1.1) *
            verticalFrequencyWeight ((2 : ℝ) ^ pair.1.2)))) < ⊤ := by
  let single (index : {index : ℤ // index ≤ 0}) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ index.1) /
      Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ index.1)))
  have hsingle_lt : (∑' index : {index : ℤ // index ≤ 0}, single index) < ⊤ := by
    have hnonneg (index : {index : ℤ // index ≤ 0}) :
        0 ≤ Real.sqrt ((2 : ℝ) ^ index.1) /
          Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ index.1)) :=
      div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg
      summable_sqrt_zpow_div_sqrt_verticalFrequencyWeight_nonpos]
    exact ENNReal.ofReal_lt_top
  let equiv : {pair : ℤ × ℤ // pair.1 ≤ 0 ∧ pair.2 ≤ 0} ≃
      {left : ℤ // left ≤ 0} × {right : ℤ // right ≤ 0} :=
    { toFun := fun pair ↦ (⟨pair.1.1, pair.2.1⟩, ⟨pair.1.2, pair.2.2⟩)
      invFun := fun pair ↦ ⟨(pair.1.1, pair.2.1), ⟨pair.1.2, pair.2.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hsplit (pair : {left : ℤ // left ≤ 0} × {right : ℤ // right ≤ 0}) :
      ENNReal.ofReal
        (Real.sqrt ((2 : ℝ) ^ pair.1.1 * (2 : ℝ) ^ pair.2.1) /
          Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ pair.1.1) *
            verticalFrequencyWeight ((2 : ℝ) ^ pair.2.1))) =
        single pair.1 * single pair.2 := by
    have hleft_nonneg : 0 ≤ (2 : ℝ) ^ pair.1.1 := zpow_nonneg zero_le_two _
    have hw_nonneg : 0 ≤ verticalFrequencyWeight ((2 : ℝ) ^ pair.1.1) :=
      verticalFrequencyWeight_nonneg hleft_nonneg
    have hq1 : 0 ≤ Real.sqrt ((2 : ℝ) ^ pair.1.1) /
        Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ pair.1.1)) :=
      div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sqrt_mul hleft_nonneg, Real.sqrt_mul hw_nonneg, ← div_mul_div_comm,
      ENNReal.ofReal_mul hq1]
  have hfactor :
      (∑' pair : {pair : ℤ × ℤ // pair.1 ≤ 0 ∧ pair.2 ≤ 0},
        ENNReal.ofReal
          (Real.sqrt ((2 : ℝ) ^ pair.1.1 * (2 : ℝ) ^ pair.1.2) /
            Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ pair.1.1) *
              verticalFrequencyWeight ((2 : ℝ) ^ pair.1.2)))) =
        (∑' left : {left : ℤ // left ≤ 0}, single left) *
          (∑' right : {right : ℤ // right ≤ 0}, single right) := by
    rw [← equiv.symm.tsum_eq]
    simp only [equiv, Equiv.coe_fn_symm_mk]
    simp_rw [hsplit, ENNReal.tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [hfactor]
  exact ENNReal.mul_lt_top hsingle_lt hsingle_lt

private def natEquivPosInt : ℕ ≃ {index : ℤ // 0 < index} where
  toFun n := ⟨(n : ℤ) + 1, by omega⟩
  invFun index := (index.1 - 1).toNat
  left_inv n := by simp
  right_inv := fun ⟨index, hindex⟩ ↦ by
    ext
    dsimp
    omega

private lemma zpow_div_three_mul_rpow_div_sqrt_verticalFrequencyWeight_le
    {high : ℤ} (hhigh : 0 < high) :
    (2 : ℝ) ^ (high / 3) * ((2 : ℝ) ^ high) ^ (-1 / 2 : ℝ) /
        Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ high)) ≤
      ((2 : ℝ) ^ (-97 / 600 : ℝ)) ^ high.toNat := by
  let radius : ℝ := (2 : ℝ) ^ high
  have hradius_one_le : 1 ≤ radius := one_le_zpow₀ one_le_two hhigh.le
  have hweight : verticalFrequencyWeight radius = radius ^ (-1 / 100 : ℝ) :=
    verticalFrequencyWeight_eq_rpow_neg_of_one_le hradius_one_le
  have hdiv_le : ((high / 3 : ℤ) : ℝ) ≤ (high : ℝ) / 3 := by
    have hmul : (high / 3 : ℤ) * 3 ≤ high := by omega
    have hmulR : ((high / 3 : ℤ) : ℝ) * 3 ≤ (high : ℝ) := by exact_mod_cast hmul
    linarith
  have hzpow_le : (2 : ℝ) ^ (high / 3) ≤ (2 : ℝ) ^ ((high : ℝ) / 3) := by
    rw [← Real.rpow_intCast (2 : ℝ) (high / 3)]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hdiv_le
  have hradius_pos : 0 < radius := zpow_pos two_pos high
  have hsqrt_weight : Real.sqrt (verticalFrequencyWeight radius) =
      (2 : ℝ) ^ ((high : ℝ) * (-1 / 200 : ℝ)) := by
    rw [hweight, Real.sqrt_eq_rpow, ← Real.rpow_mul hradius_pos.le]
    change ((2 : ℝ) ^ high) ^ ((-1 / 100 : ℝ) * (1 / 2)) = _
    rw [← Real.rpow_intCast (2 : ℝ) high, ← Real.rpow_mul zero_le_two]
    norm_num
  have hpow_half : radius ^ (-1 / 2 : ℝ) = (2 : ℝ) ^ ((high : ℝ) * (-1 / 2 : ℝ)) := by
    change ((2 : ℝ) ^ high) ^ (-1 / 2 : ℝ) = _
    rw [← Real.rpow_intCast (2 : ℝ) high, ← Real.rpow_mul zero_le_two]
  have hcomb : (2 : ℝ) ^ ((high : ℝ) / 3) * radius ^ (-1 / 2 : ℝ) /
      Real.sqrt (verticalFrequencyWeight radius) =
      ((2 : ℝ) ^ (-97 / 600 : ℝ)) ^ high.toNat := by
    rw [hpow_half, hsqrt_weight, ← Real.rpow_add two_pos, ← Real.rpow_sub two_pos,
      ← Real.rpow_mul_natCast zero_le_two,
      show (high.toNat : ℝ) = (high : ℝ) by exact_mod_cast Int.toNat_of_nonneg hhigh.le]
    congr 1
    ring
  calc
    (2 : ℝ) ^ (high / 3) * ((2 : ℝ) ^ high) ^ (-1 / 2 : ℝ) /
        Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ high))
        ≤ (2 : ℝ) ^ ((high : ℝ) / 3) * radius ^ (-1 / 2 : ℝ) /
          Real.sqrt (verticalFrequencyWeight radius) := by
          gcongr
    _ = ((2 : ℝ) ^ (-97 / 600 : ℝ)) ^ high.toNat := hcomb

theorem tsum_ofReal_zpow_div_three_mul_rpow_div_sqrt_verticalFrequencyWeight_lt_top :
    (∑' high : {high : ℤ // 0 < high},
      ENNReal.ofReal
        ((2 : ℝ) ^ (high.1 / 3) * ((2 : ℝ) ^ high.1) ^ (-1 / 2 : ℝ) /
          Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ high.1)))) < ⊤ := by
  let ratio : ℝ := (2 : ℝ) ^ (-97 / 600 : ℝ)
  have hratio_nonneg : 0 ≤ ratio := Real.rpow_nonneg zero_le_two _
  have hratio_lt : ratio < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  rw [← natEquivPosInt.tsum_eq]
  have hle (n : ℕ) :
      ENNReal.ofReal
          ((2 : ℝ) ^ ((natEquivPosInt n).1 / 3) * ((2 : ℝ) ^ (natEquivPosInt n).1) ^ (-1 / 2 : ℝ) /
            Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ (natEquivPosInt n).1))) ≤
        ENNReal.ofReal (ratio ^ n) := by
    refine ENNReal.ofReal_le_ofReal ?_
    refine (zpow_div_three_mul_rpow_div_sqrt_verticalFrequencyWeight_le
      (natEquivPosInt n).2).trans ?_
    have hnat : (natEquivPosInt n).1.toNat = n + 1 := by
      change ((n : ℤ) + 1).toNat = n + 1
      omega
    rw [hnat, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hratio_nonneg n) hratio_lt.le
  refine (ENNReal.tsum_le_tsum hle).trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg hratio_nonneg n)
    (summable_geometric_of_lt_one hratio_nonneg hratio_lt)]
  exact ENNReal.ofReal_lt_top

private lemma zpow_chain_of_div_three_lt
    {high low : ℤ} (hhigh_pos : 0 < high) (hlow_gt : high / 3 < low) (hlow_le : low ≤ high) :
    1 ≤ (2 : ℝ) ^ low ∧ (2 : ℝ) ^ low ≤ (2 : ℝ) ^ high ∧ (2 : ℝ) ^ high ≤ ((2 : ℝ) ^ low) ^ 3 := by
  have hlow_pos : 0 < low := by
    have : 0 ≤ high / 3 := Int.ediv_nonneg hhigh_pos.le (by norm_num)
    omega
  have hhigh_le : high ≤ 3 * low := by omega
  refine ⟨one_le_zpow₀ one_le_two hlow_pos.le, zpow_le_zpow_right₀ one_le_two hlow_le, ?_⟩
  calc
    (2 : ℝ) ^ high ≤ (2 : ℝ) ^ (low * 3) := zpow_le_zpow_right₀ one_le_two (by linarith)
    _ = ((2 : ℝ) ^ low) ^ 3 := by
      change (2 : ℝ) ^ (low * ((3 : ℕ) : ℤ)) = ((2 : ℝ) ^ low) ^ 3
      rw [zpow_mul, zpow_natCast]

private lemma zpow_rpow_div_sqrt_verticalFrequencyWeight_mul_le
    {high low : ℤ} (hhigh_pos : 0 < high) (hlow_gt : high / 3 < low) (hlow_le : low ≤ high) :
    ((2 : ℝ) ^ low) ^ (-1 / 10 : ℝ) /
        Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ high) *
          verticalFrequencyWeight ((2 : ℝ) ^ low)) ≤
      ((2 : ℝ) ^ low) ^ (-2 / 25 : ℝ) := by
  let rLow : ℝ := (2 : ℝ) ^ low
  let rHigh : ℝ := (2 : ℝ) ^ high
  have hrLow_pos : 0 < rLow := zpow_pos two_pos low
  obtain ⟨hrLow_one_le, hrLow_le_hrHigh, hrHigh_le_cube⟩ :=
    zpow_chain_of_div_three_lt hhigh_pos hlow_gt hlow_le
  have hrHigh_one_le : 1 ≤ rHigh := hrLow_one_le.trans hrLow_le_hrHigh
  have hwLow : verticalFrequencyWeight rLow = rLow ^ (-1 / 100 : ℝ) :=
    verticalFrequencyWeight_eq_rpow_neg_of_one_le hrLow_one_le
  have hwHigh : verticalFrequencyWeight rHigh = rHigh ^ (-1 / 100 : ℝ) :=
    verticalFrequencyWeight_eq_rpow_neg_of_one_le hrHigh_one_le
  have hwHigh_ge : rLow ^ (-3 / 100 : ℝ) ≤ verticalFrequencyWeight rHigh := by
    rw [hwHigh]
    calc
      rLow ^ (-3 / 100 : ℝ) = (rLow ^ 3) ^ (-1 / 100 : ℝ) := by
        rw [← Real.rpow_natCast rLow 3, ← Real.rpow_mul hrLow_pos.le]
        norm_num
      _ ≤ rHigh ^ (-1 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (zpow_pos two_pos high) hrHigh_le_cube (by norm_num)
  have hprod_ge : rLow ^ (-1 / 25 : ℝ) ≤
      verticalFrequencyWeight rHigh * verticalFrequencyWeight rLow := by
    rw [hwLow]
    calc
      rLow ^ (-1 / 25 : ℝ) = rLow ^ (-3 / 100 : ℝ) * rLow ^ (-1 / 100 : ℝ) := by
        rw [← Real.rpow_add hrLow_pos]
        norm_num
      _ ≤ verticalFrequencyWeight rHigh * rLow ^ (-1 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right hwHigh_ge (Real.rpow_nonneg hrLow_pos.le _)
  have hsqrt_ge : rLow ^ (-1 / 50 : ℝ) ≤
      Real.sqrt (verticalFrequencyWeight rHigh * verticalFrequencyWeight rLow) := by
    calc
      rLow ^ (-1 / 50 : ℝ) = Real.sqrt (rLow ^ (-1 / 25 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hrLow_pos.le]
        norm_num
      _ ≤ Real.sqrt (verticalFrequencyWeight rHigh * verticalFrequencyWeight rLow) :=
        Real.sqrt_le_sqrt hprod_ge
  have hsqrt_pos : 0 < rLow ^ (-1 / 50 : ℝ) := Real.rpow_pos_of_pos hrLow_pos _
  calc
    rLow ^ (-1 / 10 : ℝ) /
        Real.sqrt (verticalFrequencyWeight rHigh * verticalFrequencyWeight rLow)
        ≤ rLow ^ (-1 / 10 : ℝ) / rLow ^ (-1 / 50 : ℝ) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hrLow_pos.le _) hsqrt_pos hsqrt_ge
    _ = rLow ^ (-2 / 25 : ℝ) := by
      rw [← Real.rpow_sub hrLow_pos]
      norm_num

theorem tsum_ofReal_zpow_rpow_div_sqrt_verticalFrequencyWeight_mul_lt_top :
    (∑' pair : {pair : ℤ × ℤ // 0 < pair.1 ∧ pair.1 / 3 < pair.2 ∧ pair.2 ≤ pair.1},
      ENNReal.ofReal
        (((2 : ℝ) ^ pair.1.2) ^ (-1 / 10 : ℝ) /
          Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ pair.1.1) *
            verticalFrequencyWeight ((2 : ℝ) ^ pair.1.2)))) < ⊤ := by
  let coeff (high low : ℤ) : ℝ≥0∞ :=
    ENNReal.ofReal
      (((2 : ℝ) ^ low) ^ (-1 / 10 : ℝ) /
        Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ high) *
          verticalFrequencyWeight ((2 : ℝ) ^ low)))
  let slice (low : ℤ) := {high : ℤ // 0 < high ∧ high / 3 < low ∧ low ≤ high}
  let equivSigma :
      {pair : ℤ × ℤ // 0 < pair.1 ∧ pair.1 / 3 < pair.2 ∧ pair.2 ≤ pair.1} ≃
        Σ low : {low : ℤ // 0 < low}, slice low.1 :=
    { toFun := fun pair ↦
        have hlow_pos : 0 < pair.1.2 := by
          have : 0 ≤ pair.1.1 / 3 := Int.ediv_nonneg pair.2.1.le (by norm_num)
          omega
        ⟨⟨pair.1.2, hlow_pos⟩, ⟨pair.1.1, pair.2⟩⟩
      invFun := fun pair ↦ ⟨(pair.2.1, pair.1.1), pair.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  let ratio : ℝ := (2 : ℝ) ^ (-2 / 25 : ℝ)
  have hratio_nonneg : 0 ≤ ratio := Real.rpow_nonneg zero_le_two _
  have hratio_lt : ratio < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hslice_le (low : {low : ℤ // 0 < low}) :
      (∑' high : slice low.1, coeff high.1 low.1) ≤
        ENNReal.ofReal ((3 * (low.1 : ℝ) + 1) * ratio ^ low.1.toNat) := by
    let term (high : ℤ) : ℝ≥0∞ :=
      if 0 < high ∧ high / 3 < low.1 ∧ low.1 ≤ high then coeff high low.1 else 0
    have hsub : (∑' high : slice low.1, coeff high.1 low.1) = ∑' high : ℤ, term high := by
      change (∑' high : ↥{high : ℤ | 0 < high ∧ high / 3 < low.1 ∧ low.1 ≤ high},
        coeff high.1 low.1) = ∑' high : ℤ, term high
      rw [tsum_subtype {high : ℤ | 0 < high ∧ high / 3 < low.1 ∧ low.1 ≤ high}
        (fun high ↦ coeff high low.1)]
      simp only [term, Set.indicator_apply, Set.mem_ofPred_eq]
    have houtside : ∀ high ∉ Finset.Icc (0 : ℤ) (3 * low.1), term high = 0 := by
      intro high hnot
      dsimp only [term]
      rw [ite_eq_right]
      intro hmem
      have hle : high ≤ 3 * low.1 := by omega
      exact (hnot (Finset.mem_Icc.mpr ⟨hmem.1.le, hle⟩)).elim
    rw [hsub, tsum_eq_sum houtside]
    have hterm_le : ∀ high ∈ Finset.Icc (0 : ℤ) (3 * low.1),
        term high ≤ ENNReal.ofReal (ratio ^ low.1.toNat) := by
      intro high _
      by_cases hcond : 0 < high ∧ high / 3 < low.1 ∧ low.1 ≤ high
      · simp only [term, hcond, coeff]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (zpow_rpow_div_sqrt_verticalFrequencyWeight_mul_le
          hcond.1 hcond.2.1 hcond.2.2).trans_eq ?_
        rw [← Real.rpow_intCast (2 : ℝ) low.1, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul_natCast zero_le_two,
          show (low.1.toNat : ℝ) = (low.1 : ℝ) by exact_mod_cast Int.toNat_of_nonneg low.2.le,
          mul_comm (low.1 : ℝ)]
      · simp [term, hcond]
    refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    have hcard : ((3 * low.1 + 1 - 0).toNat : ℝ≥0∞) = ENNReal.ofReal (3 * (low.1 : ℝ) + 1) := by
      rw [sub_zero, ← ENNReal.ofReal_natCast]
      congr 1
      have hpos : 0 ≤ 3 * low.1 + 1 := by omega
      exact_mod_cast Int.toNat_of_nonneg hpos
    have hcoeff_nonneg : 0 ≤ 3 * (low.1 : ℝ) + 1 := by
      exact_mod_cast (show 0 ≤ 3 * low.1 + 1 by omega)
    rw [hcard, ← ENNReal.ofReal_mul hcoeff_nonneg]
  have houter_le (n : ℕ) :
      (∑' high : slice (natEquivPosInt n).1, coeff high.1 (natEquivPosInt n).1) ≤
        ENNReal.ofReal ((3 * (n : ℝ) + 4) * ratio ^ n) := by
    refine (hslice_le (natEquivPosInt n)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hlow_eq : ((natEquivPosInt n).1 : ℝ) = (n : ℝ) + 1 := by
      change (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1
      push_cast
      ring
    have hnat : (natEquivPosInt n).1.toNat = n + 1 := by
      change ((n : ℤ) + 1).toNat = n + 1
      omega
    rw [hlow_eq, hnat, pow_succ]
    have hcoef : 3 * ((n : ℝ) + 1) + 1 = 3 * (n : ℝ) + 4 := by ring
    rw [hcoef]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (pow_nonneg hratio_nonneg n) hratio_lt.le) (by positivity)
  have hsummable : Summable (fun n : ℕ ↦ (3 * (n : ℝ) + 4) * ratio ^ n) := by
    have hnorm : ‖ratio‖ < 1 := by simpa [Real.norm_of_nonneg hratio_nonneg] using hratio_lt
    have hlin : Summable (fun n : ℕ ↦ 3 * ((n : ℝ) * ratio ^ n)) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left 3
    have hconst : Summable (fun n : ℕ ↦ 4 * ratio ^ n) :=
      (summable_geometric_of_lt_one hratio_nonneg hratio_lt).mul_left 4
    simpa only [add_mul, mul_assoc] using hlin.add hconst
  calc
    (∑' pair : {pair : ℤ × ℤ // 0 < pair.1 ∧ pair.1 / 3 < pair.2 ∧ pair.2 ≤ pair.1},
        coeff pair.1.1 pair.1.2)
        = ∑' low : {low : ℤ // 0 < low}, ∑' high : slice low.1, coeff high.1 low.1 := by
          rw [← equivSigma.symm.tsum_eq, ENNReal.tsum_sigma']
          rfl
    _ = ∑' n : ℕ, ∑' high : slice (natEquivPosInt n).1, coeff high.1 (natEquivPosInt n).1 :=
          (natEquivPosInt.tsum_eq _).symm
    _ ≤ ∑' n : ℕ, ENNReal.ofReal ((3 * (n : ℝ) + 4) * ratio ^ n) :=
          ENNReal.tsum_le_tsum houter_le
    _ = ENNReal.ofReal (∑' n : ℕ, (3 * (n : ℝ) + 4) * ratio ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun n ↦ mul_nonneg (by positivity) (pow_nonneg hratio_nonneg n)) hsummable).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

end Erdos352
