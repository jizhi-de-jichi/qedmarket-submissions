module

public import Erdos352.Analysis.Fourier.ShearProjection.SquarePartition

import Erdos352.Analysis.GeometricMeasure.PlaneCoordinates
import Mathlib.Analysis.PSeries

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Erdos352

private theorem abs_sub_index_le_norm_add_one {left right : ℤ × ℤ} {point source : ℝ × ℝ}
    (hpoint : point ∈ unitSquare left) (hsource : source ∈ unitSquare right) :
    |((left - right).1 : ℝ)| ≤ 1 + ‖point - source‖ ∧
      |((left - right).2 : ℝ)| ≤ 1 + ‖point - source‖ := by
  have hfirst : |point.1 - source.1| ≤ ‖point - source‖ := by
    simpa only [Prod.norm_def, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub] using
      le_max_left |point.1 - source.1| |point.2 - source.2|
  have hsecond : |point.2 - source.2| ≤ ‖point - source‖ := by
    simpa only [Prod.norm_def, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub] using
      le_max_right |point.1 - source.1| |point.2 - source.2|
  simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hpoint.1.2, hsource.1.1, (abs_le.mp hfirst).1]
  · linarith [hpoint.1.1, hsource.1.2, (abs_le.mp hfirst).2]
  · linarith [hpoint.2.2, hsource.2.1, (abs_le.mp hsecond).1]
  · linarith [hpoint.2.1, hsource.2.2, (abs_le.mp hsecond).2]

theorem exists_finset_norm_sub_ge_of_notMem {distance : ℝ} :
    ∃ near : Finset (ℤ × ℤ), ∀ {left right : ℤ × ℤ}, left - right ∉ near →
      ∀ {point source : ℝ × ℝ}, point ∈ unitSquare left → source ∈ unitSquare right →
        distance ≤ ‖point - source‖ := by
  obtain ⟨bound, hbound⟩ := exists_int_gt (1 + distance)
  refine ⟨(Finset.Icc (-bound) bound) ×ˢ (Finset.Icc (-bound) bound), ?_⟩
  intro left right hnear point source hp hs
  by_contra! hd
  obtain ⟨hfirst, hsecond⟩ := abs_sub_index_le_norm_add_one hp hs
  have hfst : |((left - right).1 : ℝ)| ≤ bound := by linarith
  have hsnd : |((left - right).2 : ℝ)| ≤ bound := by linarith
  apply hnear
  simp only [Finset.mem_product, Finset.mem_Icc]
  obtain ⟨hfl, hfu⟩ := abs_le.mp hfst
  obtain ⟨hsl, hsu⟩ := abs_le.mp hsnd
  exact ⟨⟨by exact_mod_cast hfl, by exact_mod_cast hfu⟩,
    ⟨by exact_mod_cast hsl, by exact_mod_cast hsu⟩⟩

theorem exists_tsum_lt_top_le_inv_cube_unitSquare {constant : ℝ} (hconstant : 0 ≤ constant) :
    ∃ weight : ℤ × ℤ → ℝ≥0∞, (∑' offset, weight offset) < ∞ ∧
      ∀ {left right : ℤ × ℤ} {point source : ℝ × ℝ},
        point ∈ unitSquare left → source ∈ unitSquare right →
        ENNReal.ofReal (constant / (1 + ‖point - source‖) ^ (3 : ℕ)) ≤ weight (left - right) := by
  let density : ℤ → ℝ := fun index ↦ 1 / (1 + |(index : ℝ)|) ^ (3 / 2 : ℝ)
  have hnonneg (index : ℤ) : 0 ≤ density index := by dsimp [density]; positivity
  have hs : Summable density := by
    apply Summable.of_nonneg_of_le hnonneg _
      ((Real.summable_one_div_int_add_rpow (1 / 2) (3 / 2)).mpr (by norm_num))
    intro index
    dsimp only [density]
    have hnzero : (index : ℝ) + 1 / 2 ≠ 0 := by
      intro hn
      have heq : (2 : ℝ) * index = -1 := by linarith
      have hint : (2 : ℤ) * index = -1 := by exact_mod_cast heq
      omega
    apply div_le_div_of_nonneg_left (by norm_num)
      (Real.rpow_pos_of_pos (abs_pos.mpr hnzero) _)
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by norm_num)
    exact (abs_add_le _ _).trans (by norm_num; linarith)
  let weight : ℤ × ℤ → ℝ≥0∞ := fun offset ↦ ENNReal.ofReal (8 * constant) *
    (ENNReal.ofReal (density offset.1) * ENNReal.ofReal (density offset.2))
  refine ⟨weight, ?_, ?_⟩
  · have hsum : (∑' index : ℤ, ENNReal.ofReal (density index)) < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hs]
      exact ENNReal.ofReal_lt_top
    dsimp only [weight]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hsum hsum)
  · intro left right point source hp hsquare
    obtain ⟨hfirst, hsecond⟩ := abs_sub_index_le_norm_add_one hp hsquare
    let dist := 1 + ‖point - source‖
    have hd : 0 < dist := by dsimp [dist]; positivity
    have hpower (value : ℝ) (hvalue : |value| ≤ dist) :
        (1 + |value|) ^ (3 / 2 : ℝ) ≤ (2 * dist) ^ (3 / 2 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      dsimp only [dist] at hvalue ⊢
      linarith [norm_nonneg (point - source)]
    have hrpower : (2 * dist) ^ (3 / 2 : ℝ) * (2 * dist) ^ (3 / 2 : ℝ) =
        8 * dist ^ (3 : ℕ) := by
      rw [← Real.rpow_add (by positivity : 0 < 2 * dist)]
      norm_num [Real.rpow_natCast]
      ring
    dsimp only [weight]
    rw [← ENNReal.ofReal_mul (hnonneg _), ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * constant)]
    apply ENNReal.ofReal_le_ofReal
    change constant / dist ^ (3 : ℕ) ≤ _
    dsimp only [density]
    rw [div_mul_div_comm, one_mul, mul_one_div]
    calc
      _ = (8 * constant) / (8 * dist ^ (3 : ℕ)) := by field_simp [hd.ne']
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        rw [← hrpower]
        exact mul_le_mul (hpower _ hfirst) (hpower _ hsecond) (by positivity) (by positivity)

end Erdos352
