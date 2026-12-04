/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Erdos352

private theorem card_int_interval_le (center radius : ℝ) (hradius : 0 ≤ radius) :
    ((Finset.Icc ⌈center - radius⌉ ⌊center + radius⌋).card : ℝ) ≤ 2 * radius + 1 := by
  rw [Int.card_Icc]
  by_cases hnonneg : 0 ≤ ⌊center + radius⌋ + 1 - ⌈center - radius⌉
  · have hcast : ((⌊center + radius⌋ + 1 - ⌈center - radius⌉).toNat : ℝ) =
        (⌊center + radius⌋ : ℝ) + 1 - (⌈center - radius⌉ : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
      push_cast
      rfl
    rw [hcast]
    linarith [Int.floor_le (center + radius), Int.le_ceil (center - radius)]
  · rw [Int.toNat_of_nonpos (le_of_not_ge hnonneg), Nat.cast_zero]
    positivity

theorem exists_finset_shearedStrip_grid_card_le (point : ℝ × ℝ) (center : ℝ)
    {scale radius : ℝ} (hscale : 1 ≤ scale) (hradius : 0 ≤ radius) :
    ∃ grid : Finset (ℤ × ℤ),
      (∀ gridPoint : ℤ × ℤ,
        |point.1 - gridPoint.1| ≤ radius * scale ∧
          |point.2 - gridPoint.2 + center * (point.1 - gridPoint.1)| ≤ radius ↔
        gridPoint ∈ grid) ∧
      (grid.card : ℝ) ≤ (2 * radius + 1) ^ 2 * scale := by
  let slopes : Finset ℤ :=
    Finset.Icc ⌈point.1 - radius * scale⌉ ⌊point.1 + radius * scale⌋
  let interceptCenter (slope : ℤ) := point.2 + center * (point.1 - slope)
  let intercepts (slope : ℤ) : Finset ℤ :=
    Finset.Icc ⌈interceptCenter slope - radius⌉ ⌊interceptCenter slope + radius⌋
  let indexPair (slope : ℤ) : ℤ ↪ (ℤ × ℤ) :=
    ⟨fun intercept ↦ (slope, intercept), fun _ _ heq ↦ congrArg Prod.snd heq⟩
  let grid : Finset (ℤ × ℤ) := slopes.biUnion fun slope ↦
    (intercepts slope).map (indexPair slope)
  have hmem {base rad : ℝ} {index : ℤ} :
      index ∈ Finset.Icc ⌈base - rad⌉ ⌊base + rad⌋ ↔ |base - index| ≤ rad := by
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
    constructor <;> intro hint <;> constructor <;> linarith [hint.1, hint.2]
  refine ⟨grid, ?_, ?_⟩
  · intro gridPoint
    have hintercept : point.2 - (gridPoint.2 : ℝ) + center * (point.1 - gridPoint.1) =
        interceptCenter gridPoint.1 - gridPoint.2 := by simp only [interceptCenter]; ring
    rw [hintercept, ← hmem, ← hmem]
    change (gridPoint.1 ∈ slopes ∧ gridPoint.2 ∈ intercepts gridPoint.1) ↔ gridPoint ∈ grid
    simp only [grid, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨hfirst, hsecond⟩
      exact ⟨_, hfirst, _, hsecond, by cases gridPoint; rfl⟩
    · rintro ⟨slope, hfirst, intercept, hsecond, heq⟩
      change (slope, intercept) = gridPoint at heq
      subst gridPoint
      exact ⟨hfirst, hsecond⟩
  · have hslopes : (slopes.card : ℝ) ≤ (2 * radius + 1) * scale := by
      calc
        _ ≤ 2 * (radius * scale) + 1 :=
          card_int_interval_le point.1 (radius * scale) (by positivity)
        _ ≤ _ := by nlinarith only [hscale]
    have hintercepts (slope : ℤ) : ((intercepts slope).card : ℝ) ≤ 2 * radius + 1 :=
      card_int_interval_le _ _ hradius
    calc
      (grid.card : ℝ) ≤ ∑ slope ∈ slopes, ((intercepts slope).card : ℝ) := by
        simpa only [grid, Nat.cast_sum, Finset.card_map] using
          (Nat.cast_le (α := ℝ)).2 (Finset.card_biUnion_le :
            grid.card ≤ ∑ slope ∈ slopes,
              ((intercepts slope).map (indexPair slope)).card)
      _ ≤ ∑ _slope ∈ slopes, (2 * radius + 1) :=
        Finset.sum_le_sum fun slope _ ↦ hintercepts slope
      _ = (slopes.card : ℝ) * (2 * radius + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        calc
          _ ≤ ((2 * radius + 1) * scale) * (2 * radius + 1) := by
            exact mul_le_mul_of_nonneg_right hslopes (by positivity)
          _ = _ := by ring

@[expose] def shearedGridStrip (center scale radius : ℝ) (gridPoint : ℤ × ℤ) : Set (ℝ × ℝ) :=
  {point | |point.1 - gridPoint.1| ≤ radius * scale ∧
    |point.2 - gridPoint.2 + center * (point.1 - gridPoint.1)| ≤ radius}

theorem isClosed_shearedGridStrip (center scale radius : ℝ) (gridPoint : ℤ × ℤ) :
    IsClosed (shearedGridStrip center scale radius gridPoint) := by
  change IsClosed ({point : ℝ × ℝ | |point.1 - gridPoint.1| ≤ radius * scale} ∩
    {point : ℝ × ℝ | |point.2 - gridPoint.2 + center * (point.1 - gridPoint.1)| ≤ radius})
  refine (isClosed_le ?_ continuous_const).inter (isClosed_le ?_ continuous_const) <;> fun_prop

theorem sum_eLpNorm_indicator_shearedGridStrip_sq_le {input : ℝ × ℝ → ℂ}
    (hinput : AEStronglyMeasurable input volume) (center : ℝ) {scale radius : ℝ}
    (hscale : 1 ≤ scale) (hradius : 0 ≤ radius) (grid : Finset (ℤ × ℤ)) :
    (∑ gridPoint ∈ grid,
      eLpNorm ((shearedGridStrip center scale radius gridPoint).indicator input) 2 volume ^
        (2 : ℕ)) ≤ ENNReal.ofReal ((2 * radius + 1) ^ 2 * scale) * eLpNorm input 2 volume ^
          (2 : ℕ) := by
  classical
  let strip := shearedGridStrip center scale radius
  have hmeas (gridPoint : ℤ × ℤ) : MeasurableSet (strip gridPoint) :=
    (isClosed_shearedGridStrip center scale radius gridPoint).measurableSet
  have hsq {fn : ℝ × ℝ → ℂ} (hfn : AEStronglyMeasurable fn volume) :
      eLpNorm fn 2 volume ^ (2 : ℕ) = ∫⁻ point, ‖fn point‖ₑ ^ (2 : ℕ) := by
    simpa only [ENNReal.rpow_two, ENNReal.coe_ofNat, NNReal.coe_ofNat] using
      eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := fn) (p := 2) (by norm_num)
  have hidentity (gridPoint : ℤ × ℤ) (point : ℝ × ℝ) :
      ‖(strip gridPoint).indicator input point‖ₑ ^ (2 : ℕ) =
        (strip gridPoint).indicator (fun value ↦ ‖input value‖ₑ ^ (2 : ℕ)) point := by
    by_cases hpoint : point ∈ strip gridPoint <;> simp [hpoint]
  have hsum (point : ℝ × ℝ) :
      (∑ gridPoint ∈ grid, ‖(strip gridPoint).indicator input point‖ₑ ^ (2 : ℕ)) ≤
        ENNReal.ofReal ((2 * radius + 1) ^ 2 * scale) * ‖input point‖ₑ ^ (2 : ℕ) := by
    obtain ⟨near, hnear, hcard⟩ :=
      exists_finset_shearedStrip_grid_card_le point center hscale hradius
    have hsub : grid.filter (fun gridPoint ↦ point ∈ strip gridPoint) ⊆ near := fun _ hpoint ↦
      (hnear _).mp (Finset.mem_filter.mp hpoint).2
    calc
      _ = ∑ gridPoint ∈ grid, (strip gridPoint).indicator
          (fun value ↦ ‖input value‖ₑ ^ (2 : ℕ)) point :=
        Finset.sum_congr rfl (fun gridPoint _ ↦ hidentity gridPoint point)
      _ ≤ _ := ?_
    simp only [indicator_apply]
    rw [← Finset.sum_filter (p := fun gridPoint ↦ point ∈ strip gridPoint), Finset.sum_const,
      nsmul_eq_mul]
    gcongr
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hcard)
  calc
    _ = ∫⁻ point, ∑ gridPoint ∈ grid, ‖(strip gridPoint).indicator input point‖ₑ ^ (2 : ℕ) := by
      rw [lintegral_finsetSum']
      · exact Finset.sum_congr rfl fun gridPoint _ ↦ hsq (hinput.indicator (hmeas gridPoint))
      · intro gridPoint _
        exact ((hinput.indicator (hmeas gridPoint)).aemeasurable.enorm).pow_const _
    _ ≤ ∫⁻ point, ENNReal.ofReal ((2 * radius + 1) ^ 2 * scale) * ‖input point‖ₑ ^ (2 : ℕ) :=
      lintegral_mono hsum
    _ = _ := by
      rw [lintegral_const_mul', hsq hinput]
      exact ENNReal.ofReal_ne_top

end Erdos352
