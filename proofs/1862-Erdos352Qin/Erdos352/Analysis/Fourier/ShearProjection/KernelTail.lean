module

public import Erdos352.Analysis.Fourier.ShearProjection.Localization

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open MeasureTheory Set
open scoped ENNReal

namespace Erdos352

@[expose] noncomputable def shearDisplacement (scale anchor : ℝ)
    (shift : ℝ × ℝ) : ℝ × ℝ :=
  (shift.1 / scale, shift.2 + anchor * shift.1)

theorem lintegral_comp_shearDisplacement_snd
    {weight : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} (hweight : Measurable weight)
    {scale : ℝ} (hscale : 0 < scale) (anchor : ℝ) :
    (∫⁻ shift : (ℝ × ℝ) × (ℝ × ℝ), weight (shift.1, shearDisplacement scale anchor shift.2)) =
      ENNReal.ofReal scale * ∫⁻ shift, weight shift := by
  have hpull : Measurable (fun shift : (ℝ × ℝ) × (ℝ × ℝ) ↦
      weight (shift.1, shearDisplacement scale anchor shift.2)) := by
    unfold shearDisplacement
    fun_prop
  change (∫⁻ shift, weight (shift.1, shearDisplacement scale anchor shift.2)
    ∂(volume : Measure (ℝ × ℝ)).prod volume) =
    ENNReal.ofReal scale * ∫⁻ shift, weight shift ∂(volume : Measure (ℝ × ℝ)).prod volume
  rw [lintegral_prod _ hpull.aemeasurable, lintegral_prod _ hweight.aemeasurable]
  have hfiber (left : ℝ × ℝ) :
      (∫⁻ right : ℝ × ℝ, weight (left, shearDisplacement scale anchor right)) =
        ENNReal.ofReal scale * ∫⁻ right : ℝ × ℝ, weight (left, right) :=
    lintegral_div_fst_add_mul_snd (hweight.comp (measurable_const.prodMk measurable_id))
      hscale anchor
  simp_rw [hfiber]
  exact lintegral_const_mul _ (Measurable.lintegral_prod_right' hweight)

theorem exists_lintegral_enorm_shearDisplacement_tail_le :
    ∃ constant : ℝ≥0∞, constant < ⊤ ∧
      ∀ {scale : ℝ}, 0 < scale → ∀ anchor (region : Set ((ℝ × ℝ) × (ℝ × ℝ)))
        (kernel : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (bound : ℝ≥0∞), MeasurableSet region →
        (∀ shift ∈ region, ‖kernel shift‖ₑ ≤ bound * ENNReal.ofReal
          ((1 + ‖(shift.1, shearDisplacement scale anchor shift.2)‖) ^ (-20 : ℝ))) →
        (∫⁻ shift in region, ‖kernel shift‖ₑ) ≤ constant * ENNReal.ofReal scale * bound := by
  let decay (shift : (ℝ × ℝ) × (ℝ × ℝ)) := (1 + ‖shift‖) ^ (-20 : ℝ)
  let weight := fun shift ↦ ENNReal.ofReal (decay shift)
  have hweight : Measurable weight := by unfold weight decay; fun_prop
  have hfinite : (∫⁻ shift, weight shift) < ⊤ := by
    let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) volume
    let : (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure (volume : Measure (ℝ × ℝ)) volume
    exact finite_integral_one_add_norm (by norm_num [Module.finrank_prod])
  refine ⟨∫⁻ shift, weight shift, hfinite, ?_⟩
  intro scale hscale anchor region kernel bound hregion hbound
  have hpull : Measurable (fun shift : (ℝ × ℝ) × (ℝ × ℝ) ↦
      weight (shift.1, shearDisplacement scale anchor shift.2)) := by
    unfold shearDisplacement
    fun_prop
  calc
    _ ≤ ∫⁻ shift in region, bound * weight (shift.1, shearDisplacement scale anchor shift.2) :=
      setLIntegral_mono' hregion hbound
    _ ≤ ∫⁻ shift : (ℝ × ℝ) × (ℝ × ℝ),
        bound * weight (shift.1, shearDisplacement scale anchor shift.2) :=
      setLIntegral_le_lintegral _ _
    _ = _ := by
      rw [lintegral_const_mul _ hpull, lintegral_comp_shearDisplacement_snd hweight hscale]
      ac_rfl

theorem exists_lintegral_enorm_shearDisplacement_tail_le_of_high_bands :
    ∃ constant : ℝ≥0∞, constant < ⊤ ∧
      ∀ {high low scale : ℝ}, 1 ≤ low → low ≤ high → high ≤ low ^ 3 → 0 < scale →
        ∀ anchor {region : Set ((ℝ × ℝ) × (ℝ × ℝ))}, MeasurableSet region →
          ∀ (kernel : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (bound : ℝ≥0∞),
          (∀ shift ∈ region, ‖kernel shift‖ₑ ≤
            bound * ENNReal.ofReal (high ^ 2 * low ^ 2 / scale * low ^ (-20 : ℝ)) *
              ENNReal.ofReal
                ((1 + ‖(shift.1, shearDisplacement scale anchor shift.2)‖) ^ (-20 : ℝ))) →
          (∫⁻ shift in region, ‖kernel shift‖ₑ) ≤
            constant * bound * ENNReal.ofReal (low ^ (-12 : ℝ)) := by
  obtain ⟨constant, hconstant, htail⟩ := exists_lintegral_enorm_shearDisplacement_tail_le
  refine ⟨constant, hconstant, ?_⟩
  intro high low scale hlow hle hcube hscale anchor region hregion kernel bound hbound
  have hpos : 0 < low := zero_lt_one.trans_le hlow
  have hhigh : 0 < high := hpos.trans_le hle
  have hsquare : high ^ 2 ≤ low ^ 6 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ hhigh.le hcube 2
  have hpower : low ^ 8 * low ^ (-20 : ℝ) = low ^ (-12 : ℝ) := by
    rw [← Real.rpow_natCast low 8, ← Real.rpow_add hpos]
    norm_num
  have hcost : scale * (high ^ 2 * low ^ 2 / scale * low ^ (-20 : ℝ)) ≤ low ^ (-12 : ℝ) := by
    calc
      _ = high ^ 2 * low ^ 2 * low ^ (-20 : ℝ) := by field_simp
      _ ≤ low ^ 6 * low ^ 2 * low ^ (-20 : ℝ) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsquare (sq_nonneg _))
          (Real.rpow_nonneg hpos.le _)
      _ = _ := by rw [← pow_add, hpower]
  refine (htail hscale anchor region kernel _ hregion hbound).trans ?_
  calc
    _ = constant * bound * ENNReal.ofReal
        (scale * (high ^ 2 * low ^ 2 / scale * low ^ (-20 : ℝ))) := by
      rw [ENNReal.ofReal_mul hscale.le]
      ac_rfl
    _ ≤ _ := mul_le_mul_right (ENNReal.ofReal_le_ofReal hcost) _

end Erdos352
