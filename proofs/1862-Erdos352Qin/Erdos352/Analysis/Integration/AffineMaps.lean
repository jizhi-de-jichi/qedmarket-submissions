/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.WithDensity

public section

open scoped ENNReal

namespace MeasureTheory.Measure

theorem map_volume_prod_affine {firstScale secondScale : ℝ}
    (hfirst : 0 < firstScale) (hsecond : 0 < secondScale)
    (offset : ℝ) {translate : ℝ → ℝ} (htranslate : Measurable translate) :
    (volume : Measure (ℝ × ℝ)).map
        (fun point ↦ (firstScale * point.1 + offset,
          secondScale * point.2 + translate point.1)) =
      (ENNReal.ofReal firstScale⁻¹ * ENNReal.ofReal secondScale⁻¹) • volume := by
  have hmap {scale : ℝ} (hscale : 0 < scale) (shift : ℝ) :
      (volume : Measure ℝ).map (fun value ↦ scale * value + shift) =
        ENNReal.ofReal scale⁻¹ • volume := by
    change (volume : Measure ℝ).map ((· + shift) ∘ (scale * ·)) = _
    rw [← Measure.map_map (measurable_add_const shift) (measurable_const_mul scale),
      Real.map_volume_mul_left hscale.ne', abs_of_pos (inv_pos.mpr hscale),
      Measure.map_smul, map_add_right_eq_self]
  have hpreserving : MeasurePreserving (fun value : ℝ ↦ firstScale * value + offset)
      volume (ENNReal.ofReal firstScale⁻¹ • volume) :=
    ⟨(measurable_const_mul firstScale).add_const offset, hmap hfirst offset⟩
  have hmeas : Measurable fun point : ℝ × ℝ ↦ secondScale * point.2 + translate point.1 :=
    (measurable_snd.const_mul secondScale).add (htranslate.comp measurable_fst)
  have hskew := hpreserving.skew_product (g := fun coord ordinate ↦
    secondScale * ordinate + translate coord) hmeas
    (ae_of_all volume fun coord ↦ hmap hsecond (translate coord))
  simpa only [volume_eq_prod ℝ ℝ, prod_smul_left, prod_smul_right, smul_smul, mul_comm]
    using hskew.map_eq

theorem quasiMeasurePreserving_volume_prod_affine {firstScale secondScale : ℝ}
    (hfirst : 0 < firstScale) (hsecond : 0 < secondScale)
    (offset : ℝ) {translate : ℝ → ℝ} (htranslate : Measurable translate) :
    QuasiMeasurePreserving
      (fun point : ℝ × ℝ ↦
        (firstScale * point.1 + offset, secondScale * point.2 + translate point.1))
      volume volume := by
  refine ⟨((measurable_fst.const_mul firstScale).add_const offset).prodMk
    ((measurable_snd.const_mul secondScale).add (htranslate.comp measurable_fst)), ?_⟩
  rw [map_volume_prod_affine hfirst hsecond offset htranslate]
  exact smul_absolutelyContinuous

end MeasureTheory.Measure

namespace MeasureTheory

theorem MemLp.comp_volume_prod_affine {codomain : Type*}
    [TopologicalSpace codomain] [ContinuousENorm codomain]
    {input : ℝ × ℝ → codomain} {exponent : ℝ≥0∞} (hinput : MemLp input exponent volume)
    {firstScale secondScale : ℝ} (hfirst : 0 < firstScale) (hsecond : 0 < secondScale)
    (offset : ℝ) {translate : ℝ → ℝ} (htranslate : Measurable translate) :
    MemLp (input ∘ fun point : ℝ × ℝ ↦
      (firstScale * point.1 + offset, secondScale * point.2 + translate point.1))
      exponent volume := by
  refine MemLp.comp_of_map ?_
    (Measure.quasiMeasurePreserving_volume_prod_affine
      hfirst hsecond offset htranslate).aemeasurable
  rw [Measure.map_volume_prod_affine hfirst hsecond offset htranslate]
  exact hinput.smul_measure (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

end MeasureTheory
