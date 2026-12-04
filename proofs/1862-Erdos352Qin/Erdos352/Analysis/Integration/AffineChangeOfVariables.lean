module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Erdos352.Analysis.Integration.FiberScaling
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

public section

open scoped ENNReal

namespace MeasureTheory

theorem measurePreserving_prod_sub_map (shift : ℝ → ℝ) (hshift : Measurable shift)
    (measure : Measure ℝ) [SFinite measure] :
    MeasurePreserving (fun point : ℝ × ℝ ↦ (point.1 - shift point.2, point.2))
      (volume.prod measure) (volume.prod measure) := by
  have hskew := (MeasurePreserving.id measure).skew_product
    (g := fun coord output ↦ output - shift coord)
    (measurable_snd.sub (hshift.comp measurable_fst))
    (Filter.Eventually.of_forall fun coord ↦ by
      simpa only [sub_eq_add_neg] using
        (measurePreserving_add_right (volume : Measure ℝ) (-shift coord)).map_eq)
  exact Measure.measurePreserving_swap.comp (hskew.comp Measure.measurePreserving_swap)

theorem lintegral_lintegral_mul_sub_mul (first second : ℝ → ℝ≥0∞)
    (hfirst : AEMeasurable first volume) (hsecond : AEMeasurable second volume)
    {ratio : ℝ} (hratio : ratio ≠ 0) :
    (∫⁻ shift : ℝ, ∫⁻ coord : ℝ, first coord * second (coord - ratio * shift)) =
      ENNReal.ofReal |ratio⁻¹| * (∫⁻ coord, first coord) * (∫⁻ coord, second coord) := by
  have hshear := measurePreserving_prod_sub_map (ratio * ·)
    (measurable_const.mul measurable_id) (volume : Measure ℝ)
  have hsecondShift : AEMeasurable
      (fun point : ℝ × ℝ ↦ second (point.1 - ratio * point.2)) (volume.prod volume) :=
    hsecond.comp_fst.comp_quasiMeasurePreserving hshear.quasiMeasurePreserving
  have hmeas : AEMeasurable (fun point : ℝ × ℝ ↦ first point.1 *
      second (point.1 - ratio * point.2)) (volume.prod volume) := hfirst.comp_fst.mul hsecondShift
  rw [lintegral_lintegral_swap hmeas.prod_swap]
  have hscale (coord : ℝ) :
      (∫⁻ shift : ℝ, second (coord - ratio * shift)) =
        ENNReal.ofReal |ratio⁻¹| * ∫⁻ shift, second shift := by
    rw [lintegral_comp_mul_left (function := fun shift ↦ second (coord - shift)) hratio,
      lintegral_sub_left_eq_self]
  have hsection (coord : ℝ) : AEMeasurable (fun shift ↦ second (coord - ratio * shift)) volume := by
    exact hsecond.comp_quasiMeasurePreserving
      (((Measure.measurePreserving_sub_left (volume : Measure ℝ) coord).quasiMeasurePreserving).comp
        (Measure.quasiMeasurePreserving_smul volume hratio))
  simp_rw [lintegral_const_mul'' _ (hsection _), hscale, ← mul_assoc]
  rw [lintegral_mul_const'' _ (hfirst.mul_const _), lintegral_mul_const'' _ hfirst,
    mul_comm (∫⁻ coord, first coord)]

end MeasureTheory
