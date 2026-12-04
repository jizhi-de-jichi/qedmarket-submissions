module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

import Mathlib.MeasureTheory.Measure.Prod

public section

open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace MeasureTheory

theorem lintegral_comp_mul_left {function : ℝ → ℝ≥0∞} {scale : ℝ} (hscale : scale ≠ 0) :
    (∫⁻ coord : ℝ, function (scale * coord)) =
      ENNReal.ofReal |scale⁻¹| * ∫⁻ coord : ℝ, function coord := by
  let dilation : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ scale hscale).toMeasurableEquiv
  change (∫⁻ coord : ℝ, function (dilation coord)) = _
  rw [← lintegral_map_equiv function dilation]
  change (∫⁻ coord : ℝ, function coord ∂Measure.map (scale * ·) volume) = _
  rw [Real.map_volume_mul_left hscale, lintegral_smul_measure]
  rfl

theorem lintegral_prod_comp_mul_fst {function : ℝ × ℝ → ℝ≥0∞}
    (hfunction : Measurable function) {scale : ℝ → ℝ} (hscale : Measurable scale)
    (hnonzero : ∀ᵐ param : ℝ ∂volume, scale param ≠ 0) :
    (∫⁻ point : ℝ × ℝ, function (scale point.2 * point.1, point.2)) =
      ∫⁻ point : ℝ × ℝ, ENNReal.ofReal |(scale point.2)⁻¹| * function point := by
  have hmap : Measurable (fun point : ℝ × ℝ ↦ (scale point.2 * point.1, point.2)) :=
    ((hscale.comp measurable_snd).mul measurable_fst).prodMk measurable_snd
  have hpull : Measurable (fun point : ℝ × ℝ ↦ function (scale point.2 * point.1, point.2)) :=
    hfunction.comp hmap
  have hweight : Measurable (fun point : ℝ × ℝ ↦
      ENNReal.ofReal |(scale point.2)⁻¹| * function point) := by fun_prop
  change (∫⁻ point : ℝ × ℝ, function (scale point.2 * point.1, point.2)
      ∂(volume : Measure ℝ).prod volume) =
    ∫⁻ point : ℝ × ℝ, ENNReal.ofReal |(scale point.2)⁻¹| * function point
      ∂(volume : Measure ℝ).prod volume
  rw [lintegral_prod_symm _ hpull.aemeasurable, lintegral_prod_symm _ hweight.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hnonzero] with param hparam
  have hsection : Measurable (fun coord : ℝ ↦ function (coord, param)) :=
    hfunction.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_const_mul _ hsection,
    lintegral_comp_mul_left (function := fun coord ↦ function (coord, param)) hparam]

theorem quasiMeasurePreserving_mul_fst {scale : ℝ → ℝ} (hscale : Measurable scale)
    (hnonzero : ∀ᵐ param : ℝ ∂volume, scale param ≠ 0) :
    QuasiMeasurePreserving (fun point : ℝ × ℝ ↦ (scale point.2 * point.1, point.2)) := by
  have hmap : Measurable (fun point : ℝ × ℝ ↦ (scale point.2 * point.1, point.2)) :=
    ((hscale.comp measurable_snd).mul measurable_fst).prodMk measurable_snd
  refine ⟨hmap, AbsolutelyContinuous.mk ?_⟩
  intro region hregion hnull
  rw [Measure.map_apply hmap hregion]
  have havoid : ∀ᵐ point : ℝ × ℝ ∂volume, point ∉ region := by
    simpa [ae_iff] using hnull
  have havoid' := ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae havoid :
    ∀ᵐ point : ℝ × ℝ ∂volume, point.swap ∉ region)
  have hresult : ∀ᵐ point : ℝ × ℝ ∂volume, (scale point.2 * point.1, point.2) ∉ region := by
    have hsections : ∀ᵐ param : ℝ ∂volume, ∀ᵐ coord : ℝ ∂volume,
        (scale param * coord, param) ∉ region := by
      filter_upwards [hnonzero, havoid'] with param hp hsection
      have hmul : QuasiMeasurePreserving (fun coord : ℝ ↦ scale param * coord) :=
        ⟨measurable_const.mul measurable_id, by
          rw [Real.map_volume_mul_left hp]
          exact smul_absolutelyContinuous⟩
      exact hmul.ae hsection
    exact measurePreserving_swap.quasiMeasurePreserving.ae
      ((ae_prod_iff_ae_ae ((hregion.preimage (hmap.comp measurable_swap)).compl)).2 hsections)
  change volume {point : ℝ × ℝ | (scale point.2 * point.1, point.2) ∈ region} = 0
  simpa [ae_iff] using hresult

end MeasureTheory
