module

public import Erdos352.Analysis.Fourier.ShearProjection.Defs
public import Erdos352.Analysis.Integration.ProductReflection

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Ring

public section

open scoped ENNReal
open MeasureTheory

namespace Erdos352

theorem shearProjection_comp_horizontalReflection (input : ℝ × ℝ → ℂ) (line : ℝ × ℝ) :
    shearProjection (input ∘ horizontalReflection) (horizontalReflection line) =
      shearProjection input line := by
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hcomp : (∫ coord : ℝ, input (-coord, line.2 + (-line.1) * coord)) =
      ∫ coord : ℝ, input (coord, line.2 + line.1 * coord) := by
    have hfun : (fun coord : ℝ ↦ input (-coord, line.2 + (-line.1) * coord)) =
        fun coord : ℝ ↦
          (fun abscissa : ℝ ↦ input (abscissa, line.2 + line.1 * abscissa))
            ((MeasurableEquiv.neg ℝ) coord) := by
      funext coord
      change input (-coord, line.2 + (-line.1) * coord) =
        input (-coord, line.2 + line.1 * -coord)
      rw [neg_mul, mul_neg]
    rw [hfun]
    exact hmp.integral_comp' (fun abscissa : ℝ ↦ input (abscissa, line.2 + line.1 * abscissa))
  simpa only [shearProjection, Function.comp_apply, horizontalReflection] using hcomp

theorem shearProjectionDoubleDifference_comp_horizontalReflection (shift : ℝ)
    (left right : ℝ × ℝ → ℂ) (line : ℝ × ℝ) :
    shearProjectionDoubleDifference shift (right ∘ horizontalReflection)
        (left ∘ horizontalReflection) (horizontalReflection line) =
      shearProjectionDoubleDifference shift left right line := by
  let swapNegEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)).trans
      MeasurableEquiv.prodComm
  have hneg : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hmp : MeasurePreserving swapNegEquiv volume volume := by
    have hprod : MeasurePreserving (Prod.map (Neg.neg : ℝ → ℝ) (Neg.neg : ℝ → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      hneg.prod hneg
    have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ)
        ((volume : Measure ℝ).prod (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      Measure.measurePreserving_swap
    refine ⟨swapNegEquiv.measurable, ?_⟩
    have hcoe : (swapNegEquiv : ℝ × ℝ → ℝ × ℝ) =
        Prod.swap ∘ Prod.map (Neg.neg : ℝ → ℝ) (Neg.neg : ℝ → ℝ) :=
      rfl
    rw [hcoe, Measure.volume_eq_prod ℝ ℝ]
    exact (hswap.comp hprod).map_eq
  let integrand (coords : ℝ × ℝ) : ℂ :=
    let gap := coords.2 - coords.1
    let ordLeft := line.2 + line.1 * coords.1
    let ordRight := line.2 + line.1 * coords.2
    (gap : ℂ) * (left (coords.1, ordLeft - shift / gap) - left (coords.1, ordLeft)) *
      (right (coords.2, ordRight - shift / gap) - right (coords.2, ordRight))
  have hpoint (coords : ℝ × ℝ) :
      (let gap := coords.2 - coords.1
      let ordLeft := (horizontalReflection line).2 + (horizontalReflection line).1 * coords.1
      let ordRight := (horizontalReflection line).2 + (horizontalReflection line).1 * coords.2
      (gap : ℂ) * ((right ∘ horizontalReflection) (coords.1, ordLeft - shift / gap) -
          (right ∘ horizontalReflection) (coords.1, ordLeft)) *
        ((left ∘ horizontalReflection) (coords.2, ordRight - shift / gap) -
          (left ∘ horizontalReflection) (coords.2, ordRight))) =
        integrand (swapNegEquiv coords) := by
    change ((coords.2 - coords.1 : ℝ) : ℂ) *
        (right (-coords.1, line.2 + -line.1 * coords.1 - shift / (coords.2 - coords.1)) -
          right (-coords.1, line.2 + -line.1 * coords.1)) *
        (left (-coords.2, line.2 + -line.1 * coords.2 - shift / (coords.2 - coords.1)) -
          left (-coords.2, line.2 + -line.1 * coords.2)) =
      ((-coords.1 - -coords.2 : ℝ) : ℂ) *
        (left (-coords.2, line.2 + line.1 * -coords.2 - shift / (-coords.1 - -coords.2)) -
          left (-coords.2, line.2 + line.1 * -coords.2)) *
        (right (-coords.1, line.2 + line.1 * -coords.1 - shift / (-coords.1 - -coords.2)) -
          right (-coords.1, line.2 + line.1 * -coords.1))
    have hgap : coords.2 - coords.1 = -coords.1 - -coords.2 := by ring
    have hord1 : line.2 + -line.1 * coords.1 = line.2 + line.1 * -coords.1 := by ring
    have hord2 : line.2 + -line.1 * coords.2 = line.2 + line.1 * -coords.2 := by ring
    rw [hgap, hord1, hord2]
    ring
  change (∫ coords : ℝ × ℝ, _) = ∫ coords : ℝ × ℝ, integrand coords
  simp_rw [hpoint]
  exact hmp.integral_comp' integrand

theorem horizontalReflection_preimage_shearProjection_eq_zero (input : ℝ × ℝ → ℂ) :
    horizontalReflection ⁻¹' {line | shearProjection input line = 0} =
      {line | shearProjection (input ∘ horizontalReflection) line = 0} := by
  ext line
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have h := shearProjection_comp_horizontalReflection input (horizontalReflection line)
  rw [horizontalReflection_horizontalReflection] at h
  rw [h]

theorem lintegral_enorm_shearProjectionDoubleDifference_preimage_horizontalReflection
    (shift : ℝ) (left right : ℝ × ℝ → ℂ) (lines : Set (ℝ × ℝ)) :
    (∫⁻ line in horizontalReflection ⁻¹' lines,
      ‖shearProjectionDoubleDifference shift (right ∘ horizontalReflection)
        (left ∘ horizontalReflection) line‖ₑ) =
      ∫⁻ line in lines, ‖shearProjectionDoubleDifference shift left right line‖ₑ := by
  have hpoint (line : ℝ × ℝ) :
      ‖shearProjectionDoubleDifference shift (right ∘ horizontalReflection)
          (left ∘ horizontalReflection) line‖ₑ =
        ‖shearProjectionDoubleDifference shift left right (horizontalReflection line)‖ₑ := by
    have h := shearProjectionDoubleDifference_comp_horizontalReflection shift left right
      (horizontalReflection line)
    rw [horizontalReflection_horizontalReflection] at h
    rw [h]
  simp_rw [hpoint]
  exact measurePreserving_horizontalReflection.setLIntegral_comp_preimage_emb
    measurableEmbedding_horizontalReflection
    (fun line ↦ ‖shearProjectionDoubleDifference shift left right line‖ₑ) lines

theorem lintegral_enorm_shearProjectionDoubleDifference_comp_horizontalReflection
    (shift : ℝ) (origLeft origRight left right : ℝ × ℝ → ℂ) :
    (∫⁻ line in {line | shearProjection (origRight ∘ horizontalReflection) line = 0 ∧
        shearProjection (origLeft ∘ horizontalReflection) line = 0},
      ‖shearProjectionDoubleDifference shift (right ∘ horizontalReflection)
        (left ∘ horizontalReflection) line‖ₑ) =
      ∫⁻ line in {line | shearProjection origLeft line = 0 ∧
        shearProjection origRight line = 0},
        ‖shearProjectionDoubleDifference shift left right line‖ₑ := by
  have hset :
      horizontalReflection ⁻¹' {line | shearProjection origLeft line = 0 ∧
          shearProjection origRight line = 0} =
        {line | shearProjection (origRight ∘ horizontalReflection) line = 0 ∧
          shearProjection (origLeft ∘ horizontalReflection) line = 0} := by
    ext line
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, and_comm]
    have hl := shearProjection_comp_horizontalReflection origLeft (horizontalReflection line)
    have hr := shearProjection_comp_horizontalReflection origRight (horizontalReflection line)
    rw [horizontalReflection_horizontalReflection] at hl hr
    rw [hl, hr]
  rw [← hset]
  exact lintegral_enorm_shearProjectionDoubleDifference_preimage_horizontalReflection
    shift left right _

end Erdos352
