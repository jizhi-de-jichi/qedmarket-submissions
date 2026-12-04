module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Prod

public section

open MeasureTheory

namespace Erdos352

@[expose] noncomputable def shearProjection (input : ℝ × ℝ → ℂ) (line : ℝ × ℝ) : ℂ :=
  ∫ coord : ℝ, input (coord, line.2 + line.1 * coord)

@[expose] noncomputable def shearProjectionDoubleDifference (shift : ℝ)
    (left right : ℝ × ℝ → ℂ) (line : ℝ × ℝ) : ℂ :=
  ∫ coords : ℝ × ℝ,
    let gap := coords.2 - coords.1
    let ordLeft := line.2 + line.1 * coords.1
    let ordRight := line.2 + line.1 * coords.2
    (gap : ℂ) * (left (coords.1, ordLeft - shift / gap) - left (coords.1, ordLeft)) *
      (right (coords.2, ordRight - shift / gap) - right (coords.2, ordRight))

theorem measurable_shearProjection {input : ℝ × ℝ → ℂ} (hinput : Measurable input) :
    Measurable (shearProjection input) := by
  have hcomposition : Measurable (fun pair : (ℝ × ℝ) × ℝ ↦
      input (pair.2, pair.1.2 + pair.1.1 * pair.2)) :=
    hinput.comp (measurable_snd.prodMk
      (measurable_fst.snd.add (measurable_fst.fst.mul measurable_snd)))
  exact hcomposition.stronglyMeasurable.integral_prod_right'.measurable

end Erdos352
