module

public import Erdos352.Analysis.Fourier.ShearProjection.Modulation

import Mathlib.MeasureTheory.Integral.Bochner.Basic

public section

open MeasureTheory

namespace Erdos352

theorem integral_gap_mul_modulatedDifference (coord carrier : ℝ) (line : ℝ × ℝ)
    (input : ℝ × ℝ → ℂ)
    (hint : Integrable (fun abscissa : ℝ ↦
      let lift := 1 / (coord - abscissa)
      let ordinate := line.2 + line.1 * abscissa
      Complex.exp (-2 * Real.pi * Complex.I * carrier * lift) *
        (input (abscissa, ordinate - lift) - input (abscissa, ordinate))))
    (hweight : Integrable (fun abscissa : ℝ ↦
      let lift := 1 / (coord - abscissa)
      let ordinate := line.2 + line.1 * abscissa
      (abscissa : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * carrier * lift) *
        (input (abscissa, ordinate - lift) - input (abscissa, ordinate))))) :
    (∫ abscissa : ℝ,
      let lift := 1 / (coord - abscissa)
      let ordinate := line.2 + line.1 * abscissa
      ((coord - abscissa : ℝ) : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * carrier * lift) *
        (input (abscissa, ordinate - lift) - input (abscissa, ordinate)))) =
      (coord : ℂ) * modulatedShearProjection coord carrier input line -
        modulatedShearProjection coord carrier (fun point ↦ (point.1 : ℂ) * input point) line := by
  let integrand (abscissa : ℝ) : ℂ :=
    let lift := 1 / (coord - abscissa)
    let ordinate := line.2 + line.1 * abscissa
    Complex.exp (-2 * Real.pi * Complex.I * carrier * lift) *
      (input (abscissa, ordinate - lift) - input (abscissa, ordinate))
  have hsplit : (∫ abscissa : ℝ, ((coord - abscissa : ℝ) : ℂ) * integrand abscissa) =
      ∫ abscissa : ℝ, (coord : ℂ) * integrand abscissa - (abscissa : ℂ) * integrand abscissa := by
    simp only [Complex.ofReal_sub, sub_mul]
  rw [hsplit, integral_sub (hint.const_mul _) hweight, integral_const_mul]
  unfold modulatedShearProjection
  congr 1
  apply integral_congr_ae
  filter_upwards with abscissa
  dsimp only [integrand]
  ring

end Erdos352
