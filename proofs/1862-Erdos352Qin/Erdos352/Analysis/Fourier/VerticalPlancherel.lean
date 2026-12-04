module

public import Erdos352.Analysis.Fourier.VerticalFourier

import Erdos352.Analysis.Fourier.Plancherel
import Mathlib.MeasureTheory.Integral.Prod

public section

open scoped ENNReal
open MeasureTheory

namespace Erdos352

theorem lintegral_sq_enorm_verticalFourier_eq {input : ℝ × ℝ → ℂ}
    (hinput : MemLp input 2 volume) (hintegrable : Integrable input) :
    (∫⁻ point, ‖verticalFourier input point‖ₑ ^ 2) = ∫⁻ point, ‖input point‖ₑ ^ 2 := by
  have hsquared : Integrable (fun point ↦ ‖input point‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hinput.aestronglyMeasurable).mp hinput
  have hsection : ∀ᵐ coord : ℝ ∂volume, Integrable (fun ord : ℝ ↦ input (coord, ord)) :=
    hintegrable.prod_right_ae
  have hsecSq : ∀ᵐ coord : ℝ ∂volume, Integrable (fun ord : ℝ ↦ ‖input (coord, ord)‖ ^ 2) :=
    hsquared.prod_right_ae
  change (∫⁻ point, ‖verticalFourier input point‖ₑ ^ 2 ∂(volume : Measure ℝ).prod volume) =
    ∫⁻ point, ‖input point‖ₑ ^ 2 ∂(volume : Measure ℝ).prod volume
  rw [lintegral_prod _ ((aemeasurable_verticalFourier hinput.aemeasurable).enorm.pow_const 2),
    lintegral_prod _ (hinput.aemeasurable.enorm.pow_const 2)]
  refine lintegral_congr_ae ?_
  filter_upwards [hsection, hsecSq] with coord hsection hsecSq
  have hmem := (memLp_two_iff_integrable_sq_norm hsection.aestronglyMeasurable).mpr hsecSq
  exact hmem.lintegral_sq_enorm_fourier_eq hsection

end Erdos352
