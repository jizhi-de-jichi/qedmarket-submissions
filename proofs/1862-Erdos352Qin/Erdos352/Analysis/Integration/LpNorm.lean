/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.Tactic.NormNum

public section

open scoped ENNReal

namespace MeasureTheory

theorem lintegral_sq_enorm_eq_eLpNorm_sq {domain codomain : Type*} [MeasurableSpace domain]
    [TopologicalSpace codomain] [ENorm codomain] {μ : Measure domain} {input : domain → codomain}
    (hinput : AEStronglyMeasurable input μ) :
    (∫⁻ point, ‖input point‖ₑ ^ 2 ∂μ) = eLpNorm input 2 μ ^ 2 := by
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := input) (p := 2) (by norm_num)).symm

end MeasureTheory
