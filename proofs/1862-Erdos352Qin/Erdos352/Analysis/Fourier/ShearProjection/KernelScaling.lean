/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.ShearProjection.BilinearKernel

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Filter Function MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Erdos352

@[expose] noncomputable def shearFrequencyDilation (high low scale anchor : ℝ)
    (point : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((high * point.1.1, high * point.1.2),
    ((low / scale) * point.2.1 + anchor * (low * point.2.2), low * point.2.2))

private theorem map_triangularDilation_volume {first second : ℝ} (hfirst : 0 < first)
    (hsecond : 0 < second) (anchor : ℝ) :
    Measure.map (fun point : ℝ × ℝ ↦ (first * point.1 + anchor * (second * point.2),
      second * point.2)) volume = ENNReal.ofReal ((first * second)⁻¹) • volume := by
  let diagonal := Prod.map (first * ·) (second * ·)
  let shear := fun point : ℝ × ℝ ↦ (point.1 + anchor * point.2, point.2)
  have hshear : MeasurePreserving shear volume volume := by
    have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
      measurePreserving_swap
    have hskew : MeasurePreserving (fun point : ℝ × ℝ ↦
        (point.1, point.2 + anchor * point.1)) volume volume :=
      (MeasurePreserving.id volume).skew_product
        (g := fun ordinate abscissa ↦ abscissa + anchor * ordinate) (by fun_prop)
        (ae_of_all _ fun ordinate ↦ (measurePreserving_add_right volume _).map_eq)
    exact hswap.comp (hskew.comp hswap)
  have hdiag : Measure.map diagonal volume = ENNReal.ofReal ((first * second)⁻¹) • volume := by
    change Measure.map (Prod.map (first * ·) (second * ·)) ((volume : Measure ℝ).prod volume) = _
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Real.map_volume_mul_left hfirst.ne', Real.map_volume_mul_left hsecond.ne',
      abs_of_pos (inv_pos.mpr hfirst), abs_of_pos (inv_pos.mpr hsecond),
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hfirst.le), mul_inv]
    rfl
  change Measure.map (shear ∘ diagonal) volume = _
  rw [← Measure.map_map hshear.measurable (by unfold diagonal; fun_prop), hdiag,
    Measure.map_smul, hshear.map_eq]

theorem map_shearFrequencyDilation_volume {high low scale : ℝ} (hhigh : 0 < high)
    (hlow : 0 < low) (hscale : 0 < scale) (anchor : ℝ) :
    Measure.map (shearFrequencyDilation high low scale anchor) volume =
      ENNReal.ofReal ((high ^ 2 * low ^ 2 / scale)⁻¹) • volume := by
  let right := fun point : ℝ × ℝ ↦
    (low / scale * point.1 + anchor * (low * point.2), low * point.2)
  let left := fun point : ℝ × ℝ ↦ (high * point.1 + 0 * (high * point.2), high * point.2)
  have hleft : (fun point : ℝ × ℝ ↦ (high * point.1, high * point.2)) = left := by
    funext point
    simp only [left, zero_mul, add_zero]
  change Measure.map (Prod.map (fun point ↦ (high * point.1, high * point.2)) right)
    ((volume : Measure (ℝ × ℝ)).prod volume) = _
  rw [hleft, ← Measure.map_prod_map _ _ (by unfold left; fun_prop) (by unfold right; fun_prop),
    map_triangularDilation_volume hhigh hhigh 0,
    map_triangularDilation_volume (div_pos hlow hscale) hlow anchor,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg hhigh.le hhigh.le)), ← mul_inv]
  congr 3
  ring

theorem integral_eq_smul_integral_shearFrequencyDilation {high low scale : ℝ}
    (hhigh : 0 < high) (hlow : 0 < low) (hscale : 0 < scale) (anchor : ℝ)
    {integrand : (ℝ × ℝ) × (ℝ × ℝ) → ℂ} (hintegrand : Measurable integrand) :
    (∫ point, integrand point) = (high ^ 2 * low ^ 2 / scale) •
      ∫ point, integrand (shearFrequencyDilation high low scale anchor point) := by
  have hdilation : Measurable (shearFrequencyDilation high low scale anchor) := by
    unfold shearFrequencyDilation
    fun_prop
  rw [← integral_map hdilation.aemeasurable hintegrand.aestronglyMeasurable,
    map_shearFrequencyDilation_volume hhigh hlow hscale anchor, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem inverseShearPhase_shearFrequencyDilation (high low scale anchor : ℝ)
    (shift point : (ℝ × ℝ) × (ℝ × ℝ)) :
    inverseShearPhase shift.1 (shearFrequencyDilation high low scale anchor point).1 *
        inverseShearPhase shift.2 (shearFrequencyDilation high low scale anchor point).2 =
      Complex.exp ((2 * Real.pi *
        (high * (point.1.1 * shift.1.1 + point.1.2 * shift.1.2) +
          low * (point.2.1 * (shift.2.1 / scale) +
            point.2.2 * (shift.2.2 + anchor * shift.2.1))) : ℝ) * Complex.I) := by
  rw [inverseShearPhase, inverseShearPhase, ← Complex.exp_add]
  congr 1
  simp only [shearFrequencyDilation]
  push_cast
  ring

theorem phasedShearKernel_eq_smul_integral_shearFrequencyDilation (phase : Fin 3)
    {leftCutoff rightCutoff : ℝ × ℝ → ℂ} (hleft : Measurable leftCutoff)
    (hright : Measurable rightCutoff) {high low scale : ℝ} (hhigh : 0 < high)
    (hlow : 0 < low) (hscale : 0 < scale) (anchor : ℝ) (shift : (ℝ × ℝ) × (ℝ × ℝ)) :
    phasedShearKernel phase leftCutoff rightCutoff shift = (high ^ 2 * low ^ 2 / scale) •
      ∫ point : (ℝ × ℝ) × (ℝ × ℝ), phasedShearSymbol phase leftCutoff rightCutoff
        (shearFrequencyDilation high low scale anchor point) * Complex.exp ((2 * Real.pi *
          (high * (point.1.1 * shift.1.1 + point.1.2 * shift.1.2) +
            low * (point.2.1 * (shift.2.1 / scale) +
              point.2.2 * (shift.2.2 + anchor * shift.2.1))) : ℝ) * Complex.I) := by
  rw [phasedShearKernel, integral_eq_smul_integral_shearFrequencyDilation hhigh hlow hscale anchor]
  · congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun point ↦ by
      dsimp only
      rw [inverseShearPhase_shearFrequencyDilation]
  · unfold phasedShearSymbol inverseShearPhase reciprocalShearPhase
    have hnum : Measurable (fun point : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ![point.1.2 + point.2.2, point.1.2, point.2.2] phase) := by
      fin_cases phase <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> fun_prop
    fun_prop

end Erdos352
