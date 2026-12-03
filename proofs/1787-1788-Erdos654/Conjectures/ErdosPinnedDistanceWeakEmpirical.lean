import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Uniform sampling of a finite indexed family, allowing repeated values. -/

namespace ErdosPinnedDistances
open Finset MeasureTheory
open scoped ENNReal BoundedContinuousFunction
noncomputable section
open Classical

def empirical {I X : Type*} [MeasurableSpace X] (S : Finset I) (hS : S.Nonempty)
    (g : I → X) : ProbabilityMeasure X :=
  ⟨(S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (g i), ⟨by
    rw [Measure.smul_apply,Measure.finsetSum_apply]
    simp [smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast card_ne_zero.mpr hS) (by simp)⟩⟩

theorem empirical_integral {I X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (S : Finset I) (hS : S.Nonempty) (g : I → X) (f : X → ℝ) :
    ∫ x, f x ∂(empirical S hS g : Measure X) = (∑ i ∈ S, f (g i)) / S.card := by
  change (∫ x, f x ∂((S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (g i))) = _
  rw [integral_smul_measure,integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp [div_eq_mul_inv,mul_comm]

theorem empirical_prod_integral {I X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X]
    (S : Finset I) (hS : S.Nonempty) (g : I → X) (f : X × X →ᵇ ℝ) :
    ∫ z, f z ∂((empirical S hS g : Measure X).prod (empirical S hS g : Measure X)) =
      (∑ x ∈ S, ∑ y ∈ S, f (g x,g y)) / (S.card : ℝ)^2 := by
  rw [integral_prod (μ := (empirical S hS g : Measure X)) (ν := (empirical S hS g : Measure X)) f (f.integrable _)]
  rw [empirical_integral]
  simp_rw [empirical_integral S hS g (fun y => f (_,y))]
  rw [← sum_div]
  ring

theorem empirical_apply {I X : Type*} [MeasurableSpace X] (S : Finset I)
    (hS : S.Nonempty) (g : I → X) (B : Set X) (hB : MeasurableSet B) :
    (empirical S hS g : Measure X) B = ((S.filter (fun i => g i ∈ B)).card : ℝ≥0∞) / S.card := by
  change ((S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (g i)) B = _
  rw [Measure.smul_apply,Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _ hB,Set.indicator_apply,Pi.one_apply,smul_eq_mul,
    sum_boole,div_eq_mul_inv]
  rw [mul_comm]

theorem empirical_ae {I X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (S : Finset I) (hS : S.Nonempty) (g : I → X) {p : X → Prop}
    (hp : ∀ i ∈ S, p (g i)) : ∀ᵐ x ∂(empirical S hS g : Measure X), p x := by
  change ∀ᵐ x ∂((S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (g i)), p x
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  exact fun i hi => by simpa using hp i hi

end
end ErdosPinnedDistances
