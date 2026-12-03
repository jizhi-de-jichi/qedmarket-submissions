import Conjectures.ErdosPinnedDistanceCarrierChains
import Conjectures.ErdosPinnedDistanceCarrierMarks
import Conjectures.ErdosPinnedDistanceWeakCounts
import Conjectures.ErdosPinnedDistanceWeakEmpirical
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The clopen mark flag survives weak limits and transfers the weighted limiting
event back to the finite mass of entirely unmarked good fibres. -/

namespace ErdosPinnedDistances
open MeasureTheory Filter Finset Set
open scoped Topology BoundedContinuousFunction
noncomputable section
open Classical

private theorem first_base_sum (P : Finset Plane) (f : Plane → Plane → ℝ) :
    ∑ q ∈ goodSamples P, f q.1 q.2.1 = 2*∑ x ∈ P, ∑ a ∈ P,
      (if a ∈ P.erase x ∧ (fiber P x (dist x a)).card=3 then f x a else 0) := by
  unfold goodSamples
  rw [sum_filter]
  simp only [sum_product,mul_sum]
  apply sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  have inner b : (∑ c ∈ P, if GoodTriple P x a b c then f x a else 0) =
      (completions P x a b : ℝ)*f x a := by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  simp_rw [inner]
  rw [← sum_mul,← Nat.cast_sum,pin_base_multiplicity]
  split <;> simp_all

theorem weighted_good_samples_eq (P : Finset Plane) (v : Plane → ℝ → ℝ) :
    ∑ q ∈ goodSamples P, v q.1 (dist q.1 q.2.1) =
      2*pairWeightSum P (selectedBaseWeight P v id) := by
  rw [first_base_sum P (fun x y => v x (dist x y))]
  congr 1
  apply sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp [selectedBaseWeight,fiber,and_comm]

theorem weighted_unmarked_samples_eq {ι : Type*} (P : Finset Plane) (v : Plane → ℝ → ℝ)
    (assign : Plane → Option ι) :
    ∑ q ∈ goodSamples P, (if ¬(markedBases assign (fiber P q.1 (dist q.1 q.2.1))).Nonempty
      then v q.1 (dist q.1 q.2.1) else 0) =
      2*pairWeightSum P (selectedBaseWeight P v (unmarkedFiber assign)) := by
  rw [first_base_sum P (fun x y => if ¬(markedBases assign (fiber P x (dist x y))).Nonempty
    then v x (dist x y) else 0)]
  congr 1
  apply sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hm : (markedBases assign (fiber P x (dist x y))).Nonempty
  · simp [selectedBaseWeight,unmarkedFiber,hm]
  · simp only [selectedBaseWeight,unmarkedFiber,hm,ite_false,not_false_eq_true,ite_true]
    simp [fiber,and_comm]

/-- Weak convergence of marked quadruples with a clopen unmarked flag gives the
required one-percent estimate for the actual good pin–base fibres. -/
theorem eventual_unmarked_fiber_mass {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [MeasurableSingletonClass X] (P : ℕ → Finset Plane)
    (assign : ℕ → Plane → Option ι) (v : ℕ → Plane → ℝ → ℝ) (attr : ℕ → SamplePoint → X)
    (nonempty : ∀ n, (goodSamples (P n)).Nonempty) (F : Set X) (hF : IsClopen F) (W : X →ᵇ ℝ)
    (flags : ∀ n q, q ∈ goodSamples (P n) →
      (attr n q ∈ F ↔ ¬(markedBases (assign n) (fiber (P n) q.1 (dist q.1 q.2.1))).Nonempty))
    (weights : ∀ n q, q ∈ goodSamples (P n) → W (attr n q) = v n q.1 (dist q.1 q.2.1))
    (μ : ProbabilityMeasure X)
    (weak : Tendsto (fun n => empirical (goodSamples (P n)) (nonempty n) (attr n)) atTop (𝓝 μ))
    (limit : 100*(∫ x, F.indicator W x ∂(μ : Measure X)) < ∫ x, W x ∂(μ : Measure X)) :
    ∀ᶠ n in atTop, 100*pairWeightSum (P n) (selectedBaseWeight (P n) (v n) (unmarkedFiber (assign n))) ≤
      pairWeightSum (P n) (selectedBaseWeight (P n) (v n) id) := by
  let T : X →ᵇ ℝ := BoundedContinuousFunction.indicator F hF * W
  have val (x : X) : T x = F.indicator W x := by
    by_cases hx : x ∈ F <;> simp [T,BoundedContinuousFunction.indicator,hx]
  have converges := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak
  have lim : 100*(∫ x, T x ∂(μ : Measure X)) < ∫ x, W x ∂(μ : Measure X) := by
    simpa only [val] using limit
  filter_upwards [((converges T).const_mul 100).eventually_lt (converges W) lim] with n hn
  let G := goodSamples (P n)
  have den : (0 : ℝ) < G.card := by exact_mod_cast (nonempty n).card_pos
  rw [empirical_integral,empirical_integral,mul_div_assoc'] at hn
  have h := (div_lt_div_iff_of_pos_right den).mp hn
  have bad : ∑ q ∈ G, T (attr n q) =
      2*pairWeightSum (P n) (selectedBaseWeight (P n) (v n) (unmarkedFiber (assign n))) := by
    rw [← weighted_unmarked_samples_eq]
    apply sum_congr rfl
    intro q hq
    rw [val,Set.indicator_apply,weights n q hq]
    simp only [flags n q hq]
  have good : ∑ q ∈ G, W (attr n q) =
      2*pairWeightSum (P n) (selectedBaseWeight (P n) (v n) id) := by
    rw [← weighted_good_samples_eq]
    exact sum_congr rfl fun q hq => weights n q hq
  change 100*(∑ q ∈ G, T (attr n q)) < ∑ q ∈ G, W (attr n q) at h
  rw [bad,good] at h
  linarith only [h]

end
end ErdosPinnedDistances
