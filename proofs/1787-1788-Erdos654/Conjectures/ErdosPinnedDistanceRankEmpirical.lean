import Conjectures.ErdosPinnedDistanceWeakEmpirical
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Weak convergence of empirical ranks and selection of long comparable samples. -/

namespace ErdosPinnedDistances
open Finset MeasureTheory Set Filter ProbabilityTheory TopologicalSpace
open scoped Topology BoundedContinuousFunction
noncomputable section
open Classical

/-- The measures of the first n+1 observations of a sample. -/
def initialEmpirical {Ω X : Type*} [MeasurableSpace X] (Z : ℕ → Ω → X) (ω : Ω) (n : ℕ) :=
  empirical (range (n+1)) (by simp) (fun i => Z i ω)

private theorem dist_integrals {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : ProbabilityMeasure X) (f g : X →ᵇ ℝ) :
    dist (∫ x, f x ∂(μ : Measure X)) (∫ x, g x ∂(μ : Measure X)) ≤ dist f g := by
  rw [dist_eq_norm,dist_eq_norm,← integral_sub (f.integrable _) (g.integrable _)]
  exact (f-g).norm_integral_le_norm _

/-- Almost surely the empirical probability measures of pairwise independent observations
with a common law on a compact metric space converge weakly to that law. -/
theorem ae_initialEmpirical_tendsto {X Ω : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω] (μ : ProbabilityMeasure X)
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → X)
    (hlaw : ∀ i, HasLaw (Z i) (μ : Measure X) P)
    (hindep : Pairwise (fun i j => IndepFun (Z i) (Z j) P)) :
    ∀ᵐ ω ∂P, Tendsto (initialEmpirical Z ω) atTop (𝓝 μ) := by
  let F (j : ℕ) : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact (denseSeq C(X,ℝ) j)
  have test (j : ℕ) : ∀ᵐ ω ∂P, Tendsto (fun n => ∫ x, F j x ∂(initialEmpirical Z ω n : Measure X))
      atTop (𝓝 (∫ x, F j x ∂(μ : Measure X))) := by
    let f := F j
    have hf := f.continuous.measurable
    have hi : Integrable (f ∘ Z 0) P := by
      apply Integrable.comp_aemeasurable _ (hlaw 0).aemeasurable
      rw [(hlaw 0).map_eq]
      exact f.integrable _
    have law := strong_law_ae_real (fun i => f ∘ Z i) hi
      (fun i j hij => (hindep hij).comp hf hf)
      (fun i => ((hlaw i).identDistrib (hlaw 0)).comp hf)
    filter_upwards [law] with ω hω
    have hs := hω.comp (tendsto_add_atTop_nat 1)
    rw [(hlaw 0).integral_comp hf.aestronglyMeasurable] at hs
    simpa [initialEmpirical,empirical_integral,Function.comp_def,f] using hs
  filter_upwards [ae_all_iff.mpr test] with ω hω
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨j,hj⟩ := (Metric.denseRange_iff.mp (denseRange_denseSeq C(X,ℝ))) f.toContinuousMap (ε/4) (by positivity)
  have hf : dist f (F j) < ε/4 := by
    change dist f.toContinuousMap (denseSeq C(X,ℝ) j) < ε/4
    simpa [dist_comm] using hj
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (hω j) (ε/4) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  let I (p : ProbabilityMeasure X) (g : X →ᵇ ℝ) := ∫ x, g x ∂(p : Measure X)
  let p := initialEmpirical Z ω n
  have h₁ := dist_integrals p f (F j)
  have h₂ := dist_integrals μ (F j) f
  rw [dist_comm (F j) f] at h₂
  have h₃ := hN n hn
  change dist (I p (F j)) (I μ (F j)) < ε/4 at h₃
  calc
    _ ≤ dist (I p f) (I p (F j)) + dist (I p (F j)) (I μ (F j)) + dist (I μ (F j)) (I μ f) := by
      grw [dist_triangle (I p f) (I μ (F j)) (I μ f),dist_triangle (I p f) (I p (F j)) (I μ (F j))]
    _ < ε := by change dist (I p f) (I p (F j)) ≤ _ at h₁; change dist (I μ (F j)) (I μ f) ≤ _ at h₂; linarith

end
end ErdosPinnedDistances
