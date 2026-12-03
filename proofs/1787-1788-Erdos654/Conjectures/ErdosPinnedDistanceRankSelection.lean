import Conjectures.ErdosPinnedDistanceRankEmpirical
import Conjectures.ErdosPinnedDistanceRankLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! From large expected sample chains to a deterministic closed chain of positive mass. -/

namespace ErdosPinnedDistances
open Finset MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
open Classical

/-- Select a realization satisfying an almost-sure condition and retaining a positive
fraction along an unbounded sequence of sample sizes. -/
theorem exists_frequently_large_sample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℝ} (hd : 0 < d) (f : ℕ → Ω → ℝ)
    (hf : ∀ n, Measurable (f n)) (hb : ∀ n ω, f n ω ∈ Set.Icc 0 1)
    (hmean : ∃ᶠ n in atTop, d ≤ ∫ ω, f n ω ∂P) {G : Ω → Prop}
    (hG : ∀ᵐ ω ∂P, G ω) :
    ∃ ω, G ω ∧ ∃ᶠ n in atTop, d/2 ≤ f n ω := by
  by_contra! H
  let g (n : ℕ) (ω : Ω) := max 0 (f n ω - d/2)
  have gm (n : ℕ) : Measurable (g n) := measurable_const.max ((hf n).sub_const _)
  have gb (n : ℕ) (ω : Ω) : ‖g n ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left ..)]
    exact max_le (by norm_num) (by linarith [(hb n ω).2])
  have hg := tendsto_integral_of_dominated_convergence (μ := P) (F := g) (f := fun _ => (0:ℝ))
    (fun _ => (1:ℝ)) (fun n => (gm n).aestronglyMeasurable) (integrable_const 1)
    (fun n => Eventually.of_forall (gb n)) (by
      filter_upwards [hG] with ω hω
      apply Tendsto.congr' _ (tendsto_const_nhds (x := (0:ℝ)))
      filter_upwards [H ω hω] with n hn
      exact (max_eq_left (by linarith : f n ω - d/2 ≤ 0)).symm)
  simp only [integral_zero] at hg
  obtain ⟨n,h₁,h₂⟩ := (hmean.and_eventually (hg.eventually_lt_const (by linarith : 0 < d/2))).exists
  have gi : Integrable (g n) P := (integrable_const (1:ℝ)).mono' (gm n).aestronglyMeasurable
    (Eventually.of_forall (gb n))
  have fi : Integrable (f n) P := (integrable_const (1:ℝ)).mono' (hf n).aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs,abs_of_nonneg (hb n ω).1] using (hb n ω).2)
  have h := integral_mono (μ := P) fi ((integrable_const (d/2)).add gi) (fun ω => by
    change f n ω ≤ d/2 + max 0 (f n ω - d/2)
    linarith [le_max_right 0 (f n ω-d/2)])
  change _ ≤ ∫ ω, d/2 + g n ω ∂P at h
  rw [integral_add (integrable_const _) gi] at h
  simp at h
  linarith

end
end ErdosPinnedDistances
