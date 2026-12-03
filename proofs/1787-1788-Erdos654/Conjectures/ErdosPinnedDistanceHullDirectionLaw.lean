import Conjectures.ErdosPinnedDistanceHullDomination
import Conjectures.ErdosPinnedDistanceHullFiber

/-! The global compact law of normalized independent pair directions controls every
positive-density sequence of node subsets. -/

namespace ErdosPinnedDistances.HullSampling
open MeasureTheory Filter Set Finset
open scoped Topology ENNReal NNReal
noncomputable section
open Classical

abbrev DirectionDisk := ↥(Metric.closedBall (0 : Plane) 1)

def siteDirection (x y : Plane) : DirectionDisk := ⟨(dist x y)⁻¹ • (x-y),by
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_nonneg dist_nonneg,← dist_eq_norm]
  by_cases h : dist x y = 0
  · simp [h]
  · simp [h]⟩

theorem siteDirection_relation (x y : Plane) : x-y = dist x y • (siteDirection x y : Plane) := by
  change x-y=dist x y • ((dist x y)⁻¹ • (x-y))
  by_cases h : x=y
  · simp [h]
  · simp [smul_smul,(dist_pos.mpr h).ne']

theorem siteDirection_normalized (x y c : Plane) {r : ℝ} (hr : 0<r) :
    r • (x-c) - r • (y-c) = dist (r • (x-c)) (r • (y-c)) • (siteDirection x y : Plane) := by
  rw [← smul_sub,sub_sub_sub_cancel_right,dist_smul₀,Real.norm_eq_abs,abs_of_pos hr,
    dist_sub_right, mul_smul,← siteDirection_relation]

def directionLaw (P : Finset Plane) (hp : P.Nonempty) : ProbabilityMeasure DirectionDisk :=
  empirical (P ×ˢ P) (hp.product hp) (fun z => siteDirection z.1 z.2)

theorem directionLaw_subsequence (P : ℕ → Finset Plane) (hp : ∀ n, (P n).Nonempty) :
    ∃ (law : ProbabilityMeasure DirectionDisk) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => directionLaw (P (φ k)) (hp (φ k))) atTop (𝓝 law) := by
  let : CompactSpace DirectionDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact CompactSpace.tendsto_subseq (fun n => directionLaw (P n) (hp n))

/-- A node containing asymptotic root-label proportion `w > 0` has a pair direction
law absolutely continuous with respect to the root pair direction law. -/
theorem node_direction_absolutelyContinuous (P Q : ℕ → Finset Plane) (hp : ∀ n, (P n).Nonempty)
    (hq : ∀ n, (Q n).Nonempty) (hs : ∀ n, Q n ⊆ P n) {w : ℝ≥0} (hw : 0<w)
    (hc : Tendsto (fun n => ((Q n).card:ℝ≥0)/(P n).card) atTop (𝓝 w))
    {μ ν : ProbabilityMeasure DirectionDisk}
    (hμ : Tendsto (fun n => directionLaw (Q n) (hq n)) atTop (𝓝 μ))
    (hν : Tendsto (fun n => directionLaw (P n) (hp n)) atTop (𝓝 ν)) : (μ : Measure DirectionDisk) ≪ (ν : Measure DirectionDisk) := by
  let : CompactSpace DirectionDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  apply weak_limit_absolutelyContinuous (hc.pow 2) (pow_ne_zero 2 hw.ne') hμ hν
  intro n
  have H := empirical_pair_subset_scaled (hp n) (hq n) (hs n) (fun z => siteDirection z.1 z.2)
  change (((((Q n).card:ℝ≥0)/(P n).card)^2 : ℝ≥0) : ℝ≥0∞) • (directionLaw (Q n) (hq n) : Measure DirectionDisk) ≤ _
  have hp0 : ((P n).card:ℝ≥0) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (hp n)
  simpa [directionLaw,ENNReal.coe_div hp0] using H

end
end ErdosPinnedDistances.HullSampling
