import Conjectures.ErdosPinnedDistanceWeakLaws
import Conjectures.ErdosPinnedDistanceWeakCompact
import Conjectures.ErdosPinnedDistanceRigidity

/-! The finite near-extremizers yield the impossible compact limiting law. -/

namespace ErdosPinnedDistances
open MeasureTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section

theorem noThree_meanGap_of_no_limit
    (h : ∀ (μ : ProbabilityMeasure (Fin 4 → Plane)) (ν : ProbabilityMeasure Plane),
      IsCompact (ν : Measure Plane).support → (ν : Measure Plane).support.Nontrivial →
      ¬ LimitLaw (μ : Measure (Fin 4 → Plane)) (ν : Measure Plane) (fun i ω => ω i)) :
    NoThreeMeanGap := by
  by_contra hn
  let t (n : ℕ) : ℝ := (1 / ((n : ℝ)+1))/2
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have ht' (n : ℕ) : t n ≤ 1/2 := by
    dsimp [t]
    gcongr
    exact (one_div_le_one_div_of_le (by norm_num : 0 < (1:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n:ℝ)+1)).trans (by norm_num)
  choose s q hrad hdom hsmall using fun n => noThree_disk_laws hn (ht n) (ht' n)
  have h₀ : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  have hr : Tendsto (fun n => 1-t n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h₀
  obtain ⟨μ,ν,hc,hnt,hLaw⟩ := noThree_compact_limit s q _ hr hrad hdom hsmall
  exact h μ ν hc hnt hLaw

/-- A uniform strict gap above one third for all sufficiently large sets with no three collinear. -/
theorem noThree_meanGap : NoThreeMeanGap :=
  noThree_meanGap_of_no_limit fun _ _ hc hnt hLaw => hLaw.impossible_of_compact_support hc hnt

end
end ErdosPinnedDistances
