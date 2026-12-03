import Conjectures.ErdosPinnedDistanceDescentEnd
import Conjectures.ErdosPinnedDistanceDescentNode

/-! A descending node with a positive chain payoff has width at least the
separating radius of the fixed neighborhood. -/

namespace ErdosPinnedDistances
open HullSampling Finset Set Filter MeasureTheory Metric
noncomputable section

theorem ChainNode.width_lower {G : ℕ → Finset Plane} {hne : ∀ n, (G n).Nonempty} (root : MarkedRoot G hne)
    {U : Set RankSquare} {r : ℝ} (hU : thickening r root.chain ⊆ U) (s : ChainNode root U) : r ≤ s.width := by
  by_contra! short
  exact impossible_short_node s.near (fun n => Finset.card_pos.mp (by have := s.two n; omega)) s.subset
    root.frame root.sector (fun n => root.generic (root.subseq (s.index n))) s.ranks s.rankLimit s.start s.uniform
    root.closed_chain root.comparable hU s.payoff short


end
end ErdosPinnedDistances
