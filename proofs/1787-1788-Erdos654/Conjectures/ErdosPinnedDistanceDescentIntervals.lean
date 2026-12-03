import Conjectures.ErdosPinnedDistanceDescentNode
import Conjectures.ErdosPinnedDistanceHullNodeOrders

/-! Exact uniform intervals of the inherited rank law after zooming into a spatial atom. -/

namespace ErdosPinnedDistances
open HullSampling Finset Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
noncomputable section
open Classical

/-- A node's conditional rank law on a spatial atom has two uniform interval
marginals. Their common width equals the parent width times the relative atom mass. -/
theorem ChainNode.child_intervals {G : ℕ → Finset Plane} {hne : ∀ n, (G n).Nonempty}
    (root : MarkedRoot G hne) {U : Set RankSquare} (s : ChainNode root U)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (o : ℕ → Plane) (d : ℕ → ℝ) (hd : ∀ k, 0<d k)
    (μ : ProbabilityMeasure RankedSite) (hQ : ∀ k, (s.sites (φ k)).Nonempty)
    (weak : Tendsto (fun k => empirical (s.sites (φ k)) (hQ k)
      (fun x => (normalizeSite (o k) (d k) x,root.labels (s.index (φ k)) x))) atTop (𝓝 μ))
    (rank : μ.map measurable_snd.aemeasurable = s.ranks) (z : Plane) (atom : 0 < (μ:Measure RankedSite).real {p | p.1=z})
    (η : ProbabilityMeasure RankSquare)
    (conditional : (η:Measure RankSquare) = (cond (μ:Measure RankedSite) {p | p.1=z}).map Prod.snd) :
    ∃ b : Fin 2 → ℝ, ∀ j, (η:Measure RankSquare).map (rankCoord j) =
      uniformRankInterval (b j) (s.width * (μ:Measure RankedSite).real {p | p.1=z}) := by
  let J k := s.index (φ k)
  let P k := root.sites (J k)
  let Q k := s.sites (φ k)
  let e := root.frame
  let i := root.sector
  let hg (k : ℕ) := root.generic (root.subseq (J k))
  let w : ℝ≥0 := ⟨s.width,s.pos.le⟩
  have hp (k : ℕ) : (P k).Nonempty := hne _
  have hs (k : ℕ) : Q k ⊆ P k := s.subset (φ k)
  have hw : Tendsto (fun k => ((Q k).card:ℝ≥0)/(P k).card) atTop (𝓝 w) := by
    apply NNReal.tendsto_coe.mp
    simp only [NNReal.coe_div,NNReal.coe_natCast]
    exact s.density.comp hφ.tendsto_atTop
  have wt : Tendsto J atTop atTop := s.increasing.tendsto_atTop.comp hφ.tendsto_atTop
  have he : (μ:Measure RankedSite) {p | p.1=z} ≠ 0 := by
    intro h; change 0 < ((μ:Measure RankedSite) {p | p.1=z}).toReal at atom; simp [h] at atom
  have fib := node_axis_fibers P Q hp hQ hs (w := w) (by exact s.pos) hw e i hg root.directions
    (root.direction_limit.comp wt) root.directions_null o d hd weak z he
  have order := node_rank_agreement P Q hQ hs e i hg o d hd weak
  let F (j : Fin 2) (x : RankedSite) := rankCoord j x.2
  let V (j : Fin 2) (x : RankedSite) := axisCoord e.toLinearEquiv i j x.1
  have u (j : Fin 2) : (μ:Measure RankedSite).map (F j) = uniformRankInterval (s.start j) s.width := by
    have eq : ((μ:Measure RankedSite).map Prod.snd).map (rankCoord j) =
        (μ:Measure RankedSite).map (F j) := Measure.map_map (continuous_rankCoord j).measurable measurable_snd
    rw [← eq]
    change (μ.map measurable_snd.aemeasurable:Measure RankSquare).map (rankCoord j) = _
    rw [rank]; exact s.uniform j
  have ordering (j : Fin 2) : ∀ᵐ q ∂(μ:Measure RankedSite).prod μ,
      (V j q.1 < V j q.2 → F j q.1 ≤ F j q.2) ∧ (V j q.2 < V j q.1 → F j q.2 ≤ F j q.1) := by
    filter_upwards [order] with q hq
    rcases hq j with h|h
    · exact ⟨fun _ => h.2,fun hv => (not_lt_of_ge h.1 hv).elim⟩
    · exact ⟨fun hv => (not_lt_of_ge h.1 hv).elim,fun _ => h.2⟩
  obtain ⟨b,hb⟩ := uniform_rank_box_on_atom (μ:Measure RankedSite) F V
    (fun j => (continuous_rankCoord j).measurable.comp measurable_snd)
    (fun j => (continuous_axisCoord e i j).measurable.comp measurable_fst) s.start s.pos u ordering
    (fun j => axisCoord e.toLinearEquiv i j z) fib atom
  refine ⟨b,?_⟩; intro j
  rw [conditional,Measure.map_map (continuous_rankCoord j).measurable measurable_snd]
  exact (hb j).2

end
end ErdosPinnedDistances
