import Conjectures.ErdosPinnedDistanceDescentIntervals
import Conjectures.ErdosPinnedDistanceZoomPayoff
import Conjectures.ErdosPinnedDistanceHullAtomicMarks

/-! Choose a spatial atom preserving the strict payoff and construct the next raw-site node. -/

namespace ErdosPinnedDistances
open HullSampling Finset Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
open Classical

theorem ChainNode.smaller {G : ℕ → Finset Plane} {hne : ∀ n, (G n).Nonempty}
    (root : MarkedRoot G hne) {U : Set RankSquare} (hU : IsOpen U) (s : ChainNode root U) :
    ∃ t : ChainNode root U, t.width ≤ nodeCap*s.width := by
  have hq (n : ℕ) : (s.sites n).Nonempty := Finset.card_pos.mp (by have := s.two n; omega)
  let A n := root.labels (s.index n)
  obtain ⟨o,d,φ,μ,hd,hφ,weak,rank,cap⟩ := normalize_node_compact s.near s.two hq A s.ranks s.rankLimit
  let P k := root.sites (s.index (φ k))
  let Q k := s.sites (φ k)
  let O k := o (φ k)
  let D k := d (φ k)
  let g k := root.labels (s.index (φ k))
  have hQ (k : ℕ) : (Q k).Nonempty := hq (φ k)
  have near : NearExtremal Q := s.near.subsequence hφ.tendsto_atTop
  have hmap : (μ : Measure RankedSite).map Prod.snd = (s.ranks : Measure RankSquare) :=
    congrArg (fun p : ProbabilityMeasure RankSquare => (p : Measure RankSquare)) rank
  have hunif (j : Fin 2) : (μ : Measure RankedSite).map (fun z => rankCoord j z.2) =
      uniformRankInterval (s.start j) s.width := by
    rw [← s.uniform j,← hmap,Measure.map_map (continuous_rankCoord j).measurable measurable_snd]
    rfl
  have diffuse := node_marks_are_atomic P Q hQ (fun k => s.subset (φ k)) near root.frame root.sector
    (fun k => root.generic (root.subseq (s.index (φ k)))) O D (fun k => hd (φ k)) μ weak
    root.chain root.closed_chain.measurableSet root.comparable hunif
  have pay : chainPayoff ((μ : Measure RankedSite).map Prod.snd) root.chain U := hmap ▸ s.payoff
  obtain ⟨z,atom,keep⟩ := exists_payoff_spatial_atom (μ : Measure RankedSite) root.closed_chain hU pay diffuse
  let m := (μ : Measure RankedSite).real {p | p.1=z}
  have hm : 0 < m := atom
  have hmcap : m ≤ nodeCap := by
    have ht := cap z
    change ((((μ : Measure RankedSite).map Prod.fst) {z}).toReal) ≤ _ at ht
    rw [Measure.map_apply measurable_fst (measurableSet_singleton z)] at ht
    exact ht
  obtain ⟨ψ,r,η,hψ,_,_,sub,two,nearChild,ratio,childne,childweak,weighted⟩ :=
    zoom_positive_atom near hQ O D (fun k => hd (φ k)) g μ weak z atom
  let T k := zoomSites (Q (ψ k)) (O (ψ k)) (D (ψ k)) z (r k)
  have atom0 : (μ : Measure RankedSite) {p | p.1=z} ≠ 0 := by
    intro he
    exact hm.ne' (by simp [m,measureReal_def,he])
  obtain ⟨b,uniform⟩ := s.child_intervals root φ hφ O D (fun k => hd (φ k)) μ hQ weak rank z atom η
    (zoom_attribute_eq_cond _ _ z atom0 weighted)
  have dens := ratio.mul (s.density.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop))
  have density : Tendsto (fun k => ((T k).card:ℝ)/(root.sites (s.index (φ (ψ k)))).card)
      atTop (𝓝 (s.width*m)) := by
    rw [mul_comm]
    apply dens.congr
    intro k
    change ((T k).card:ℝ)/(Q (ψ k)).card * (((Q (ψ k)).card:ℝ)/(root.sites (s.index (φ (ψ k)))).card) = _
    have hn : ((Q (ψ k)).card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (hQ (ψ k))
    exact div_mul_div_cancel₀ hn
  let t : ChainNode root U := {
    index := fun k => s.index (φ (ψ k))
    increasing := s.increasing.comp (hφ.comp hψ)
    sites := T
    subset := fun k => (sub k).trans (s.subset _)
    two := two
    near := nearChild
    width := s.width*m
    pos := mul_pos s.pos hm
    density := density
    ranks := η
    rankLimit := childweak
    start := b
    uniform := uniform
    payoff := zoom_chainPayoff _ _ z root.closed_chain hU keep weighted }
  exact ⟨t,by change s.width*m ≤ _; nlinarith [mul_le_mul_of_nonneg_left hmcap s.pos.le]⟩

end
end ErdosPinnedDistances
