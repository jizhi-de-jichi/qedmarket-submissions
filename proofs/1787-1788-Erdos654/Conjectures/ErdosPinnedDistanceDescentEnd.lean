import Conjectures.ErdosPinnedDistanceCarrierTerminals
import Conjectures.ErdosPinnedDistanceChainPayoff
import Conjectures.ErdosPinnedDistanceHullSpatialGraph
import Conjectures.ErdosPinnedDistanceHullOrder

/-! The final contradiction when a descending node has a sufficiently short rank box. -/

namespace ErdosPinnedDistances
open HullSampling Finset MeasureTheory Filter Metric Set
open scoped Topology ENNReal
noncomputable section
open Classical

private theorem interval_rank_null (ρ : ProbabilityMeasure RankSquare) (j : Fin 2)
    {a p : ℝ} (h : (ρ:Measure RankSquare).map (rankCoord j) = uniformRankInterval a p) (t : ℝ) :
    (ρ : Measure RankSquare) {x | rankCoord j x = t} = 0 := by
  have eq := congrArg (fun m : Measure ℝ => m {t}) h
  rw [Measure.map_apply (continuous_rankCoord j).measurable (measurableSet_singleton _)] at eq
  change (ρ:Measure RankSquare) ((rankCoord j) ⁻¹' {t}) = 0
  exact eq.trans (by simp [uniformRankInterval])

private theorem interval_rank_support (ρ : ProbabilityMeasure RankSquare) (j : Fin 2)
    {a p : ℝ} (h : (ρ:Measure RankSquare).map (rankCoord j) = uniformRankInterval a p) :
    ∀ᵐ x ∂(ρ:Measure RankSquare), rankCoord j x ∈ Icc a (a+p) := by
  have hm : MeasurePreserving (rankCoord j) (ρ:Measure RankSquare) (uniformRankInterval a p) :=
    ⟨(continuous_rankCoord j).measurable,h⟩
  apply hm.quasiMeasurePreserving.ae
  change Icc a (a+p) ∈ ae (uniformRankInterval a p)
  rw [mem_ae_iff,uniformRankInterval]
  simp [Measure.restrict_apply measurableSet_Icc.compl]

/-- Once the common width of a node's two uniform rank intervals falls below the
fixed separating radius, positive chain payoff contradicts the carrier obstruction. -/
theorem impossible_short_node {P G : ℕ → Finset Plane} (near : NearExtremal P)
    (hne : ∀ n, (P n).Nonempty) (sub : ∀ n, P n ⊆ G n)
    (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) (gen : ∀ n, GenericSectorRanks (G n) e.toLinearEquiv i)
    (ρ : ProbabilityMeasure RankSquare)
    (weak : Tendsto (fun n => empirical (P n) (hne n) (rankLabel (G n) e.toLinearEquiv i (gen n))) atTop (𝓝 ρ))
    (a : Fin 2 → ℝ) {p r : ℝ} (intervals : ∀ j, (ρ:Measure RankSquare).map (rankCoord j) = uniformRankInterval (a j) p)
    {C U : Set RankSquare} (hC : IsClosed C) (chain : ∀ x ∈ C, ∀ y ∈ C, (x,y) ∈ squareComparable)
    (hU : thickening r C ⊆ U) (payoff : chainPayoff ρ C U) (short : p < r) : False := by
  let B := {x : RankSquare | ∀ j, rankCoord j x ∈ Icc (a j) (a j+p)}
  have full : B ∈ ae (ρ:Measure RankSquare) := ae_all_iff.mpr fun j => interval_rank_support ρ j (intervals j)
  have diam (x : RankSquare) (hx : x ∈ B) (y : RankSquare) (hy : y ∈ B) : dist x y ≤ p := by
    have each j : |rankCoord j x-rankCoord j y| ≤ p := by
      have X := hx j
      have Y := hy j
      exact abs_le.mpr ⟨by linarith only [X.1,X.2,Y.1,Y.2],by linarith only [X.1,X.2,Y.1,Y.2]⟩
    rw [Prod.dist_eq,max_le_iff]
    exact ⟨each 0,each 1⟩
  have small := short_rank_box hU short diam ρ full payoff
  have hreal : (ρ:Measure RankSquare).real Cᶜ ≤ 1/10000 := by
    have val := ENNReal.toReal_mono (by finiteness) small
    simpa only [Measure.real,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] using val
  have coordzero₁ (t : ↥(Icc (0:ℝ) 1)) : (ρ:Measure RankSquare) {x | x.1=t}=0 := by
    have nul := interval_rank_null ρ 0 (intervals 0) t
    convert nul using 2
    ext x; exact Subtype.ext_iff
  have coordzero₂ (t : ↥(Icc (0:ℝ) 1)) : (ρ:Measure RankSquare) {x | x.2=t}=0 := by
    have nul := interval_rank_null ρ 1 (intervals 1) t
    convert nul using 2
    ext x; exact Subtype.ext_iff
  apply (near.rank_chain_complement hne _ ρ weak coordzero₁ coordzero₂
    (fun _ => (graphFrame e i).toIsometryEquiv) _ hC.measurableSet chain).not_ge hreal
  intro n x hx y hy eq
  have slope := sector_graph_slope e i ((rankLabel_comparable (gen n) (sub n hx) (sub n hy)).mp eq)
  change |graphFrame e i x 1-graphFrame e i y 1| ≤ |graphFrame e i x 0-graphFrame e i y 0|
  linarith only [slope,abs_nonneg (graphFrame e i x 1-graphFrame e i y 1)]


end
end ErdosPinnedDistances
