import Conjectures.ErdosPinnedDistanceHullMarkedGraph
import Conjectures.ErdosPinnedDistanceCarrierTerminals

/-! For a near-extremal node, all marks are concentrated over spatial atoms. -/

namespace ErdosPinnedDistances.HullSampling
open MeasureTheory Set Finset Filter
open scoped ENNReal Topology
noncomputable section
open Classical

private theorem empirical_projection_limit {A X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] (Q : ℕ → Finset A) (hq : ∀ n, (Q n).Nonempty)
    (g : ℕ → A → X) (μ : ProbabilityMeasure X) (f : X → Y) (hf : Continuous f)
    (h : Tendsto (fun n => empirical (Q n) (hq n) (g n)) atTop (𝓝 μ)) :
    Tendsto (fun n => empirical (Q n) (hq n) (fun x => f (g n x))) atTop (𝓝 (μ.map hf.measurable.aemeasurable)) := by
  have H : Tendsto (fun n => (empirical (Q n) (hq n) (g n)).map hf.measurable.aemeasurable) atTop (𝓝 (μ.map hf.measurable.aemeasurable)) :=
    (ProbabilityMeasure.continuous_map hf).continuousAt.tendsto.comp h
  exact H.congr fun n => empirical_map_eq (Q n) (hq n) (g n) hf.measurable

private theorem compactify_graph {Q : ℕ → Finset Plane} (hq : ∀ n, (Q n).Nonempty)
    (near : NearExtremal Q) (g : ℕ → Plane → Plane) (l : ℕ → ℝ)
    (hg : ∀ n x y, dist (g n x) (g n y) = l n * dist x y) (ν : ProbabilityMeasure Plane)
    (hs' : Tendsto (fun n => empirical (Q n) (hq n) (g n)) atTop (𝓝 ν))
    {H : Set Plane} (hH : IsCompact H) (hn : ∀ x ∈ H, (ν : Measure Plane) {x}=0)
    (E : Plane ≃ᵢ Plane) (hgraph : HorizontalChain (E '' H)) : (ν : Measure Plane) H = 0 := by
  let θ := ν.map (f := OnePoint.some) OnePoint.continuous_coe.measurable.aemeasurable
  have hemb := (OnePoint.isOpenEmbedding_coe (X := Plane)).measurableEmbedding
  have ht : Tendsto (fun n => empirical (Q n) (hq n) (fun x => OnePoint.some (g n x))) atTop (𝓝 θ) :=
    ((ProbabilityMeasure.continuous_map OnePoint.continuous_coe).continuousAt.tendsto.comp hs').congr
      (fun n => empirical_map_eq (Q n) (hq n) (g n) hemb.measurable)
  have happ (B : Set Plane) : (θ : Measure (OnePoint Plane)) (OnePoint.some '' B) = (ν : Measure Plane) B := by
    change ((ν : Measure Plane).map OnePoint.some) (OnePoint.some '' B) = _
    rw [hemb.map_apply,Set.preimage_image_eq _ hemb.injective]
  have hv (x : Plane) (hx : x ∈ H) : (θ : Measure (OnePoint Plane)) {OnePoint.some x} = 0 := by
    simpa only [Set.image_singleton] using (happ {x}).trans (hn x hx)
  exact (happ H).symm.trans (near.spatial_chain_zero hq g l hg θ ht hH hv E hgraph)

theorem node_marks_are_atomic (P Q : ℕ → Finset Plane) (hq : ∀ n, (Q n).Nonempty) (hs : ∀ n, Q n ⊆ P n)
    (near : NearExtremal Q) (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) (hg : ∀ n, GenericSectorRanks (P n) e.toLinearEquiv i)
    (o : ℕ → Plane) (d : ℕ → ℝ) (hd : ∀ n, 0<d n) (μ : ProbabilityMeasure RankedSite)
    (hw : Tendsto (fun n => empirical (Q n) (hq n) (nodeAttributes (P n) e i (hg n) (o n) (d n))) atTop (𝓝 μ))
    (C : Set RankSquare) (hC : MeasurableSet C) (hchain : ∀ x ∈ C, ∀ y ∈ C, (x,y) ∈ squareComparable)
    {a : Fin 2 → ℝ} {p : ℝ} (hunif : ∀ j, (μ : Measure RankedSite).map (fun z => rankCoord j z.2) = uniformRankInterval (a j) p) :
    markedSpatial (μ : Measure RankedSite) C {x | ((μ : Measure RankedSite).map Prod.fst) {x} = 0} = 0 := by
  by_contra hpos
  obtain ⟨H,hH,hm,hn,hgraph⟩ := positive_marked_graph (μ : Measure RankedSite) C hC hchain e i
    (node_rank_agreement P Q hq hs e i hg o d hd hw) hunif (pos_iff_ne_zero.mpr hpos)
  let ν := μ.map measurable_fst.aemeasurable
  let g n := normalizeSite (o n) (d n)
  have hs' : Tendsto (fun n => empirical (Q n) (hq n) (g n)) atTop (𝓝 ν) := empirical_projection_limit
    Q hq (fun n => nodeAttributes (P n) e i (hg n) (o n) (d n)) μ (Prod.fst : RankedSite → Plane)
    continuous_fst hw
  have hscl (n : ℕ) (x y : Plane) : dist (g n x) (g n y) = (d n)⁻¹ * dist x y :=
    (normalizeSite_dist _ (hd n) x y).trans (by ring)
  exact hm.ne' (compactify_graph hq near g _ hscl ν hs' hH hn (graphFrame e i).toIsometryEquiv hgraph)

end
end ErdosPinnedDistances.HullSampling
