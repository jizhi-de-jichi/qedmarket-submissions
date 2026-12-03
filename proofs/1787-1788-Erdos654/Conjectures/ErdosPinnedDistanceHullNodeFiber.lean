import Conjectures.ErdosPinnedDistanceHullDirectionLaw

/-! A limiting coupling of spatial pairs and inherited directions has the exact
single-site projection fibers required by rank-interval conditioning. -/

namespace ErdosPinnedDistances.HullSampling
open MeasureTheory Filter Set
noncomputable section

/-- `Z` records the independent augmented labels. Their normalized
positions at this node are given by the measurable spatial map `X`. -/
theorem node_projection_fiber {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) [IsFiniteMeasure μ] (κ : Measure T) {Z : T → Ω × Ω}
    (hZ : MeasurePreserving Z κ (μ.prod μ)) {D : T → DirectionDisk} {η root : Measure DirectionDisk}
    (hD : MeasurePreserving D κ η) (habs : η ≪ root) {X : Ω → Plane} (hX : Measurable X)
    (e : Plane ≃ₗᵢ[ℝ] Plane) (n : ℝ × ℝ)
    (hnull : (root.map Subtype.val) (axisKernel e.toLinearEquiv n) = 0)
    (he : ∀ᵐ w ∂κ, X (Z w).1-X (Z w).2 = dist (X (Z w).1) (X (Z w).2) • (D w:Plane))
    {z : Plane} (hz : μ {w | X w = z} ≠ 0) :
    {w | X w = z} =ᵐ[μ] {w | project n (e (X w)) = project n (e z)} := by
  have hem : MeasurableEmbedding (Subtype.val : DirectionDisk → Plane) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet
  have hdir : κ.map (fun w => (D w : Plane)) ≪ root.map Subtype.val := by
    change κ.map (Subtype.val ∘ D) ≪ _
    rw [← Measure.map_map measurable_subtype_coe hD.measurable,hD.map_eq]
    exact hem.absolutelyContinuous_map habs
  have H := distinct_projected_pair κ (fun w => X (Z w).1) (fun w => X (Z w).2) _
    (measurable_subtype_coe.comp hD.measurable) _ hdir e n hnull he
  apply projection_fiber_at_atom μ hX (fun p => project n (e p)) _ hz
  rw [← hZ.map_eq]
  apply (ae_map_iff hZ.measurable.aemeasurable _).mpr H
  have hV : Measurable (fun p : Plane => project n (e p)) :=
    (measurable_const.mul ((PiLp.continuous_apply 2 _ 0).comp e.continuous).measurable).add
      (measurable_const.mul ((PiLp.continuous_apply 2 _ 1).comp e.continuous).measurable)
  have Hs : {q : Ω × Ω | X q.1 ≠ X q.2 → project n (e (X q.1)) ≠ project n (e (X q.2))} =
      {q | X q.1 = X q.2} ∪ {q | project n (e (X q.1)) = project n (e (X q.2))}ᶜ := by ext q; simp; tauto
  rw [Hs]
  exact (measurableSet_eq_fun (hX.comp measurable_fst) (hX.comp measurable_snd)).union
    (measurableSet_eq_fun ((hV.comp hX).comp measurable_fst) ((hV.comp hX).comp measurable_snd)).compl

end
end ErdosPinnedDistances.HullSampling
