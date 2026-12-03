import Conjectures.ErdosPinnedDistanceHullOrder

/-! Diffuse marks in a limiting rank chain force a compact spatial graph piece. -/

namespace ErdosPinnedDistances.HullSampling
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
open Classical

private theorem strict_rank_on_pairs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {U : Ω → ℝ} (hm : Measurable U) {a p : ℝ} (h : μ.map U = uniformRankInterval a p) :
    ∀ᵐ q ∂μ.prod μ, U q.1 ≠ U q.2 := by
  apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp measurable_snd)).compl)).mpr
  exact ae_of_all _ fun x => by
    apply ae_iff.mpr
    have ht : μ (U ⁻¹' {U x}) = 0 := by
      rw [← Measure.map_apply hm (measurableSet_singleton _),h,uniformRankInterval,Measure.smul_apply]
      simp
    convert ht using 2
    ext y
    simp [eq_comm]

private theorem comparable_spatial {e : Plane ≃ₗᵢ[ℝ] Plane} {i : Fin 8} {q : RankedSite × RankedSite}
    (H : q ∈ rankAgreement e i) (h : (q.1.2,q.2.2) ∈ squareComparable)
    (hne : ∀ j, rankCoord j q.1.2 ≠ rankCoord j q.2.2) : sectorComparable e.toLinearEquiv i q.1.1 q.2.1 := by
  have step (j : Fin 2) :
      (rankCoord j q.1.2 ≤ rankCoord j q.2.2 → axisCoord e.toLinearEquiv i j q.1.1 ≤ axisCoord e.toLinearEquiv i j q.2.1) ∧
      (rankCoord j q.2.2 ≤ rankCoord j q.1.2 → axisCoord e.toLinearEquiv i j q.2.1 ≤ axisCoord e.toLinearEquiv i j q.1.1) := by
    rcases H j with h | h
    · exact ⟨fun _ => h.1,fun t => ((hne j) (le_antisymm h.2 t)).elim⟩
    · exact ⟨fun t => ((hne j) (le_antisymm t h.2)).elim,fun _ => h.1⟩
  rcases h with h | h
  · exact Or.inl ⟨(step 0).1 h.1,(step 1).1 h.2⟩
  · exact Or.inr ⟨(step 0).2 h.1,(step 1).2 h.2⟩

def markedSpatial (μ : Measure RankedSite) (C : Set RankSquare) : Measure Plane :=
  (μ.restrict (Prod.snd ⁻¹' C)).map Prod.fst

theorem positive_marked_graph (μ : Measure RankedSite) [IsFiniteMeasure μ] (C : Set RankSquare)
    (hC : MeasurableSet C) (hchain : ∀ x ∈ C, ∀ y ∈ C, (x,y) ∈ squareComparable)
    (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) (hord : rankAgreement e i ∈ ae (μ.prod μ))
    {a : Fin 2 → ℝ} {p : ℝ} (hunif : ∀ j, μ.map (fun z => rankCoord j z.2) = uniformRankInterval (a j) p)
    (hd : 0 < markedSpatial μ C {x | (μ.map Prod.fst) {x}=0}) :
    ∃ H : Set Plane, IsCompact H ∧ 0 < (μ.map Prod.fst) H ∧ (∀ x ∈ H, (μ.map Prod.fst) {x}=0) ∧
      HorizontalChain ((graphFrame e i).toIsometryEquiv '' H) := by
  let E : Set RankedSite := Prod.snd ⁻¹' C
  have hE : MeasurableSet E := measurable_snd hC
  have hS : ∀ᵐ q ∂μ.prod μ, ∀ j, rankCoord j q.1.2 ≠ rankCoord j q.2.2 :=
    Filter.eventually_all.mpr fun j => strict_rank_on_pairs μ ((continuous_rankCoord j).measurable.comp measurable_snd) (hunif j)
  let : IsFiniteMeasure (markedSpatial μ C) := by
    unfold markedSpatial
    infer_instance
  apply positive_compact_graph (σ := markedSpatial μ C) (ν := μ.map Prod.fst)
    (Measure.map_mono Measure.restrict_le_self measurable_fst) e i _ hd
  unfold markedSpatial
  rw [Measure.map_prod_map _ _ measurable_fst measurable_fst,Measure.prod_restrict]
  apply (ae_map_iff (measurable_fst.prodMap measurable_fst).aemeasurable (sectorComparable_closed e i).measurableSet).mpr
  have hh : ∀ᵐ q ∂μ.prod μ, q ∈ rankAgreement e i := hord
  filter_upwards [ae_restrict_mem (hE.prod hE),hh.filter_mono ae_restrict_le,hS.filter_mono ae_restrict_le] with q hq hrel hneq
  exact comparable_spatial hrel (hchain _ hq.1 _ hq.2) hneq

end
end ErdosPinnedDistances.HullSampling
