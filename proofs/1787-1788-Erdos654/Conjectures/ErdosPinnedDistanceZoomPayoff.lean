import Conjectures.ErdosPinnedDistanceZoom
import Conjectures.ErdosPinnedDistanceChainPayoff
import Conjectures.ErdosPinnedDistanceHullMarkedGraph
import Mathlib.Probability.ConditionalProbability

/-! A positive chain payoff selects one spatial atom and passes to its child rank law. -/

namespace ErdosPinnedDistances
open HullSampling Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
open Classical

private theorem markedSpatial_univ (μ : Measure RankedSite) {C : Set RankSquare} (hC : MeasurableSet C) :
    markedSpatial μ C univ = μ.map Prod.snd C := by
  rw [markedSpatial,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,Measure.map_apply measurable_snd hC]

/-- With the diffuse marked mass excluded, one atom retains a strict payoff and has
positive mass in the actual parent joint spatial fiber. -/
theorem exists_payoff_spatial_atom (μ : Measure RankedSite) [IsFiniteMeasure μ]
    {C U : Set RankSquare} (hC : IsClosed C) (hU : IsOpen U)
    (pay : chainPayoff (μ.map Prod.snd) C U)
    (diffuse : markedSpatial μ C {x | (μ.map Prod.fst) {x}=0} = 0) :
    ∃ z : Plane, 0 < μ.real {p | p.1=z} ∧
      20000 * markedSpatial μ (U \ C) {z} < markedSpatial μ C {z} := by
  let κ := μ.map Prod.fst
  let A := {z : Plane | 0 < κ {z}}
  have count : A.Countable := by
    simpa only [A,id_eq,ofPred_eq_eq_singleton] using
      (Measure.countable_meas_level_set_pos (μ := κ) (g := id) measurable_id)
  have ae : ∀ᵐ x ∂markedSpatial μ C, x ∈ A := by
    rw [ae_iff]
    simpa only [A,mem_ofPred_eq,not_lt,nonpos_iff_eq_zero,κ] using diffuse
  have full : markedSpatial μ C A = markedSpatial μ C univ := by
    apply measure_congr
    filter_upwards [ae] with x hx
    exact propext (iff_true_intro hx)
  have h : 20000*markedSpatial μ (U \ C) univ < markedSpatial μ C univ := by
    rw [markedSpatial_univ μ (hU.measurableSet.diff hC.measurableSet),markedSpatial_univ μ hC.measurableSet]
    exact pay
  obtain ⟨z,hz,keep⟩ := positive_atom_of_payoff _ _ count full h
  change 0 < μ.map Prod.fst {z} at hz
  rw [Measure.map_apply measurable_fst (measurableSet_singleton z)] at hz
  exact ⟨z,ENNReal.toReal_pos hz.ne' (measure_ne_top _ _),keep⟩

/-- For a positive atom the normalized empirical attribute limit equals the
second-coordinate pushforward of the conditional parent measure. -/
theorem zoom_attribute_eq_cond {A : Type*} [MeasurableSpace A] (μ : Measure (Plane × A))
    [IsFiniteMeasure μ] (η : Measure A) (z : Plane) (atom : μ {p | p.1=z} ≠ 0)
    (weighted : (μ {p | p.1=z}) • η = (μ.restrict {p | p.1=z}).map Prod.snd) :
    η = (ProbabilityTheory.cond μ {p | p.1=z}).map Prod.snd := by
  rw [ProbabilityTheory.cond,Measure.map_smul,← weighted,smul_smul,
    ENNReal.inv_mul_cancel atom (measure_ne_top _ _),one_smul]

private theorem markedSpatial_singleton (μ : Measure RankedSite) (z : Plane) {D : Set RankSquare} (hD : MeasurableSet D) :
    markedSpatial μ D {z} = (μ.restrict {p | p.1=z}).map Prod.snd D := by
  rw [markedSpatial,Measure.map_apply measurable_fst (measurableSet_singleton z),
    Measure.restrict_apply (measurable_fst (measurableSet_singleton z)),Measure.map_apply measurable_snd hD,
    Measure.restrict_apply (measurable_snd hD),inter_comm]
  rfl

/-- The same fixed neighborhood and penalty apply to the selected child's rank law. -/
theorem zoom_chainPayoff (μ : Measure RankedSite) (η : Measure RankSquare) (z : Plane)
    {C U : Set RankSquare} (hC : IsClosed C) (hU : IsOpen U)
    (keep : 20000 * markedSpatial μ (U \ C) {z} < markedSpatial μ C {z})
    (weighted : (μ {p | p.1=z}) • η = (μ.restrict {p | p.1=z}).map Prod.snd) :
    chainPayoff η C U := by
  rw [markedSpatial_singleton μ z (hU.measurableSet.diff hC.measurableSet),
    markedSpatial_singleton μ z hC.measurableSet,← weighted,Measure.smul_apply,Measure.smul_apply] at keep
  change 20000*(μ {p | p.1=z}*η (U \ C)) < μ {p | p.1=z}*η C at keep
  by_contra h
  have weak : η C ≤ 20000*η (U \ C) := le_of_not_gt h
  exact keep.not_ge ((mul_le_mul_right weak _).trans_eq (by ac_rfl))

end
end ErdosPinnedDistances
