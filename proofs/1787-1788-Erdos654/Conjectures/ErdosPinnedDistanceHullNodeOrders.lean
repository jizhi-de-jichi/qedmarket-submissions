import Conjectures.ErdosPinnedDistanceHullOrder
import Conjectures.ErdosPinnedDistanceHullCoupling
import Conjectures.ErdosPinnedDistanceHullNodeFiber

/-! Raw positive-density subsets inherit the null boundary directions of the root. -/

namespace ErdosPinnedDistances.HullSampling
open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal Topology
noncomputable section
open Classical

private theorem empirical_mem_ae {Y A : Type*} [MeasurableSpace Y] (S : Finset A) (hs : S.Nonempty)
    (g : A → Y) {q : Y → Prop} (hq : MeasurableSet {v | q v}) (h : ∀ a ∈ S, q (g a)) :
    ∀ᵐ v ∂(empirical S hs g : Measure Y), q v := by
  change ∀ᵐ v ∂((S.card : ℝ≥0∞)⁻¹ • ∑ a ∈ S, Measure.dirac (g a)), q v
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  exact fun a ha => (ae_dirac_iff hq).mpr (h a ha)

theorem node_axis_fibers (P Q : ℕ → Finset Plane) (hp : ∀ n, (P n).Nonempty)
    (hq : ∀ n, (Q n).Nonempty) (hs : ∀ n, Q n ⊆ P n) {w : ℝ≥0} (hw : 0<w)
    (hc : Tendsto (fun n => ((Q n).card:ℝ≥0)/(P n).card) atTop (𝓝 w))
    (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) (hg : ∀ n, GenericSectorRanks (P n) e.toLinearEquiv i)
    (dir : ProbabilityMeasure DirectionDisk) (hdir : Tendsto (fun n => directionLaw (P n) (hp n)) atTop (𝓝 dir))
    (hnull : ∀ v ∈ ({(sectorNormals i).1,(sectorNormals i).2} : Finset _),
      ((dir : Measure DirectionDisk).map Subtype.val) (axisKernel e.toLinearEquiv v) = 0)
    (o : ℕ → Plane) (d : ℕ → ℝ) (hd : ∀ n, 0<d n) {μ : ProbabilityMeasure RankedSite}
    (hμ : Tendsto (fun n => empirical (Q n) (hq n) (nodeAttributes (P n) e i (hg n) (o n) (d n))) atTop (𝓝 μ)) :
    ∀ z : Plane, (μ : Measure RankedSite) {x | x.1=z} ≠ 0 → ∀ j : Fin 2,
      {x : RankedSite | x.1=z} =ᵐ[(μ : Measure RankedSite)] {x | axisCoord e.toLinearEquiv i j x.1 = axisCoord e.toLinearEquiv i j z} := by
  let g n := nodeAttributes (P n) e i (hg n) (o n) (d n)
  obtain ⟨κ,φ,hφ,H,Hfst⟩ := exists_pair_attribute_coupling Q hq g hμ
  let η := κ.map measurable_snd.aemeasurable
  have hη : Tendsto (fun n => directionLaw (Q (φ n)) (hq (φ n))) atTop (𝓝 η) := by
    have H' := (ProbabilityMeasure.continuous_map (continuous_snd (X := RankedSite × RankedSite) (Y := DirectionDisk))).continuousAt.tendsto.comp H
    exact H'.congr fun n => pairAttributeLaw_snd _ _ _
  have ha := node_direction_absolutelyContinuous (P ∘ φ) (Q ∘ φ) (fun n => hp (φ n)) (fun n => hq (φ n))
    (fun n => hs (φ n)) hw (hc.comp hφ.tendsto_atTop) hη (hdir.comp hφ.tendsto_atTop)
  have hZ : MeasurePreserving Prod.fst (κ : Measure ((RankedSite × RankedSite) × DirectionDisk)) ((μ : Measure RankedSite).prod (μ : Measure RankedSite)) :=
    ⟨measurable_fst,congrArg (fun ν : ProbabilityMeasure (RankedSite × RankedSite) => (ν : Measure (RankedSite × RankedSite))) Hfst⟩
  have hD : MeasurePreserving Prod.snd (κ : Measure ((RankedSite × RankedSite) × DirectionDisk)) (η : Measure DirectionDisk) := ⟨measurable_snd,rfl⟩
  have rel : ∀ᵐ k ∂(κ : Measure ((RankedSite × RankedSite) × DirectionDisk)), k.1.1.1-k.1.2.1 = dist k.1.1.1 k.1.2.1 • (k.2 : Plane) := by
    apply fixed_direction_limit (X := fun k : (RankedSite × RankedSite) × DirectionDisk => k.1.1.1) (Y := fun k : (RankedSite × RankedSite) × DirectionDisk => k.1.2.1)
      (D := fun k : (RankedSite × RankedSite) × DirectionDisk => (k.2:Plane)) (by fun_prop) (by fun_prop) (by fun_prop) H
    intro n
    apply empirical_mem_ae ((Q (φ n)) ×ˢ (Q (φ n))) ((hq (φ n)).product (hq (φ n)))
      (fun p => ((g (φ n) p.1,g (φ n) p.2),siteDirection p.1 p.2))
    · exact (fixed_direction_closed (X := fun k : (RankedSite × RankedSite) × DirectionDisk => k.1.1.1)
        (Y := fun k => k.1.2.1) (D := fun k => (k.2:Plane)) (by fun_prop) (by fun_prop) (by fun_prop)).measurableSet
    intro p _
    exact siteDirection_normalized p.1 p.2 (o (φ n)) (inv_pos.mpr (hd (φ n)))
  intro z hz j
  have act (v : ℝ × ℝ) (hv : v ∈ ({(sectorNormals i).1,(sectorNormals i).2} : Finset _)) :=
    node_projection_fiber (μ : Measure RankedSite) (κ : Measure ((RankedSite × RankedSite) × DirectionDisk)) hZ hD ha (X := Prod.fst) measurable_fst
      e v (hnull v hv) rel hz
  fin_cases j
  · exact act _ (by simp)
  · simpa [axisCoord,sectorRanks] using act (sectorNormals i).2 (by simp)

end
end ErdosPinnedDistances.HullSampling
