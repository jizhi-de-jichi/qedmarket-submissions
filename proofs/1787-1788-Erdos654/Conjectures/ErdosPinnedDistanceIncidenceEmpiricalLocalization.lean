import Conjectures.ErdosPinnedDistanceIncidenceCompactWeight
import Conjectures.ErdosPinnedDistanceWeakCounts
import Conjectures.ErdosPinnedDistanceWeakEmpirical
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Localization in an attached empirical limit, allowing extra variables such as ranks. -/

namespace ErdosPinnedDistances
open Set Finset MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
noncomputable section
open Classical

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- Points in a sample remain equidistant after every plane similarity. -/
theorem normalized_sample_radial {P : Finset Plane} {q : SamplePoint} (hq : q ∈ goodSamples P)
    (g : Plane → Plane) (scale : ℝ) (hd : ∀ x y, dist (g x) (g y) = scale*dist x y) :
    (fun i => g (sampleCoord q i)) ∈ radialSiteSet := by
  obtain ⟨h1,h2⟩ := (show GoodTriple P q.1 q.2.1 q.2.2.1 q.2.2.2 from (mem_filter.mp hq).2).equal_distances
  intro i
  rw [hd,hd]
  apply congrArg (scale*·)
  fin_cases i
  · rfl
  · exact h1
  · exact h2

/-- Portmanteau transfers support in the common-radius closure from a weakly
convergent sequence of attached uniform good-quadruple laws. -/
theorem attached_limit_circle_support [HasOuterApproxClosed Ω] [MeasurableSingletonClass Ω] {P : ℕ → Finset Plane}
    (hgn : ∀ n, (goodSamples (P n)).Nonempty) (attr : ℕ → SamplePoint → Ω)
    (spatial : C(Ω, Fin 4 → OnePoint Plane)) (g : ℕ → Plane → Plane) (scale : ℕ → ℝ)
    (hd : ∀ n x y, dist (g n x) (g n y) = scale n*dist x y)
    (coords : ∀ n q, q ∈ goodSamples (P n) → ∀ i, spatial (attr n q) i = OnePoint.some (g n (sampleCoord q i)))
    (ν : ProbabilityMeasure Ω)
    (sample : Tendsto (fun n => empirical (goodSamples (P n)) (hgn n) (attr n)) atTop (𝓝 ν)) :
    ∀ᵐ q ∂(ν : Measure Ω).map spatial, q ∈ closure (compactCircleSites '' radialSiteSet) := by
  let E := closure (compactCircleSites '' radialSiteSet)
  let B := spatial ⁻¹' E
  have closed : IsClosed B := isClosed_closure.preimage spatial.continuous
  have all (n) : ∀ᵐ ω ∂(empirical (goodSamples (P n)) (hgn n) (attr n) : Measure Ω), ω ∈ B := by
    apply empirical_ae
    intro q hq
    apply subset_closure
    exact ⟨fun i => g n (sampleCoord q i),normalized_sample_radial hq (g n) (scale n) (hd n),
      funext fun i => (coords n q hq i).symm⟩
  have hz (n) : (empirical (goodSamples (P n)) (hgn n) (attr n) : Measure Ω) Bᶜ = 0 := ae_iff.mp (all n)
  have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto sample closed.isOpen_compl
  change _ ≤ atTop.liminf (fun n => (empirical (goodSamples (P n)) (hgn n) (attr n) : Measure Ω) Bᶜ) at hp
  have hz' : (ν : Measure Ω) Bᶜ = 0 := by simpa [hz] using hp
  rw [ae_iff]
  change (ν : Measure Ω).map spatial Eᶜ = 0
  rw [Measure.map_apply spatial.continuous.measurable (show MeasurableSet Eᶜ from isClosed_closure.measurableSet.compl)]
  exact hz'

private theorem compact_mass_indicator (ν : Measure (Fin 4 → OnePoint Plane)) (a : Plane) {R : ℝ}
    (hR : 0 < R) {S : Set (Fin 4 → OnePoint Plane)} (hS : MeasurableSet S) :
    (compactWeighted ν a R).real S = ∫ q, S.indicator (compactQuadWeight a R) q ∂ν := by
  rw [integral_indicator hS,compactWeighted,Measure.real,withDensity_apply _ hS,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (compactQuadWeight_nonneg a R))
      (compactQuadWeight_continuous a hR).measurable.aestronglyMeasurable]

/-- In an attached limit, the spatial pin–base product marginals give a positive
normalizer and simultaneous four-site concentration as bounds on actual integrals. -/
theorem localize_attached_weights (spatial : C(Ω, Fin 4 → OnePoint Plane))
    (μ : ProbabilityMeasure (OnePoint Plane)) (ν : ProbabilityMeasure Ω)
    (circ : ∀ᵐ q ∂(ν : Measure Ω).map spatial, q ∈ closure (compactCircleSites '' radialSiteSet))
    (pairs : ∀ i : Fin 3, MeasurePreserving (fun z => (spatial z 0,spatial z i.succ))
      (ν : Measure Ω) ((μ : Measure (OnePoint Plane)).prod μ))
    {H : Set Plane} (hH : MeasurableSet H) (hmass : (μ : Measure (OnePoint Plane)) (OnePoint.some '' H) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ H, ∃ R, recordScale ((μ : Measure (OnePoint Plane)).comap OnePoint.some) a R ∧
      0 < ∫ z, compactQuadWeight a R (spatial z) ∂(ν : Measure Ω) ∧
      (∫ z, (if ∃ i, spatial z i ∉ OnePoint.some '' H then compactQuadWeight a R (spatial z) else 0) ∂(ν : Measure Ω)) ≤
        ε*∫ z, compactQuadWeight a R (spatial z) ∂(ν : Measure Ω) := by
  let η := (ν : Measure Ω).map spatial
  have ind (i : Fin 3) (s t : Set (OnePoint Plane)) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      η.real {q | q 0 ∈ s ∧ q i.succ ∈ t} = (μ : Measure (OnePoint Plane)).real s * (μ : Measure (OnePoint Plane)).real t := by
    have pres := (pairs i).measure_preimage (hs.prod ht).nullMeasurableSet
    rw [← measureReal_prod_prod]
    change ((ν : Measure Ω).map spatial _).toReal = _
    have meas : MeasurableSet {q : Fin 4 → OnePoint Plane | q 0 ∈ s ∧ q i.succ ∈ t} :=
      (hs.preimage (measurable_pi_apply 0)).inter (ht.preimage (measurable_pi_apply i.succ))
    rw [Measure.map_apply spatial.continuous.measurable meas]
    exact congrArg ENNReal.toReal pres
  obtain ⟨a,ha,R,record,pos,small⟩ := compact_weighted_localization (μ : Measure (OnePoint Plane)) η circ ind hH hmass hε
  let S : Set (Fin 4 → OnePoint Plane) := {q | ∃ i, q i ∉ OnePoint.some '' H}
  have hS : MeasurableSet S := by
    dsimp only [S]
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun i => (OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image' hH).compl.preimage (measurable_pi_apply i)
  have norm : (compactWeighted η a R).real univ = ∫ z, compactQuadWeight a R (spatial z) ∂(ν:Measure Ω) := by
    dsimp only [η]
    rw [compactWeighted_mass_integral _ _ record.1,integral_map spatial.continuous.measurable.aemeasurable
      (compactQuadWeight_continuous a record.1).measurable.aestronglyMeasurable]
  refine ⟨a,ha,R,record,norm ▸ pos,?_⟩
  change (compactWeighted η a R).real S ≤ _ at small
  rw [norm,compact_mass_indicator _ _ record.1 hS] at small
  dsimp only [η] at small
  rw [integral_map spatial.continuous.measurable.aemeasurable
    (((compactQuadWeight_continuous a record.1).measurable.indicator hS).aestronglyMeasurable)] at small
  simpa only [S,Set.indicator_apply,Set.mem_ofPred_eq] using small

end
end ErdosPinnedDistances
