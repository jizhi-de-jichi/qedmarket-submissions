import Conjectures.ErdosPinnedDistanceIncidenceCompactLaw
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Localization and its normalization on the original compactified weak limit. -/

namespace ErdosPinnedDistances
open Set MeasureTheory Topology Filter
open scoped ENNReal BoundedContinuousFunction
noncomputable section
open Classical

/-- Weight on the original compactified four-site law. -/
def compactQuadWeight (a : Plane) (R : ℝ) (q : Fin 4 → OnePoint Plane) :=
  compactCarrierWeight a R (1/100) carrierCut (q 0,q (0:Fin 3).succ)

theorem compactQuadWeight_continuous (a : Plane) {R : ℝ} (hR : 0 < R) :
    Continuous (compactQuadWeight a R) :=
  (continuous_compactCarrierWeight a hR (by norm_num : (0:ℝ) < 1/100) carrierCut_continuous
    carrierCut_nonneg carrierCut_le_one (fun _ h => carrierCut_zero h)).comp
    ((continuous_apply _).prodMk (continuous_apply _))

theorem compactQuadWeight_nonneg (a : Plane) (R : ℝ) (q : Fin 4 → OnePoint Plane) :
    0 ≤ compactQuadWeight a R q := by
  unfold compactQuadWeight
  cases q 0 <;> cases q (0:Fin 3).succ
  all_goals first | exact le_rfl | exact mul_nonneg (Real.exp_pos _).le (carrierCut_nonneg _)

def compactWeighted (ν : Measure (Fin 4 → OnePoint Plane)) (a : Plane) (R : ℝ) :=
  ν.withDensity (fun q => ENNReal.ofReal (compactQuadWeight a R q))

variable (μ : Measure (OnePoint Plane)) (ν : Measure (Fin 4 → OnePoint Plane))
variable (circ : ∀ᵐ q ∂ν, q ∈ closure (compactCircleSites '' radialSiteSet))
variable (ind : ∀ (i : Fin 3) (s t : Set (OnePoint Plane)), MeasurableSet s → MeasurableSet t →
      ν.real {q | q 0 ∈ s ∧ q i.succ ∈ t} = μ.real s * μ.real t)

theorem map_finite_weighted (a : Plane) {R : ℝ} (hR : 0 < R) :
    ((finiteCarrierPinLaw μ ν circ ind).weighted a R).map compactCircleSites = compactWeighted ν a R := by
  let L := finiteCarrierPinLaw μ ν circ ind
  let f := compactCircleSites_openEmbedding.measurableEmbedding
  let F := fun q => ENNReal.ofReal (compactQuadWeight a R q)
  have hF : Measurable F := (compactQuadWeight_continuous a hR).measurable.ennreal_ofReal
  have support : ∀ᵐ q ∂ν.withDensity F, q ∈ range compactCircleSites := by
    rw [ae_withDensity_iff hF]
    filter_upwards [circ] with q hq
    intro hw
    cases h0 : q 0 with
    | infty =>
      simp [F,compactQuadWeight,h0,compactCarrierWeight] at hw
    | coe x =>
      cases h1 : q (0:Fin 3).succ with
      | infty =>
        change q 1 = OnePoint.infty at h1
        simp [F,compactQuadWeight,h0,h1,compactCarrierWeight] at hw
      | coe y =>
        obtain ⟨p,_,hp⟩ := all_finite_of_finite_pin_base hq h0 h1
        exact ⟨p,hp⟩
  have map : (L.weighted a R).map compactCircleSites = ((ν.comap compactCircleSites).map compactCircleSites).withDensity F := by
    ext s hs
    rw [f.map_apply,CarrierPinLaw.weighted,withDensity_apply _ (f.measurable hs),
      withDensity_apply _ hs,setLIntegral_map hs hF f.measurable]
    rfl
  rw [f.map_comap,← restrict_withDensity f.measurableSet_range,Measure.restrict_eq_self_of_ae_mem support] at map
  exact map

include circ ind

/-- Four-coordinate localization on the compactified law as it occurs in weak convergence.
A coordinate at infinity belongs to the exceptional event automatically. -/
theorem compact_weighted_localization [IsFiniteMeasure μ] [IsFiniteMeasure ν] {H : Set Plane}
    (hH : MeasurableSet H) (hmass : μ (OnePoint.some '' H) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ H, ∃ R, recordScale (μ.comap OnePoint.some) a R ∧
      0 < (compactWeighted ν a R).real univ ∧
      (compactWeighted ν a R).real {q | ∃ i, q i ∉ OnePoint.some '' H} ≤
        ε*(compactWeighted ν a R).real univ := by
  let L := finiteCarrierPinLaw μ ν circ ind
  let f := compactCircleSites_openEmbedding.measurableEmbedding
  have mh : (μ.comap OnePoint.some) H ≠ 0 := by
    rwa [OnePoint.isOpenEmbedding_coe.measurableEmbedding.comap_apply]
  obtain ⟨a,ha,R,record,pos,miss⟩ := L.localize_on hH mh hε
  have map := map_finite_weighted μ ν circ ind a record.1
  have univMass : (compactWeighted ν a R).real univ = (L.weighted a R).real univ := by
    rw [← map,Measure.real,f.map_apply,preimage_univ]
    rfl
  refine ⟨a,ha,R,record,univMass.symm ▸ pos,?_⟩
  rw [univMass,← map,Measure.real,f.map_apply]
  have eq : compactCircleSites ⁻¹' {q : Fin 4 → OnePoint Plane | ∃ i, q i ∉ OnePoint.some '' H} = L.outside H := by
    ext p
    change (∃ i, OnePoint.some (p i) ∉ OnePoint.some '' H) ↔ (p 0 ∉ H ∨ ∃ i : Fin 3, p i.succ ∉ H)
    simp only [OnePoint.coe_injective.mem_set_image]
    exact Fin.exists_fin_succ
  rw [eq]
  exact miss

omit circ ind

theorem compactWeighted_mass_integral (ν : Measure (Fin 4 → OnePoint Plane)) (a : Plane) {R : ℝ}
    (hR : 0 < R) :
    (compactWeighted ν a R).real univ = ∫ q, compactQuadWeight a R q ∂ν := by
  rw [compactWeighted,Measure.real,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (compactQuadWeight_nonneg a R))
      (compactQuadWeight_continuous a hR).measurable.aestronglyMeasurable]

/-- At fixed center and scale the finite normalizing masses tend to the limit mass. -/
theorem tendsto_compactWeighted_mass {l : Filter ℕ}
    {νn : ℕ → ProbabilityMeasure (Fin 4 → OnePoint Plane)}
    {ν₀ : ProbabilityMeasure (Fin 4 → OnePoint Plane)} (conv : Tendsto νn l (𝓝 ν₀))
    (a : Plane) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n => (compactWeighted (νn n) a R).real univ) l
      (𝓝 ((compactWeighted ν₀ a R).real univ)) := by
  simp only [compactWeighted_mass_integral _ _ hR]
  let F : (Fin 4 → OnePoint Plane) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨compactQuadWeight a R,compactQuadWeight_continuous a hR⟩
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp conv F

end
end ErdosPinnedDistances
