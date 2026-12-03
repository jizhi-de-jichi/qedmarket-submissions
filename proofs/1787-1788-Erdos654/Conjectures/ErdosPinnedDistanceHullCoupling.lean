import Conjectures.ErdosPinnedDistanceHullRootRanks
import Mathlib.MeasureTheory.Measure.Tight

/-! Weakly convergent site attributes give a limiting joint law of independent site
pairs and their common, unaltered direction label. -/

namespace ErdosPinnedDistances.HullSampling
open MeasureTheory Filter Set Finset
open scoped Topology ENNReal
noncomputable section
open Classical

private theorem empirical_prod_pair {A X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (P : Finset A) (hp : P.Nonempty) (g : A → X) :
    (empirical P hp g).prod (empirical P hp g) =
    empirical (P ×ˢ P) (hp.product hp) (fun z => (g z.1,g z.2)) := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  change (∫ z, f z ∂(empirical P hp g : Measure X).prod (empirical P hp g : Measure X)) = _
  rw [empirical_prod_integral,empirical_integral,sum_product,card_product,Nat.cast_mul,pow_two]

private theorem tight_range {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {p : ℕ → ProbabilityMeasure X} {q : ProbabilityMeasure X}
    (h : Tendsto p atTop (𝓝 q)) : IsTightMeasureSet (Set.range fun n => (p n : Measure X)) := by
  have H := isTightMeasureSet_of_isCompact_closure (S := insert q (Set.range p))
    (by rw [h.isCompact_insert_range.isClosed.closure_eq]; exact h.isCompact_insert_range)
  apply H.subset
  rintro _ ⟨n,rfl⟩
  exact ⟨p n,Or.inr ⟨n,rfl⟩,rfl⟩

def pairAttributeLaw {X : Type*} [MeasurableSpace X] (Q : Finset Plane) (hq : Q.Nonempty) (g : Plane → X) :
    ProbabilityMeasure ((X × X) × DirectionDisk) :=
  empirical (Q ×ˢ Q) (hq.product hq) (fun z => ((g z.1,g z.2),siteDirection z.1 z.2))

theorem pairAttributeLaw_fst {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (Q : Finset Plane) (hq : Q.Nonempty) (g : Plane → X) :
    (pairAttributeLaw Q hq g).map measurable_fst.aemeasurable = (empirical Q hq g).prod (empirical Q hq g) :=
  (empirical_map_eq _ _ _ measurable_fst).trans (empirical_prod_pair Q hq g).symm

theorem pairAttributeLaw_snd {X : Type*} [MeasurableSpace X] (Q : Finset Plane) (hq : Q.Nonempty) (g : Plane → X) :
    (pairAttributeLaw Q hq g).map measurable_snd.aemeasurable = directionLaw Q hq := empirical_map_eq _ _ _ measurable_snd

theorem exists_pair_attribute_coupling {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (Q : ℕ → Finset Plane) (hq : ∀ n, (Q n).Nonempty) (g : ℕ → Plane → X)
    {μ : ProbabilityMeasure X} (hw : Tendsto (fun n => empirical (Q n) (hq n) (g n)) atTop (𝓝 μ)) :
    ∃ (κ : ProbabilityMeasure ((X × X) × DirectionDisk)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => pairAttributeLaw (Q (φ n)) (hq (φ n)) (g (φ n))) atTop (𝓝 κ) ∧
      κ.map measurable_fst.aemeasurable = μ.prod μ := by
  let c n := pairAttributeLaw (Q n) (hq n) (g n)
  have hf : Tendsto (fun n => (c n).map measurable_fst.aemeasurable) atTop (𝓝 (μ.prod μ)) := by
    simp only [c,pairAttributeLaw_fst]
    exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hw.prodMk_nhds hw)
  have h1 := tight_range hf
  let : CompactSpace DirectionDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hS : IsTightMeasureSet {((p : ProbabilityMeasure ((X × X) × DirectionDisk)) : Measure ((X × X) × DirectionDisk)) | p ∈ Set.range c} := by
    apply IsTightMeasureSet.prodMk
    · apply h1.subset
      rintro _ ⟨_,⟨_,⟨n,rfl⟩,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
      intro ε _
      exact ⟨univ,isCompact_univ,fun p _ => by simp⟩
  obtain ⟨κ,_,φ,hφ,H⟩ := (isCompact_closure_of_isTightMeasureSet hS).tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨κ,φ,hφ,H,?_⟩
  exact tendsto_nhds_unique ((ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp H)
    (hf.comp hφ.tendsto_atTop)

end
end ErdosPinnedDistances.HullSampling
