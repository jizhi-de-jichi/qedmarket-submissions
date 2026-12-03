import Conjectures.ErdosPinnedDistanceLimit
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Weak extraction on the fixed compact disk after deleting escaping sites and quadruples. -/

namespace ErdosPinnedDistances
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
open Classical

abbrev Disk := ↥(Metric.closedBall (0 : Plane) 3)
abbrev DiskQuad := Fin 4 → Disk

private theorem eq_probability_of_test_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [HasOuterApproxClosed X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  have leAll (f : X →ᵇ ℝ) : (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν := by
    have h' := h (f + BoundedContinuousFunction.const X ‖f‖) (fun x => by
      change 0 ≤ f x + ‖f‖
      linarith [(abs_le.mp (f.norm_coe_le_norm x)).1])
    change (∫ x, f x + ‖f‖ ∂μ) ≤ ∫ x, f x + ‖f‖ ∂ν at h'
    rw [integral_add (f.integrable μ) (integrable_const _),
      integral_add (f.integrable ν) (integrable_const _)] at h'
    simpa using h'
  intro f
  have hn := leAll (-f)
  change (∫ x, -(f x) ∂μ) ≤ ∫ x, -(f x) ∂ν at hn
  rw [integral_neg,integral_neg] at hn
  exact le_antisymm (leAll f) (neg_le_neg_iff.mp hn)

private def diskRelation : Set DiskQuad := {z |
  dist (z 0 : Plane) (z 1) = dist (z 0) (z 2) ∧ dist (z 0 : Plane) (z 1) = dist (z 0) (z 3)}

private theorem closed_diskRelation : IsClosed diskRelation := by
  apply IsClosed.inter <;> apply isClosed_eq <;> fun_prop

/-- Compactness, convergence of the product laws, and the positive-mass normalization
produce the exact limiting configuration in the general-position proof. -/
theorem noThree_compact_limit (s : ℕ → ProbabilityMeasure Disk)
    (q : ℕ → ProbabilityMeasure DiskQuad) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 1))
    (hrad : ∀ n, ∀ᵐ z ∂(q n : Measure DiskQuad),
      dist (z 0 : Plane) (z 1) = dist (z 0) (z 2) ∧ dist (z 0 : Plane) (z 1) = dist (z 0) (z 3))
    (hdom : ∀ n (i j : Fin 4), i ≠ j → ∀ f : (Disk × Disk) →ᵇ ℝ, (∀ z, 0 ≤ f z) →
      r n * (∫ z, f (z i,z j) ∂(q n : Measure DiskQuad)) ≤
        ∫ z, f z ∂((s n : Measure Disk).prod (s n : Measure Disk)))
    (hsmall : ∀ n (x : Plane), (s n : Measure Disk) {z | dist (z : Plane) x < 1/2} ≤
      (3/4 : ℝ≥0∞)) :
    ∃ (μ : ProbabilityMeasure (Fin 4 → Plane)) (ν : ProbabilityMeasure Plane),
      IsCompact (ν : Measure Plane).support ∧ (ν : Measure Plane).support.Nontrivial ∧
      LimitLaw (μ : Measure (Fin 4 → Plane)) (ν : Measure Plane) (fun i ω => ω i) := by
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨⟨s₀,q₀⟩,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq (fun n => (s n,q n))
  have hs : Tendsto (s ∘ φ) atTop (𝓝 s₀) := continuous_fst.continuousAt.tendsto.comp hlim
  have hq : Tendsto (q ∘ φ) atTop (𝓝 q₀) := continuous_snd.continuousAt.tendsto.comp hlim
  have hprod : Tendsto (fun n => (s (φ n)).prod (s (φ n))) atTop (𝓝 (s₀.prod s₀)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hs.prodMk_nhds hs)
  have pair (i j : Fin 4) (hij : i ≠ j) : MeasurePreserving (fun z : DiskQuad => (z i,z j))
      (q₀ : Measure DiskQuad) ((s₀ : Measure Disk).prod (s₀ : Measure Disk)) := by
    let pairMap : C(DiskQuad,Disk × Disk) := ⟨fun z => (z i,z j),by fun_prop⟩
    refine ⟨pairMap.continuous.measurable,?_⟩
    letI : IsProbabilityMeasure (Measure.map pairMap (q₀ : Measure DiskQuad)) :=
      Measure.isProbabilityMeasure_map pairMap.continuous.measurable.aemeasurable
    apply eq_probability_of_test_le
    intro f hf
    change (∫ z, f z ∂Measure.map pairMap (q₀ : Measure DiskQuad)) ≤ _
    rw [MeasureTheory.integral_map pairMap.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    have hfq := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hq (f.compContinuous pairMap)
    have hfs := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprod f
    have hl := le_of_tendsto_of_tendsto' ((hr.comp hφ.tendsto_atTop).mul hfq) hfs
      (fun n => hdom (φ n) i j hij f hf)
    simpa [pairMap] using hl
  have qrad : diskRelation ∈ ae (q₀ : Measure DiskQuad) := by
    have h0 (n : ℕ) : (q (φ n) : Measure DiskQuad) diskRelationᶜ = 0 := hrad (φ n)
    have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hq closed_diskRelation.isOpen_compl
    change _ ≤ atTop.liminf (fun n => (q (φ n) : Measure DiskQuad) diskRelationᶜ) at hp
    change (q₀ : Measure DiskQuad) diskRelationᶜ = 0
    simpa [h0] using hp
  let lift (z : DiskQuad) (i : Fin 4) := (z i : Plane)
  have liftC : Continuous lift := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  let μ := q₀.map liftC.measurable.aemeasurable
  let ν := s₀.map (show AEMeasurable (Subtype.val : Disk → Plane) (s₀ : Measure Disk) from
    measurable_subtype_coe.aemeasurable)
  have emb : MeasurePreserving (Subtype.val : Disk → Plane) (s₀ : Measure Disk) (ν : Measure Plane) :=
    ⟨measurable_subtype_coe,rfl⟩
  have diskAE : Metric.closedBall (0 : Plane) 3 ∈ ae (ν : Measure Plane) := by
    apply (mem_ae_map_iff measurable_subtype_coe.aemeasurable Metric.isClosed_closedBall.measurableSet).mpr
    exact ae_of_all _ (fun z => z.property)
  refine ⟨μ,ν,(isCompact_closedBall (0 : Plane) 3).of_isClosed_subset
    Measure.isClosed_support ((ν : Measure Plane).support_subset_of_isClosed Metric.isClosed_closedBall diskAE),?_,?_⟩
  · by_contra! hn
    obtain ⟨x,hx⟩ := (ν : Measure Plane).nonempty_support (NeZero.ne _)
    let U := Metric.ball x (1/2)
    have hfull : U ∈ ae (ν : Measure Plane) := by
      filter_upwards [(ν : Measure Plane).support_mem_ae] with y hy
      have he : y = x := hn hy hx
      rw [he]; exact Metric.mem_ball_self (by norm_num)
    have h1 : (ν : Measure Plane) U = 1 := by
      rw [← measure_univ (μ := (ν : Measure Plane))]
      apply measure_congr
      filter_upwards [hfull] with x hx
      exact propext (iff_true_intro hx)
    have hop : IsOpen ((Subtype.val : Disk → Plane) ⁻¹' U) := Metric.isOpen_ball.preimage continuous_subtype_val
    have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hs hop
    have hlimSup : atTop.liminf (fun n => (s (φ n) : Measure Disk) (Subtype.val ⁻¹' U)) ≤ (3/4 : ℝ≥0∞) :=
      liminf_le_of_le (by isBoundedDefault) (fun b hb => by
        obtain ⟨n,hn⟩ := hb.exists
        exact hn.trans (hsmall (φ n) x))
    have hle := hp.trans hlimSup
    rw [emb.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet,h1] at hle
    have hreal := ENNReal.toReal_mono (by finiteness) hle
    norm_num [ENNReal.toReal_div] at hreal
  · constructor
    · intro i j hij
      have he := (emb.prod emb).comp (pair i j hij)
      refine ⟨by fun_prop,?_⟩
      change Measure.map _ (Measure.map lift (q₀ : Measure DiskQuad)) = _
      rw [Measure.map_map (by fun_prop) liftC.measurable]
      exact he.map_eq
    · let R : Set (Fin 4 → Plane) := {z | dist (z 0) (z 1) = dist (z 0) (z 2) ∧
          dist (z 0) (z 1) = dist (z 0) (z 3)}
      have hR : IsClosed R := by apply IsClosed.inter <;> apply isClosed_eq <;> fun_prop
      change R ∈ ae (Measure.map lift (q₀ : Measure DiskQuad))
      exact (mem_ae_map_iff liftC.measurable.aemeasurable hR.measurableSet).mpr qrad

end
end ErdosPinnedDistances
