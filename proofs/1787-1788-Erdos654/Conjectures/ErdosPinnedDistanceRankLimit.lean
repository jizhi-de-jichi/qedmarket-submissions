import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Support

/-! Extracting a closed positive-mass chain from chains in empirical rank samples. -/

namespace ErdosPinnedDistances
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section

/-- Split each empirical rank measure into its chosen chain and the unused observations.
A uniform lower bound on the chain fractions passes to a closed chain in the limiting law. -/
theorem exists_closed_chain_of_empirical {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (R : Set (X × X)) (hR : IsClosed R)
    (chain rest : ℕ → ProbabilityMeasure X) (ρ : FiniteMeasure X) (δ : ℝ≥0)
    (w : ℕ → Icc (0 : ℝ≥0) 1) (hm : ∀ n, δ ≤ (w n : ℝ≥0))
    (hρ : Tendsto (fun n => (w n : ℝ≥0) • (chain n).toFiniteMeasure +
      (1 - (w n : ℝ≥0)) • (rest n).toFiniteMeasure) atTop (𝓝 ρ))
    (hchain : ∀ n, ((chain n : Measure X).prod (chain n : Measure X)) Rᶜ = 0) :
    ∃ S : Set X, IsClosed S ∧ (δ : ℝ≥0∞) ≤ (ρ : Measure X) S ∧
      ∀ x ∈ S, ∀ y ∈ S, (x,y) ∈ R := by
  obtain ⟨⟨a,σ,τ⟩,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq (fun n => (w n,chain n,rest n))
  have hw : Tendsto (fun n => (w (φ n) : ℝ≥0)) atTop (𝓝 (a : ℝ≥0)) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp ht
  have hc : Tendsto (chain ∘ φ) atTop (𝓝 σ) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp ht
  have hr : Tendsto (rest ∘ φ) atTop (𝓝 τ) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp ht
  have hcf := (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).continuous.continuousAt.tendsto.comp hc
  have hrf := (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).continuous.continuousAt.tendsto.comp hr
  have heq : (a : ℝ≥0) • σ.toFiniteMeasure + (1-(a : ℝ≥0)) • τ.toFiniteMeasure = ρ :=
    tendsto_nhds_unique ((hw.smul hcf).add ((tendsto_const_nhds.sub hw).smul hrf))
      (hρ.comp hφ.tendsto_atTop)
  have hmass : δ ≤ (a : ℝ≥0) := ge_of_tendsto' hw (fun n => hm (φ n))
  have hp : Tendsto (fun n => (chain (φ n)).prod (chain (φ n))) atTop (𝓝 (σ.prod σ)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hc.prodMk_nhds hc)
  have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp hR.isOpen_compl
  change (σ.prod σ : Measure (X × X)) Rᶜ ≤ atTop.liminf
    (fun n => ((chain (φ n) : Measure X).prod (chain (φ n) : Measure X)) Rᶜ) at hopen
  have hae : R ∈ ae ((σ : Measure X).prod (σ : Measure X)) := by
    change _ = 0
    simpa [hchain] using hopen
  have hs : (σ : Measure X) (σ : Measure X).support = 1 := by
    rw [← measure_univ (μ := (σ : Measure X))]
    apply measure_congr
    filter_upwards [(σ : Measure X).support_mem_ae] with x hx
    exact propext (iff_true_intro hx)
  refine ⟨(σ : Measure X).support,Measure.isClosed_support,?_,?_⟩
  · rw [← heq, FiniteMeasure.toMeasure_add, Measure.add_apply]
    apply le_add_right
    change (δ : ℝ≥0∞) ≤ (a : ℝ≥0) • (σ : Measure X) (σ : Measure X).support
    simpa [hs] using hmass
  · intro x hx y hy
    apply ((σ : Measure X).prod (σ : Measure X)).support_subset_of_isClosed hR hae
    apply (Measure.mem_support_iff_forall _).mpr
    intro A hA
    obtain ⟨U,V,hU,hxU,hV,hyV,hsub⟩ := mem_nhds_prod_iff'.mp hA
    have u := (Measure.mem_support_iff_forall _).mp hx U (hU.mem_nhds hxU)
    have v := (Measure.mem_support_iff_forall _).mp hy V (hV.mem_nhds hyV)
    exact lt_of_lt_of_le (by rw [Measure.prod_prod]; exact pos_iff_ne_zero.mpr (mul_ne_zero u.ne' v.ne')) (measure_mono hsub)

end
end ErdosPinnedDistances
