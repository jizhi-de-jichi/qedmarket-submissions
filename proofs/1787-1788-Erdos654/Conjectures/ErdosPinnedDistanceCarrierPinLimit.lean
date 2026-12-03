import Conjectures.ErdosPinnedDistanceCarrierSideTests
import Conjectures.ErdosPinnedDistanceNoFourSequence
import Conjectures.ErdosPinnedDistanceIncidenceLowLimit

/-! Pin–base independence for arbitrary attached coordinates in near-extremal sequences. -/

namespace ErdosPinnedDistances
open Finset MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
open Classical

theorem NearExtremal.subsequence {P : ℕ → Finset Plane} (h : NearExtremal P) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : NearExtremal (P ∘ φ) :=
  ⟨fun n => h.noFour (φ n),h.growth.comp hφ,h.exceptional.comp hφ⟩

theorem NearExtremal.good_sample_fraction {P : ℕ → Finset Plane} (h : NearExtremal P) :
    Tendsto (fun n => ((goodSamples (P n)).card:ℝ)/(2*((P n).card:ℝ)^2)) atTop (𝓝 1) := by
  have grow : Tendsto (fun n => ((P n).card:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.growth
  have lim := ((tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_inv_atTop_zero.comp grow)).sub h.exceptional
  simp only [sub_zero] at lim
  apply lim.congr'
  filter_upwards [h.growth.eventually_ge_atTop 1] with n hn
  have hp : ((P n).card:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [goodSamples_card,quadrupleCount_eq,pairMass]
  dsimp only [Function.comp_apply]
  field_simp

private theorem probability_eq_of_nonnegative_tests {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) → (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  have all (f : X →ᵇ ℝ) : (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν := by
    have le := h (f+BoundedContinuousFunction.const X ‖f‖) (fun x => by
      change 0 ≤ f x + ‖f‖; linarith only [(abs_le.mp (f.norm_coe_le_norm x)).1])
    change (∫ x, f x + ‖f‖ ∂μ) ≤ ∫ x, f x + ‖f‖ ∂ν at le
    rw [integral_add (f.integrable μ) (integrable_const _),integral_add (f.integrable ν) (integrable_const _)] at le
    simpa using le
  intro f
  have neg := all (-f)
  change (∫ x, -(f x) ∂μ) ≤ ∫ x, -(f x) ∂ν at neg
  rw [integral_neg,integral_neg] at neg
  exact le_antisymm (all f) (neg_le_neg_iff.mp neg)

theorem weak_pin_base_independence {X Ω : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [MeasurableSingletonClass Ω]
    {P : ℕ → Finset Plane} (near : NearExtremal P) (hne : ∀ n, (P n).Nonempty)
    (hgn : ∀ n, (goodSamples (P n)).Nonempty) (g : ℕ → Plane → X) (attr : ℕ → SamplePoint → Ω)
    (coord : Fin 4 → C(Ω,X))
    (coords : ∀ n q, q ∈ goodSamples (P n) → ∀ i, coord i (attr n q) = g n (sampleCoord q i))
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Ω)
    (site : Tendsto (fun n => empirical (P n) (hne n) (g n)) atTop (𝓝 μ))
    (sample : Tendsto (fun n => empirical (goodSamples (P n)) (hgn n) (attr n)) atTop (𝓝 ν))
    (i : Fin 3) : MeasurePreserving (fun z => (coord 0 z,coord i.succ z)) (ν:Measure Ω) ((μ:Measure X).prod μ) := by
  let pair := (coord 0).prodMk (coord i.succ)
  have hc := pair.continuous
  refine ⟨hc.measurable,?_⟩
  change Measure.map pair (ν:Measure Ω) = _
  have prob : IsProbabilityMeasure (Measure.map pair (ν:Measure Ω)) := (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr inferInstance
  apply probability_eq_of_nonnegative_tests
  intro f hf
  rw [integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  let Q n := empirical (goodSamples (P n)) (hgn n) (attr n)
  let m n : ℝ := (P n).card
  let r n := ((goodSamples (P n)).card:ℝ)/(2*(m n)^2)
  let S n := empirical (P n) (hne n) (g n)
  have limQ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp sample (f.compContinuous pair)
  have prod := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (site.prodMk_nhds site)
  have limP := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp prod f
  have H (n : ℕ) : r n * (∫ z, (f.compContinuous pair) z ∂(Q n:Measure Ω)) ≤
      ∫ z, f z ∂((S n:Measure X).prod (S n:Measure X)) := by
    dsimp only [S,Q]
    rw [empirical_integral,empirical_prod_integral]
    have hq : ((goodSamples (P n)).card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (hgn n).card_pos).ne'
    have hm : 0 < m n := Nat.cast_pos.mpr (hne n).card_pos
    have eq : ∑ q ∈ goodSamples (P n), (f.compContinuous pair) (attr n q) =
        ∑ q ∈ goodSamples (P n), f (g n q.1,g n (sampleCoord q i.succ)) := by
      apply sum_congr rfl; intro q hq
      change f (coord 0 (attr n q),coord i.succ (attr n q)) = _
      rw [coords n q hq 0,coords n q hq i.succ]; rfl
    rw [eq]
    have le := pin_base_test_le (P n) i (fun x a => f (g n x,g n a)) (fun x a => hf _)
    dsimp only [r]
    change _ ≤ _/(m n)^2
    field_simp
    nlinarith only [le,mul_le_mul_of_nonneg_right le (sq_nonneg (m n))]
  have hl := le_of_tendsto_of_tendsto' (near.good_sample_fraction.mul limQ) limP H
  simpa [pair] using hl

/-- Extract a good-quadruple law from any already convergent compact attached-site
law, preserving the pin–base product marginal for each of the three base indices. -/
theorem extract_good_attached_law {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [CompactSpace X]
    {P : ℕ → Finset Plane} (near : NearExtremal P) (hne : ∀ n, (P n).Nonempty)
    (hgn : ∀ n, (goodSamples (P n)).Nonempty) (g : ℕ → Plane → X) (μ : ProbabilityMeasure X)
    (site : Tendsto (fun n => empirical (P n) (hne n) (g n)) atTop (𝓝 μ)) :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure (Fin 4 → X)), StrictMono φ ∧
      Tendsto (fun n => empirical (goodSamples (P (φ n))) (hgn (φ n))
        (fun q i => g (φ n) (sampleCoord q i))) atTop (𝓝 ν) ∧
      ∀ i : Fin 3, MeasurePreserving (fun z : Fin 4 → X => (z 0,z i.succ)) (ν:Measure (Fin 4 → X)) ((μ:Measure X).prod μ) := by
  let attr n (q : SamplePoint) (i : Fin 4) := g n (sampleCoord q i)
  obtain ⟨ν,φ,hφ,hw⟩ := CompactSpace.tendsto_subseq (fun n => empirical (goodSamples (P n)) (hgn n) (attr n))
  refine ⟨φ,ν,hφ,hw,?_⟩
  exact weak_pin_base_independence (near.subsequence hφ.tendsto_atTop) (fun n => hne (φ n))
    (fun n => hgn (φ n)) (fun n => g (φ n)) (fun n => attr (φ n))
    (fun i => ⟨fun z => z i,continuous_apply _⟩) (fun _ _ _ _ => rfl) μ ν
    (site.comp hφ.tendsto_atTop) hw

end
end ErdosPinnedDistances
