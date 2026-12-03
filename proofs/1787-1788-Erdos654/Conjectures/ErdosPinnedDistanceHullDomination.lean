import Conjectures.ErdosPinnedDistanceWeakEmpirical
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Sub

/-! A fixed positive proportion of the root labels dominates the descendant direction law. -/

namespace ErdosPinnedDistances.HullSampling
open Finset Filter MeasureTheory Set
open scoped Topology ENNReal NNReal
noncomputable section
open Classical

theorem empirical_subset_scaled {A X : Type*} [MeasurableSpace X] {P Q : Finset A}
    (hp : P.Nonempty) (hq : Q.Nonempty) (hsub : Q ⊆ P) (g : A → X) :
    ((Q.card:ℝ≥0∞)/P.card) • (empirical Q hq g : Measure X) ≤ (empirical P hp g : Measure X) := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.smul_apply,empirical_apply _ _ _ _ hB,empirical_apply _ _ _ _ hB]
  have hq0 : (Q.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hq
  rw [smul_eq_mul,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  calc
    _ = ((Q.card:ℝ≥0∞)*(Q.card:ℝ≥0∞)⁻¹) *
      (((Q.filter (fun x => g x ∈ B)).card:ℝ≥0∞)*(P.card:ℝ≥0∞)⁻¹) := by ac_rfl
    _ ≤ _ := by
      rw [ENNReal.mul_inv_cancel hq0 (by simp),one_mul]
      gcongr

theorem empirical_pair_subset_scaled {A X : Type*} [MeasurableSpace X] {P Q : Finset A}
    (hp : P.Nonempty) (hq : Q.Nonempty) (hsub : Q ⊆ P) (g : A × A → X) :
    ((Q.card:ℝ≥0∞)/P.card)^2 • (empirical (Q ×ˢ Q) (hq.product hq) g : Measure X) ≤
      (empirical (P ×ˢ P) (hp.product hp) g : Measure X) := by
  have H := empirical_subset_scaled (hp.product hp) (hq.product hq) (product_subset_product hsub hsub) g
  have h : ((P.card:ℝ≥0∞)^2)⁻¹ = ((P.card:ℝ≥0∞)⁻¹)^2 := by
    simpa only [ENNReal.rpow_natCast] using (ENNReal.inv_rpow (P.card:ℝ≥0∞) (2:ℕ)).symm
  rw [div_eq_mul_inv,mul_pow,← h]
  simpa [card_product,pow_two,div_eq_mul_inv] using H

/-- The cone of pairs of finite measures satisfying weighted domination is closed on
a compact base. In particular a positive-mass descendant cannot charge a null direction. -/
theorem weak_limit_scaled_le {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : ProbabilityMeasure X} {μs νs : ℕ → ProbabilityMeasure X}
    {c : ℝ≥0} {cs : ℕ → ℝ≥0} (hc : Tendsto cs atTop (𝓝 c))
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hd : ∀ n, (cs n) • (μs n : Measure X) ≤ (νs n : Measure X)) :
    c • (μ : Measure X) ≤ (ν : Measure X) := by
  let rem (n : ℕ) : FiniteMeasure X := ⟨(νs n : Measure X) - cs n • (μs n : Measure X),
    isFiniteMeasure_of_le _ Measure.sub_le⟩
  have he (n : ℕ) : rem n + cs n • (μs n).toFiniteMeasure = (νs n).toFiniteMeasure := by
    apply FiniteMeasure.toMeasure_injective
    exact Measure.sub_add_cancel_of_le (hd n)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hK := isCompact_setOfPred_finiteMeasure_le_of_compactSpace X 1
  have hmem : {m : FiniteMeasure X | m.mass ≤ 1} ∈ (Ultrafilter.map rem u) := by
    change ∀ᶠ n in (u : Filter ℕ), (rem n).mass ≤ 1
    apply Filter.Eventually.of_forall
    intro n
    change (((νs n : Measure X) - cs n • (μs n : Measure X)) Set.univ).toNNReal ≤ 1
    simpa using ENNReal.toNNReal_mono (measure_ne_top (νs n : Measure X) Set.univ)
      (Measure.sub_le (μ := (νs n : Measure X)) (ν := cs n • (μs n : Measure X)) Set.univ)
  obtain ⟨r,_,hr⟩ := hK.ultrafilter_le_nhds' (Ultrafilter.map rem u) hmem
  have hrem : Tendsto rem (u : Filter ℕ) (𝓝 r) := hr
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hm := ((ProbabilityMeasure.toFiniteMeasure_isEmbedding X).continuous.continuousAt.tendsto.comp hμ).mono_left hu
  have hn := ((ProbabilityMeasure.toFiniteMeasure_isEmbedding X).continuous.continuousAt.tendsto.comp hν).mono_left hu
  have hl : r + c • μ.toFiniteMeasure = ν.toFiniteMeasure := tendsto_nhds_unique
    (hrem.add ((hc.mono_left hu).smul hm)) (hn.congr (fun n => (he n).symm))
  have HH := congrArg (fun m : FiniteMeasure X => (m : Measure X)) hl
  change (r : Measure X) + c • (μ : Measure X) = (ν : Measure X) at HH
  rw [← HH]
  exact Measure.le_add_left le_rfl

theorem weak_limit_absolutelyContinuous {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : ProbabilityMeasure X} {μs νs : ℕ → ProbabilityMeasure X}
    {c : ℝ≥0} {cs : ℕ → ℝ≥0} (hc : Tendsto cs atTop (𝓝 c)) (hpos : c ≠ 0)
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hd : ∀ n, (cs n) • (μs n : Measure X) ≤ (νs n : Measure X)) : (μ : Measure X) ≪ (ν : Measure X) := by
  intro B hB
  have H := weak_limit_scaled_le hc hμ hν hd B
  rw [hB,Measure.smul_apply,nonpos_iff_eq_zero] at H
  exact (mul_eq_zero.mp H).resolve_left (by exact_mod_cast hpos)

end
end ErdosPinnedDistances.HullSampling
