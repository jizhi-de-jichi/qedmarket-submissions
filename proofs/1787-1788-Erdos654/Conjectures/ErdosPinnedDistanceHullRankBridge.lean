import Conjectures.ErdosPinnedDistanceHullPortmanteau
import Conjectures.ErdosPinnedDistanceHullProductWeak

/-! Positive expected chains in fixed independent samples from the limiting rank law. -/

namespace ErdosPinnedDistances.HullSampling
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
open Classical

theorem empirical_sector_integral {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Finset Plane) (hp : P.Nonempty) (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) (m : ℕ)
    (g : Plane → X) (R : Set (X × X))
    (h : ∀ a ∈ P, ∀ b ∈ P, sectorComparable frame i a b → (g a,g b) ∈ R) :
    independentAverage P m (fun v => (longestSectorChain frame i v : ℝ)) ≤
      ∫ v, (chainLength R v : ℝ) ∂(sampleLaw m (empirical P hp g) : Measure (Fin m → X)) := by
  change _ ≤ ∫ v, (chainLength R v : ℝ) ∂(Measure.pi (fun _ : Fin m => (empirical P hp g : Measure X)))
  rw [← independentAverage_integral]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro v _
  apply Nat.cast_le.mpr
  obtain ⟨T,he,hT⟩ := selected_sector_chain frame i (fun j => (v j : Plane))
  rw [← he]
  exact Finset.le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
    fun j hj k hk => h _ (v j).2 _ (v k).2 (hT j hj k hk)⟩)

/-- The constants and frequently used sector are independent of the fixed sample size.
Only the sector relations on the empirical sites and their closed extensions are needed. -/
theorem frequent_limit_rank_chain {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : ℕ → Finset Plane) (s : ℕ → ℕ) (hp : ∀ n, (P n).Nonempty),
      (∀ n, NoFourCocircular (P n)) →
      (∀ n, ∀ a ∈ P n, ∀ b ∈ P n, a ≠ b →
        ((P n).filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s n) →
      Tendsto (fun n => (P n).card) atTop atTop →
      Tendsto (fun n => exceptionalPairs (P n)/((P n).card:ℝ)^2) atTop (𝓝 0) →
      Tendsto (fun n => (s n:ℝ)/(P n).card) atTop (𝓝 0) →
      ∀ (frame : Plane ≃ₗ[ℝ] Plane) (R : Fin 8 → Set (X × X)) (g : ℕ → Fin 8 → Plane → X)
        (ρ : Fin 8 → ProbabilityMeasure X), (∀ i, IsClosed (R i)) →
      (∀ n i, ∀ a ∈ P n, ∀ b ∈ P n, sectorComparable frame i a b →
        (g n i a,g n i b) ∈ R i) →
      (∀ i, Tendsto (fun n => empirical (P n) (hp n) (g n i)) atTop (𝓝 (ρ i))) →
      ∃ i : Fin 8, ∃ᶠ m in atTop, δ * m ≤
        ∫ v, (chainLength (R i) v : ℝ) ∂(sampleLaw m (ρ i) : Measure (Fin m → X)) := by
  obtain ⟨δ,hδ,H⟩ := frequently_expected_chain
  refine ⟨δ,hδ,?_⟩
  intro P s hp hP hs hn he hl frame R g ρ hR hg hw
  obtain ⟨i,hi⟩ := H P s hP hs hn he hl frame
  refine ⟨i,(hi.and_eventually (eventually_ge_atTop 1)).mono ?_⟩
  rintro m ⟨hm,hmpos⟩
  apply closed_expected_chain_limit (hR i) ((continuous_sampleLaw m).continuousAt.tendsto.comp (hw i))
  apply hm.mono
  intro n h
  exact ((le_div_iff₀ (show (0:ℝ) < m by exact_mod_cast (show 0 < m by omega))).mp h).trans
    (empirical_sector_integral _ (hp n) frame i m (g n i) (R i) (hg n i))

end
end ErdosPinnedDistances.HullSampling
