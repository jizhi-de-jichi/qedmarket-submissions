import Conjectures.ErdosPinnedDistanceCarrierRankTerminal
import Conjectures.ErdosPinnedDistanceCarrierSpatialTerminal

/-! Both terminal obstructions with no requirement of a good circle at early indices. -/

namespace ErdosPinnedDistances
open Finset Filter MeasureTheory HullSampling
open scoped Topology
noncomputable section
open Classical

theorem NearExtremal.good_tail {P : ℕ → Finset Plane} (near : NearExtremal P) :
    ∃ N : ℕ, ∀ k, (goodSamples (P (k+N))).Nonempty := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (near.good_sample_fraction.eventually_const_lt (by norm_num : (0:ℝ)<1))
  refine ⟨N,?_⟩; intro k
  have pos := hN (k+N) (Nat.le_add_left N k)
  by_contra no
  have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp no)
  simp [zero] at pos

theorem NearExtremal.spatial_chain_zero {P : ℕ → Finset Plane} (near : NearExtremal P) (hne : ∀ n, (P n).Nonempty)
    (g : ℕ → Plane → Plane) (scale : ℕ → ℝ) (hd : ∀ n x y, dist (g n x) (g n y)=scale n*dist x y)
    (μ : ProbabilityMeasure (OnePoint Plane))
    (weak : Tendsto (fun n => empirical (P n) (hne n) (fun x => OnePoint.some (g n x))) atTop (𝓝 μ))
    {H : Set Plane} (hH : IsCompact H) (nonatomic : ∀ x ∈ H, (μ:Measure (OnePoint Plane)) {OnePoint.some x}=0)
    (E : Plane ≃ᵢ Plane) (chain : HorizontalChain (E '' H)) :
    (μ:Measure (OnePoint Plane)) (OnePoint.some '' H) = 0 := by
  by_contra positive
  obtain ⟨N,good⟩ := near.good_tail
  have hφ : Tendsto (fun k : ℕ => k+N) atTop atTop := tendsto_add_atTop_nat N
  exact no_nonatomic_spatial_chain (near.subsequence hφ) (fun k => hne (k+N)) good (fun k => g (k+N))
    (fun k => scale (k+N)) (fun k => hd (k+N)) μ (weak.comp hφ) hH positive nonatomic E chain

theorem NearExtremal.rank_chain_complement {P : ℕ → Finset Plane} (near : NearExtremal P)
    (hne : ∀ n, (P n).Nonempty) (g : ℕ → Plane → RankSquare) (μ : ProbabilityMeasure RankSquare)
    (weak : Tendsto (fun n => empirical (P n) (hne n) (g n)) atTop (𝓝 μ))
    (h₁ : ∀ t : ↥(Set.Icc (0:ℝ) 1), (μ:Measure RankSquare) {x | x.1=t}=0)
    (h₂ : ∀ t : ↥(Set.Icc (0:ℝ) 1), (μ:Measure RankSquare) {x | x.2=t}=0)
    (frame : ℕ → Plane ≃ᵢ Plane)
    (sector : ∀ n, ∀ x ∈ P n, ∀ y ∈ P n, (g n x ≤ g n y ∨ g n y ≤ g n x) →
      |(frame n x) 1-(frame n y) 1| ≤ |(frame n x) 0-(frame n y) 0|)
    {H : Set RankSquare} (hH : MeasurableSet H) (chain : ∀ x ∈ H, ∀ y ∈ H, x ≤ y ∨ y ≤ x) :
    1/10000 < (μ:Measure RankSquare).real Hᶜ := by
  by_contra! density
  obtain ⟨N,good⟩ := near.good_tail
  have hφ : Tendsto (fun k : ℕ => k+N) atTop atTop := tendsto_add_atTop_nat N
  exact no_dense_rank_chain (near.subsequence hφ) (fun k => hne (k+N)) good (fun k => g (k+N)) μ
    (weak.comp hφ) h₁ h₂ (fun k => frame (k+N)) (fun k => sector (k+N)) hH chain density

end
end ErdosPinnedDistances
