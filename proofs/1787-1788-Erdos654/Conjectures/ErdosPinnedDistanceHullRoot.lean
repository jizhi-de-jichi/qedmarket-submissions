import Conjectures.ErdosPinnedDistanceHullRootRanks
import Conjectures.ErdosPinnedDistanceHullNodeFiber

/-! The simultaneous root direction and rank limits, with one frame for every descendant. -/

namespace ErdosPinnedDistances.HullSampling
open MeasureTheory Filter Set Finset
open scoped Topology
noncomputable section
open Classical

/-- A near-extremal sequence with a vanishing collinear fraction yields the common
frame, direction law, and marginally uniform rank law used by the node argument. -/
theorem root_rank_direction_witness (P : ℕ → Finset Plane) (s : ℕ → ℕ) (hp : ∀ n, (P n).Nonempty)
    (hP : ∀ n, NoFourCocircular (P n))
    (hs : ∀ n, ∀ a ∈ P n, ∀ b ∈ P n, a ≠ b →
      ((P n).filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s n)
    (hn : Tendsto (fun n => (P n).card) atTop atTop)
    (he : Tendsto (fun n => exceptionalPairs (P n)/((P n).card:ℝ)^2) atTop (𝓝 0))
    (hl : Tendsto (fun n => (s n:ℝ)/(P n).card) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) (dir : ProbabilityMeasure DirectionDisk)
      (ρ : ProbabilityMeasure RankSquare) (δ : ℝ) (hg : ∀ k, GenericSectorRanks (P k) e.toLinearEquiv i),
      StrictMono φ ∧ 0<δ ∧
      Tendsto (fun k => directionLaw (P (φ k)) (hp (φ k))) atTop (𝓝 dir) ∧
      (∀ v ∈ ({(sectorNormals i).1,(sectorNormals i).2} : Finset _),
        ((dir : Measure DirectionDisk).map Subtype.val) (axisKernel e.toLinearEquiv v) = 0) ∧
      Tendsto (fun k => empirical (P (φ k)) (hp (φ k)) (rankLabel _ e.toLinearEquiv i (hg (φ k)))) atTop (𝓝 ρ) ∧
      ρ.map (f := fun z : RankSquare => (z.1 : ℝ)) (by fun_prop) = unitRankLaw ∧ ρ.map (f := fun z : RankSquare => (z.2 : ℝ)) (by fun_prop) = unitRankLaw ∧
      ∃ᶠ m in atTop, δ*m ≤ ∫ v, (chainLength squareComparable v : ℝ) ∂(sampleLaw m ρ : Measure (Fin m → RankSquare)) := by
  obtain ⟨dir,ψ,hψ,hd⟩ := directionLaw_subsequence P hp
  obtain ⟨e,hE⟩ := common_rank_frame P ((dir : Measure DirectionDisk).map Subtype.val)
  have hg (k : ℕ) (i : Fin 8) : GenericSectorRanks (P k) e.toLinearEquiv i :=
    genericSectorRanks_of_axes _ _ _ (fun v hv => (hE i v hv).2 k)
  obtain ⟨φ,i,ρ,δ,hφ,hδ,hr,hx,hy,hchain⟩ := canonical_root_ranks (P ∘ ψ) (s ∘ ψ)
    (fun k => hp (ψ k)) (fun k => hP (ψ k)) (fun k => hs (ψ k)) (hn.comp hψ.tendsto_atTop)
    (he.comp hψ.tendsto_atTop) (hl.comp hψ.tendsto_atTop) e.toLinearEquiv (fun k i => hg (ψ k) i)
  exact ⟨ψ ∘ φ,e,i,dir,ρ,δ,fun k => hg k i,hψ.comp hφ,hδ,hd.comp hφ.tendsto_atTop,
    fun v hv => (hE i v hv).1,hr,hx,hy,hchain⟩

end
end ErdosPinnedDistances.HullSampling
