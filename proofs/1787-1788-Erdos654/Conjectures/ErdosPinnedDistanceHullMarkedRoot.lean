import Conjectures.ErdosPinnedDistanceHullRoot
import Conjectures.ErdosPinnedDistanceNoFourSequence
import Conjectures.ErdosPinnedDistanceLongChain

/-! A closed positive-mass rank chain for every near-extremal nonempty sequence. -/

namespace ErdosPinnedDistances.HullSampling
open Set Finset Filter MeasureTheory
open scoped Topology
noncomputable section
open Classical

private theorem line_fiber_le_max (P : Finset Plane) {a b : Plane} (hab : a ≠ b) :
    (P.filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ maxLineSites P := by
  apply Finset.le_sup (f := card)
  refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_⟩
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b-ᵥa,?_⟩
  intro c hc
  have H : c ∈ line[ℝ,a,b] := (mem_filter.mp hc).2.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
  obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp H
  exact ⟨r,hr.symm⟩

structure MarkedRoot (P : ℕ → Finset Plane) (hp : ∀ k, (P k).Nonempty) where
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  frame : Plane ≃ₗᵢ[ℝ] Plane
  sector : Fin 8
  generic : ∀ k, GenericSectorRanks (P k) frame.toLinearEquiv sector
  directions : ProbabilityMeasure DirectionDisk
  rankLaw : ProbabilityMeasure RankSquare
  chain : Set RankSquare
  direction_limit : Tendsto (fun k => directionLaw (P (subseq k)) (hp (subseq k))) atTop (𝓝 directions)
  directions_null : ∀ v ∈ ({(sectorNormals sector).1,(sectorNormals sector).2} : Finset _),
    ((directions : Measure DirectionDisk).map Subtype.val) (axisKernel frame.toLinearEquiv v) = 0
  rank_limit : Tendsto (fun k => empirical (P (subseq k)) (hp (subseq k))
    (rankLabel _ frame.toLinearEquiv sector (generic (subseq k)))) atTop (𝓝 rankLaw)
  uniform_fst : rankLaw.map (f := fun z : RankSquare => (z.1 : ℝ)) (by fun_prop) = unitRankLaw
  uniform_snd : rankLaw.map (f := fun z : RankSquare => (z.2 : ℝ)) (by fun_prop) = unitRankLaw
  closed_chain : IsClosed chain
  mass_chain : 0 < (rankLaw : Measure RankSquare) chain
  comparable : ∀ x ∈ chain, ∀ y ∈ chain, (x,y) ∈ squareComparable

theorem exists_marked_root (P : ℕ → Finset Plane) (hp : ∀ n, (P n).Nonempty)
    (H : NearExtremal P) : Nonempty (MarkedRoot P hp) := by
  obtain ⟨φ,e,i,d,r,δ,hg,hφ,hδ,hd,hnull,hr,hx,hy,hchain⟩ := root_rank_direction_witness P
    (fun n => maxLineSites (P n)) hp H.noFour (fun n _ _ _ _ hab => line_fiber_le_max (P n) hab)
    H.growth H.exceptional H.lineFraction
  obtain ⟨S,hS,hm,hcomp⟩ := positive_chain_of_iid isClosed_squareComparable r hδ hchain
  exact ⟨⟨φ,hφ,e,i,hg,d,r,S,hd,hnull,hr,hx,hy,hS,hm,hcomp⟩⟩

end
end ErdosPinnedDistances.HullSampling
