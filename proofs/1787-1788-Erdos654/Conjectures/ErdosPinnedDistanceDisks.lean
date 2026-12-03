import Conjectures.ErdosPinnedDistances
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! Existence and nondegeneracy of the smallest disk covering a prescribed number of sites. -/

namespace ErdosPinnedDistances
open Finset Set
noncomputable section
open Classical

def inDisk (P : Finset Plane) (o : Plane) (R : ℝ) := P.filter (fun p => dist p o ≤ R)

private theorem closed_disk_constraint (P : Finset Plane) (k : ℕ) :
    IsClosed {p : Plane × ℝ | k ≤ (inDisk P p.1 p.2).card} := by
  let admissible (S : Finset Plane) := {p : Plane × ℝ | ∀ x ∈ S, dist x p.1 ≤ p.2}
  have hf (S : Finset Plane) : IsClosed (admissible S) := by
    change IsClosed {p : Plane × ℝ | ∀ x ∈ S, dist x p.1 ≤ p.2}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.dist continuous_fst) continuous_snd
  have he : {p : Plane × ℝ | k ≤ (inDisk P p.1 p.2).card} =
      ⋃ S ∈ P.powersetCard k, admissible S := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr h
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
      exact ⟨S,mem_powersetCard.mpr ⟨hs.trans (filter_subset ..),hc⟩,
        fun x hx => (mem_filter.mp (hs hx)).2⟩
    · rintro ⟨S,hS,hs⟩
      obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hS
      rw [← hc]
      exact card_le_card fun x hx => mem_filter.mpr ⟨hsub hx,hs x hx⟩
  rw [he]
  exact (P.powersetCard k).finite_toSet.isClosed_biUnion (fun S _ => hf S)

/-- There is a positive-radius disk containing at least k sites whose radius is minimal
over every center. This is valid for both small and large covering fractions. -/
theorem smallest_covering_disk (P : Finset Plane) (k : ℕ) (hk : 2 ≤ k) (hP : k ≤ P.card) :
    ∃ o : Plane, ∃ R : ℝ, 0 < R ∧ k ≤ (inDisk P o R).card ∧
      ∀ c r, k ≤ (inDisk P c r).card → R ≤ r := by
  have hne : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨z,hz,hub⟩ := P.exists_max_image (fun x => dist x 0) hne
  let U := dist z 0
  have hu : 0 ≤ U := dist_nonneg
  let box := Metric.closedBall (0 : Plane) (2*U) ×ˢ Set.Icc 0 U
  let K := box ∩ {p : Plane × ℝ | k ≤ (inDisk P p.1 p.2).card}
  have initial : inDisk P 0 U = P := filter_eq_self.mpr hub
  have h₀ : ((0 : Plane),U) ∈ K :=
    ⟨⟨Metric.mem_closedBall.mpr (by simpa using (by linarith : 0 ≤ 2*U)), hu,le_rfl⟩,
      by change k ≤ (inDisk P 0 U).card; rwa [initial]⟩
  have hcompact : IsCompact K :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right (closed_disk_constraint P k)
  obtain ⟨⟨o,R⟩,hmem,hmin⟩ := hcompact.exists_isMinOn ⟨_,h₀⟩ continuous_snd.continuousOn
  have hc : k ≤ (inDisk P o R).card := hmem.2
  have hR : 0 < R := by
    obtain ⟨a,ha,b,hb,hab⟩ := (one_lt_card (s := inDisk P o R)).mp (by omega)
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have := dist_triangle_right a b o
    linarith [dist_pos.mpr hab]
  refine ⟨o,R,hR,hc,fun c r hcr => ?_⟩
  have hRU : R ≤ U := hmem.1.2.2
  by_cases hr : r ≤ U
  · obtain ⟨a,ha⟩ := (card_pos (s := inDisk P c r)).mp (by omega)
    obtain ⟨haP,har⟩ := mem_filter.mp ha
    have hbound : dist c 0 ≤ 2*U := by
      linarith [dist_triangle_left c 0 a,dist_comm a c,dist_comm a 0,hub a haP]
    have hr₀ : 0 ≤ r := le_trans dist_nonneg har
    exact hmin (show (c,r) ∈ K from ⟨⟨hbound,hr₀,hr⟩,hcr⟩)
  · linarith

end
end ErdosPinnedDistances
