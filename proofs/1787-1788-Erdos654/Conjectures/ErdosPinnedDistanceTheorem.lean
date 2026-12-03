import Conjectures.ErdosPinnedDistanceDescentStep
import Conjectures.ErdosPinnedDistanceDescentStop

/-! Erdős Problem 654, the positive one-third improvement, including arbitrary collinearities. -/

namespace ErdosPinnedDistances
open Finset HullSampling MeasureTheory Metric

/-- The mean positive pinned-distance count beats one third by an absolute proportion
even when arbitrarily many sites are collinear. -/
theorem noFour_meanGap : NoFourMeanGap := by
  by_contra h
  obtain ⟨P,hsize,near⟩ := nearExtremal_of_noFour_failure h
  let G n := P (n+1)
  have two (n : ℕ) : 2 ≤ (G n).card := by have := hsize (n+1); dsimp [G]; omega
  have hp (n : ℕ) : (G n).Nonempty := card_pos.mp (by have := two n; omega)
  have nearG : NearExtremal G := near.subsequence (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨root⟩ := exists_marked_root G hp nearG
  obtain ⟨U,r,hU,hr,hs,hw⟩ := chainPayoff_neighborhood root.rankLaw root.closed_chain root.mass_chain
  exact no_infinite_width_descent root hr (root_chain_node root two nearG hw)
    (ChainNode.smaller root hU) (ChainNode.width_lower root hs)

/-- The exact combined target of the written proofs and the formalization mission. -/
theorem meanGap : MeanGap := meanGap_iff_noFour.mpr noFour_meanGap

/-- Erdős Problem 654's one-third question, with the stronger average bound and a
common absolute constant for the average and the pin. -/
theorem erdos_654_one_third :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ P : Finset Plane, N ≤ P.card → NoFourCocircular P →
      (1/3 + η) * (P.card : ℝ)^2 < ∑ x ∈ P, (pinnedCount P x : ℝ) ∧
      ∃ x ∈ P, (1/3 + η) * P.card < pinnedCount P x := by
  obtain ⟨η,N,hη,h⟩ := noFour_meanGap
  exact ⟨η,N,hη,fun P hN hp => ⟨h P hN hp,large_pin_of_mean (h P hN hp)⟩⟩

end ErdosPinnedDistances
