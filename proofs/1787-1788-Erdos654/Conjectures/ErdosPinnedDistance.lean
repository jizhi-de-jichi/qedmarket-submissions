import Conjectures.ErdosPinnedDistanceWeakConclusion
import Conjectures.ErdosPinnedDistanceSequence

/-! Erdős's 1987 general-position assertions (3) and (5), with no restriction on circles. -/

namespace ErdosPinnedDistances

/-- The same absolute positive gap works for both the average and a single pin. -/
theorem erdos_1987_general_position :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ P : Finset Plane, N ≤ P.card → NoThreeCollinear P →
      (1/3 + η) * (P.card : ℝ)^2 < ∑ x ∈ P, (pinnedCount P x : ℝ) ∧
      ∃ x ∈ P, (1/3 + η) * P.card < pinnedCount P x := by
  obtain ⟨η,N,hη,h⟩ := noThree_meanGap
  exact ⟨η,N,hη,fun P hN hg => ⟨h P hN hg,large_pin_of_mean (h P hN hg)⟩⟩

/-- The remaining disjunct allows arbitrary collinearities. -/
def NoFourMeanGap : Prop :=
  ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ P : Finset Plane, N ≤ P.card → NoFourCocircular P →
    (1/3 + η) * (P.card : ℝ)^2 < totalCount P

theorem meanGap_iff_noFour : MeanGap ↔ NoFourMeanGap := by
  constructor
  · rintro ⟨η,N,hη,h⟩
    exact ⟨η,N,hη,fun P hN hg => h P hN (Or.inr hg)⟩
  · rintro ⟨c,M,hc,h⟩
    obtain ⟨b,N,hb,h'⟩ := noThree_meanGap
    refine ⟨min b c,max N M,lt_min hb hc,fun P hP hg => ?_⟩
    rcases hg with h3 | h4
    · exact lt_of_le_of_lt (by gcongr; exact min_le_left _ _)
        (h' P ((le_max_left ..).trans hP) h3)
    · exact lt_of_le_of_lt (by gcongr; exact min_le_right _ _)
        (h P ((le_max_right ..).trans hP) h4)

end ErdosPinnedDistances
