/-
The bridge and target declarations adapt Cinna Davis's Solved Conjectures team's
MIT-licensed proof of the Erdős 654 one-third bound. The adapted statements
retain the form used by the Formal Conjectures Authors in the pinned catalogue.
-/
import StatementBridge
import Conjectures.ErdosPinnedDistanceTheorem

open Filter Finset EuclideanGeometry

namespace Erdos654

theorem erdos_654.parts.ii :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → NoFourConcyclic A →
      ∃ x ∈ A, (1 / 3 + c) * (n : ℝ) < (distinctDistancesFrom A x : ℝ) := by
  apply parts_ii_of_noFourPinGap
  obtain ⟨η, N, hη, h⟩ := ErdosPinnedDistances.erdos_654_one_third
  exact ⟨η, N, hη, fun A hcard hA ↦ (h A hcard hA).2⟩

theorem erdos_654.variants.general_position :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
      ∃ x ∈ A, (1 / 3 + c) * (n : ℝ) < (distinctDistancesFrom A x : ℝ) := by
  obtain ⟨c, hc, h⟩ := erdos_654.parts.ii
  exact ⟨c, hc, h.mono (fun _ hn A hcard hA ↦ hn A hcard hA.2)⟩

end Erdos654
