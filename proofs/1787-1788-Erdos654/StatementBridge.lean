import Conjectures.ErdosPinnedDistances
import FormalConjecturesForMathlib.Geometry.P2d

open Filter Finset EuclideanGeometry

namespace Erdos654

theorem noFourCocircular_of_noFourConcyclic (A : Finset ℝ²) (hA : NoFourConcyclic A) :
    ErdosPinnedDistances.NoFourCocircular A := by
  classical
  intro c r
  by_contra! h
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq
    (show 4 ≤ (A.filter (fun p ↦ dist c p = r)).card by omega)
  apply hA (T : Set ℝ²)
  · intro p hp
    exact (mem_filter.mp (hT (mem_coe.mp hp))).1
  · rw [Set.ncard_coe_finset, hcard]
  · refine ⟨c, r, ?_⟩
    intro p hp
    exact dist_comm p c ▸ (mem_filter.mp (hT (mem_coe.mp hp))).2

theorem pinnedCount_eq_distinctDistancesFrom (A : Finset ℝ²) (x : ℝ²) :
    ErdosPinnedDistances.pinnedCount A x = distinctDistancesFrom A x := by
  classical
  unfold ErdosPinnedDistances.pinnedCount ErdosPinnedDistances.radii distinctDistancesFrom
  congr 1
  ext d
  simp only [mem_image, mem_erase]
  constructor <;> rintro ⟨y, hy, rfl⟩
  · exact ⟨y, hy, dist_comm y x⟩
  · exact ⟨y, hy, dist_comm x y⟩

theorem parts_ii_of_noFourPinGap
    (hgap : ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ A : Finset ℝ²,
      N ≤ A.card → ErdosPinnedDistances.NoFourCocircular A →
        ∃ x ∈ A, (1 / 3 + η) * (A.card : ℝ) < ErdosPinnedDistances.pinnedCount A x) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → NoFourConcyclic A →
      ∃ x ∈ A, (1 / 3 + c) * (n : ℝ) < (distinctDistancesFrom A x : ℝ) := by
  obtain ⟨η, N, hη, hgap⟩ := hgap
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn A hcard hA
  obtain ⟨x, hx, hdist⟩ := hgap A (hcard ▸ hn) (noFourCocircular_of_noFourConcyclic A hA)
  exact ⟨x, hx, by simpa only [pinnedCount_eq_distinctDistancesFrom, hcard] using hdist⟩

end Erdos654
