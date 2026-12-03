import Conjectures.ErdosPinnedDistanceHullIndependent
import Conjectures.ErdosPinnedDistanceHullUniform
import Conjectures.ErdosPinnedDistanceHullSectors

/-! Transfer the uniform convex-hull density to the longest comparable subsequence of
independently sampled site labels, with a single sector at unbounded sample sizes. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset Filter
open scoped Topology
noncomputable section
open Classical

def longestSectorChain (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) {m : ℕ} (v : Fin m → Plane) : ℕ :=
  (univ.powerset.filter fun T : Finset (Fin m) =>
    ∀ j ∈ T, ∀ k ∈ T, sectorComparable frame i (v j) (v k)).sup card

theorem selected_sector_chain (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) {m : ℕ} (v : Fin m → Plane) :
    ∃ T : Finset (Fin m), T.card = longestSectorChain frame i v ∧
      ∀ j ∈ T, ∀ k ∈ T, sectorComparable frame i (v j) (v k) := by
  let C := univ.powerset.filter fun T : Finset (Fin m) =>
    ∀ j ∈ T, ∀ k ∈ T, sectorComparable frame i (v j) (v k)
  have h : C.Nonempty := ⟨∅,by simp [C]⟩
  obtain ⟨T,hT,he⟩ := exists_mem_eq_sup' h card
  exact ⟨T,he.symm.trans (sup'_eq_sup h _),(mem_filter.mp hT).2⟩

theorem exposed_le_longest (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) {m : ℕ} (v : Fin m → Plane) :
    (exposedSector (sampleSites v) frame i).card ≤ longestSectorChain frame i v := by
  let E := exposedSector (sampleSites v) frame i
  let T := univ.filter (v · ∈ E)
  have hsub : E ⊆ T.image v := by
    intro z hz
    have hs := (mem_filter.mp (mem_filter.mp hz).1).1
    obtain ⟨j,_,rfl⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
  have hcard : E.card ≤ T.card := (Finset.card_le_card hsub).trans card_image_le
  apply hcard.trans
  apply Finset.le_sup (f := card)
  apply mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
  intro j hj k hk
  exact exposed_sector_chain _ frame i _ (mem_filter.mp hj).2 _ (mem_filter.mp hk).2

theorem expected_sector_chain (P : Finset Plane) (frame : Plane ≃ₗ[ℝ] Plane) (m : ℕ)
    (hm : 0 < m) (hn : 2*m^2 ≤ P.card) :
    ∃ i : Fin 8, hullFraction P m / 16 ≤
      independentAverage P m (fun v => (longestSectorChain frame i v : ℝ)) / m := by
  let f (i : Fin 8) (S : Finset Plane) : ℝ := (exposedSector S frame i).card
  let h (S : Finset Plane) : ℝ := (hullVertices S).card
  let g (i : Fin 8) := independentAverage P m (fun v => (longestSectorChain frame i v : ℝ))
  have h₁ : sampleAverage P m h ≤ ∑ i, sampleAverage P m (f i) := by
    unfold sampleAverage
    rw [← sum_div,sum_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro S _
    dsimp [f,h]
    exact_mod_cast hull_le_sum_sector S frame
  have h₂ (i : Fin 8) : sampleAverage P m (f i)/2 ≤ g i := by
    apply (half_average_independent P m hm hn (f i) (fun _ => Nat.cast_nonneg _)).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro v _
    dsimp only [f]
    exact_mod_cast exposed_le_longest frame i (fun j => ((v j : P) : Plane))
  obtain ⟨i,_,hi⟩ := univ.exists_max_image g univ_nonempty
  have h₃ : ∑ j, sampleAverage P m (f j)/2 ≤ 8*g i := by
    apply (sum_le_sum (fun j _ => (h₂ j).trans (hi j (mem_univ j)))).trans_eq
    simp
  rw [← sum_div] at h₃
  refine ⟨i,?_⟩
  change (sampleAverage P m h/m)/16 ≤ g i/m
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [div_right_comm,div_le_div_iff_of_pos_right hm']
  linarith

/-- One sector works along unbounded sample sizes and, for each of them, along
unbounded ambient configurations. The fraction and sector frame are uniform. -/
theorem frequently_expected_chain :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : ℕ → Finset Plane) (s : ℕ → ℕ),
      (∀ n, NoFourCocircular (P n)) →
      (∀ n, ∀ a ∈ P n, ∀ b ∈ P n, a ≠ b →
        ((P n).filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s n) →
      Tendsto (fun n => (P n).card) atTop atTop →
      Tendsto (fun n => exceptionalPairs (P n)/((P n).card:ℝ)^2) atTop (𝓝 0) →
      Tendsto (fun n => (s n:ℝ)/(P n).card) atTop (𝓝 0) →
      ∀ frame : Plane ≃ₗ[ℝ] Plane, ∃ i : Fin 8, ∃ᶠ m in atTop, ∃ᶠ n in atTop,
        δ ≤ independentAverage (P n) m (fun v => (longestSectorChain frame i v : ℝ)) / m := by
  obtain ⟨δ,hδ,H⟩ := eventual_hull_fraction
  refine ⟨δ/16,by positivity,?_⟩
  intro P s hP hs hn he hl frame
  apply Filter.frequently_exists.mp
  apply Filter.Eventually.frequently
  filter_upwards [eventually_ge_atTop 14] with m hm
  apply Filter.frequently_exists.mp
  apply Filter.Eventually.frequently
  filter_upwards [H P s hP hs hn he hl m hm,hn.eventually_ge_atTop (2*m^2)] with n hlow hsize
  obtain ⟨i,hi⟩ := expected_sector_chain (P n) frame m (by omega) hsize
  exact ⟨i,(div_le_div_of_nonneg_right hlow (by norm_num)).trans hi⟩

end
end HullSampling
end ErdosPinnedDistances
