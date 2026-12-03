import Conjectures.ErdosPinnedDistanceIncidenceWeighted

/-! Ordered base pairs grouped by their geometric carrier and perpendicular bisector.
The finite inequalities are the local estimates used for three-base collisions. -/

namespace ErdosPinnedDistances
open Finset AffineSubspace EuclideanGeometry
noncomputable section
open Classical

def baseAxis (ab : Plane × Plane) := perpBisector ab.1 ab.2
def baseCarrier (ab : Plane × Plane) := line[ℝ,ab.1,ab.2]

private def axisWeight (D : Finset (Plane × Plane)) (l : AffineSubspace ℝ Plane) :=
  (D.filter (fun ab => baseAxis ab = l)).card

private theorem weight_bound {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    {D : Finset (Plane × Plane)} (hD : D ⊆ S.offDiag) {t : ℕ}
    (hT : ∀ ab ∈ D, lineOccupancy S (baseCarrier ab) ≤ t) (l : AffineSubspace ℝ Plane) :
    axisWeight D l ≤ t := by
  let Q := D.filter (fun ab => baseAxis ab = l)
  have hsub : Q ⊆ axisPairs S l := fun _ h => mem_filter.mpr ⟨hD (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  rcases Q.eq_empty_or_nonempty with h | ⟨ab,hab⟩
  · change Q.card ≤ t; simp [h]
  · exact (card_le_card hsub).trans ((axisPairs_card_le_carrier hP hSP (hsub hab)).trans
      (hT ab (mem_filter.mp hab).1))

private theorem group_by_axis (Y : Finset Plane) (D : Finset (Plane × Plane)) :
    ∑ ab ∈ D, lineOccupancy Y (baseAxis ab) =
      ∑ L ∈ D.image baseAxis, axisWeight D L*lineOccupancy Y L := by
  rw [← sum_fiberwise_of_maps_to (t := D.image baseAxis) (g := baseAxis)
    (fun _ h => mem_image_of_mem _ h) (fun ab => lineOccupancy Y (baseAxis ab))]
  apply sum_congr rfl; intro l _
  calc
    _ = ∑ _ab ∈ D.filter (fun ab => baseAxis ab=l), lineOccupancy Y l :=
      sum_congr rfl fun ab ha => congrArg (lineOccupancy Y) (mem_filter.mp ha).2
    _ = _ := by simp [axisWeight]

/-- Counting by carriers bounds the total ordered-pair weight in a band of maximum
line occupancy `t` by `t²` times the number of its different carriers. -/
theorem carrier_band_weight {S : Finset Plane} {D : Finset (Plane × Plane)} (hD : D ⊆ S.offDiag)
    {t : ℕ} (ht : ∀ ab ∈ D, lineOccupancy S (baseCarrier ab) ≤ t) :
    D.card ≤ (D.image baseCarrier).card*t^2 := by
  rw [card_eq_sum_card_fiberwise (f := baseCarrier) (t := D.image baseCarrier) (fun ab h => mem_image_of_mem _ h)]
  calc
    _ ≤ ∑ _L ∈ D.image baseCarrier, t^2 := by
      apply sum_le_sum; intro l hl
      obtain ⟨ab,hab,rfl⟩ := mem_image.mp hl
      let C := S.filter fun x => x ∈ baseCarrier ab
      have hs : D.filter (fun cd => baseCarrier cd=baseCarrier ab) ⊆ C ×ˢ C := by
        intro cd hcd
        obtain ⟨hd,he⟩ := mem_filter.mp hcd
        obtain ⟨hc,hd',_⟩ := mem_offDiag.mp (hD hd)
        apply mem_product.mpr
        exact ⟨mem_filter.mpr ⟨hc,he ▸ subset_affineSpan ℝ _ (by simp)⟩,
          mem_filter.mpr ⟨hd',he ▸ subset_affineSpan ℝ _ (by simp)⟩⟩
      calc
        _ ≤ _ := card_le_card hs
        _ = C.card^2 := by rw [card_product,pow_two]
        _ ≤ t^2 := Nat.pow_le_pow_left (ht ab hab) _
    _ = _ := by simp

/-- Small carriers contribute at most their maximum occupancy times the total
incidences on their different axes. Restricting `D` to pairs on rich axes gives the
small-carrier term of Appendix C. -/
theorem small_carrier_incidence_bound {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    (Y : Finset Plane) {D : Finset (Plane × Plane)} (hD : D ⊆ S.offDiag) {t : ℕ}
    (hT : ∀ ab ∈ D, lineOccupancy S (baseCarrier ab) ≤ t) :
    ∑ ab ∈ D, ∑ x ∈ Y, completions P x ab.1 ab.2 ≤ t*∑ l ∈ D.image baseAxis, lineOccupancy Y l := by
  calc
    _ ≤ ∑ ab ∈ D, lineOccupancy Y (baseAxis ab) := sum_le_sum fun _ _ => base_pair_completions_le_axis ..
    _ = _ := group_by_axis Y D
    _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun l _ => Nat.mul_le_mul_right _ (weight_bound hP hSP hD hT l)

/-- The three-base incidence bound for one carrier band, before substituting the
rich-line estimate for its total weight. The hypothesis is ordinary unweighted ST
on subsets of this particular family of perpendicular bisectors. -/
theorem carrier_band_triple_bound {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    (Y : Finset Plane) {D : Finset (Plane × Plane)} (hD : D ⊆ S.offDiag) {t : ℕ}
    (hT : ∀ ab ∈ D, lineOccupancy S (baseCarrier ab) ≤ t) {C : ℝ} (hC : 0 ≤ C)
    (hST : PointLineBound C Y (D.image baseAxis)) :
    (∑ ab ∈ D, ∑ x ∈ Y, (completions P x ab.1 ab.2:ℝ)) ≤
      C*((Y.card:ℝ)^(2/3:ℝ)*(D.card:ℝ)^(2/3:ℝ)*(t:ℝ)^(1/3:ℝ) + (Y.card:ℝ)*t + D.card) := by
  have hmass : ∑ l ∈ D.image baseAxis, (axisWeight D l:ℝ) = D.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f := baseAxis) (fun _ h => mem_image_of_mem _ h)).symm
  have h₁ : ∑ ab ∈ D, ∑ x ∈ Y, completions P x ab.1 ab.2 ≤ ∑ ab ∈ D, lineOccupancy Y (baseAxis ab) :=
    sum_le_sum fun _ _ => base_pair_completions_le_axis ..
  rw [group_by_axis] at h₁
  have h₂ := weighted_line_incidence_bound Y (D.image baseAxis) hC hST (axisWeight D)
    (fun l _ => weight_bound hP hSP hD hT l)
  rw [hmass] at h₂
  exact le_trans (by exact_mod_cast h₁) h₂

end
end ErdosPinnedDistances
