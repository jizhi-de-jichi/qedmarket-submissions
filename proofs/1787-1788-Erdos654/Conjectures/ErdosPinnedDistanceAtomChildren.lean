import Conjectures.ErdosPinnedDistances

/-! An explicit boundary-error estimate for conditioning inside a child disk. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

private def badAt (P : Finset Plane) (x a : Plane) : ℝ :=
  if (fiber P x (dist x a)).card = 3 then 0 else 1

/-- A child radius class can lose its third member only across the specified boundary.
For each pin a boundary site affects at most three bases, by the circle cap. -/
theorem child_exceptionalPairs_le {P Q H : Finset Plane} (hg : NoFourCocircular P)
    (hQ : Q ⊆ P) (hH : ∀ x ∈ Q, ∀ a ∈ Q.erase x, fiber P x (dist x a) ⊆ Q ∪ H) :
    exceptionalPairs Q ≤ exceptionalPairs P + 3 * Q.card * H.card := by
  have point {x a : Plane} (hx : x ∈ Q) (ha : a ∈ Q.erase x) :
      badAt Q x a ≤ badAt P x a + ∑ y ∈ H, (if dist x a = dist x y then (1:ℝ) else 0) := by
    have hn : 0 ≤ ∑ y ∈ H, (if dist x a = dist x y then (1:ℝ) else 0) :=
      sum_nonneg fun _ _ => by positivity
    by_cases hP3 : (fiber P x (dist x a)).card = 3
    · by_cases hmeet : ∃ y ∈ H, dist x a = dist x y
      · obtain ⟨y,hy,he⟩ := hmeet
        have h1 := single_le_sum (s := H)
          (f := fun z => if dist x a = dist x z then (1:ℝ) else 0)
          (fun z _ => by positivity) hy
        have hi : (if dist x a = dist x y then (1:ℝ) else 0) = 1 := by simp [he]
        rw [hi] at h1
        unfold badAt
        split_ifs <;> linarith
      · have hF : fiber Q x (dist x a) = fiber P x (dist x a) := by
          ext y
          simp only [fiber,mem_filter,mem_erase]
          constructor
          · rintro ⟨⟨hne,hm⟩,hd⟩; exact ⟨⟨hne,hQ hm⟩,hd⟩
          · rintro ⟨⟨hne,hm⟩,hd⟩
            have ht := hH x hx a ha (show y ∈ fiber P x (dist x a) from
              mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hm⟩,hd⟩)
            exact ⟨⟨hne,(mem_union.mp ht).resolve_right (fun hy => hmeet ⟨y,hy,hd.symm⟩)⟩,hd⟩
        simp [badAt,hF,hP3]
    · unfold badAt; split_ifs <;> linarith
  have cost {x : Plane} (y : Plane) :
      (∑ a ∈ Q.erase x, if dist x a = dist x y then (1:ℝ) else 0) ≤ 3 := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_one]
    exact_mod_cast (card_le_card (show (Q.erase x).filter (fun a => dist x a = dist x y) ⊆
      fiber P x (dist x y) from filter_subset_filter _ (erase_subset_erase x hQ))).trans
      (fiber_card_le_three hg x (dist x y))
  have row (x : Plane) (hx : x ∈ Q) :
      ∑ a ∈ Q.erase x, badAt Q x a ≤ ∑ a ∈ P.erase x, badAt P x a + 3 * H.card := by
    calc
      _ ≤ ∑ a ∈ Q.erase x, (badAt P x a + ∑ y ∈ H, if dist x a = dist x y then (1:ℝ) else 0) :=
        sum_le_sum fun a ha => point hx ha
      _ = (∑ a ∈ Q.erase x, badAt P x a) + ∑ y ∈ H, ∑ a ∈ Q.erase x, if dist x a = dist x y then (1:ℝ) else 0 := by
        rw [sum_add_distrib, sum_comm (s := Q.erase x) (t := H)]
      _ ≤ _ := by
        apply add_le_add
        · exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase x hQ) (fun a _ _ => by unfold badAt; positivity)
        · exact (sum_le_sum fun y (_ : y ∈ H) => cost y).trans (by simp; ring_nf; rfl)
  change (∑ x ∈ Q, ∑ a ∈ Q.erase x, badAt Q x a) ≤ (∑ x ∈ P, ∑ a ∈ P.erase x, badAt P x a) + _
  calc
    _ ≤ ∑ x ∈ Q, ((∑ a ∈ P.erase x, badAt P x a) + 3 * H.card) := sum_le_sum row
    _ = (∑ x ∈ Q, ∑ a ∈ P.erase x, badAt P x a) + 3 * Q.card * H.card := by
      rw [sum_add_distrib]; simp; ring
    _ ≤ _ := by
      apply add_le_add_left
      apply sum_le_sum_of_subset_of_nonneg hQ
      exact fun x _ _ => sum_nonneg fun a _ => by unfold badAt; positivity

/-- In a disk of radius r every mate of a pin and base in that disk lies within 3r.
Only sites in the intervening annulus can spoil a radius class of the child. -/
theorem disk_child_exceptionalPairs (P : Finset Plane) (hg : NoFourCocircular P)
    (z : Plane) (r : ℝ) :
    let Q := P.filter (fun x => dist x z ≤ r)
    let H := P.filter (fun x => r < dist x z ∧ dist x z ≤ 3*r)
    exceptionalPairs Q ≤ exceptionalPairs P + 3 * Q.card * H.card := by
  dsimp only
  apply child_exceptionalPairs_le hg (filter_subset _ _)
  intro x hx a ha y hy
  obtain ⟨_,hxz⟩ := mem_filter.mp hx
  obtain ⟨_,haz⟩ := mem_filter.mp (mem_of_mem_erase ha)
  obtain ⟨hyP,hd⟩ := mem_filter.mp hy
  have hyd : dist y z ≤ 3*r := by
    have h := dist_triangle y x z
    have h' := dist_triangle x z a
    rw [dist_comm y x, hd] at h
    rw [dist_comm z a] at h'
    linarith
  by_cases he : dist y z ≤ r
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_of_mem_erase hyP,he⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_of_mem_erase hyP,lt_of_not_ge he,hyd⟩)

end
end ErdosPinnedDistances
