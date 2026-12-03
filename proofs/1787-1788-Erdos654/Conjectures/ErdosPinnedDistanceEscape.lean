import Conjectures.ErdosPinnedDistanceIncidenceTriangles
import Conjectures.ErdosPinnedDistanceConcentration

/-! Tail control from the local three-base estimate. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

/-- A pin within radius d with a base beyond R+2d has its whole radius class
outside radius R. Count these pin–base pairs using local ordered good quadruples. -/
theorem outside_pair_local_bound (P Y : Finset Plane) {o : Plane} {d R : ℝ} (hd : 0 ≤ d)
    (hY : Y ⊆ P) (hp : ∀ x ∈ Y, dist x o ≤ d) :
    let A := P.filter (fun a => R+2*d < dist a o)
    let S := P.filter (fun b => R < dist b o)
    2*(Y.card : ℝ)*A.card ≤ localThreeBaseCount P Y S + 2*(P.card + exceptionalPairs P) := by
  dsimp only
  let A := P.filter (fun a => R+2*d < dist a o)
  let S := P.filter (fun b => R < dist b o)
  have hAP : A ⊆ P := filter_subset ..
  have hSP : S ⊆ P := filter_subset ..
  have hAS : A ⊆ S := fun a ha => mem_filter.mpr ⟨hAP ha,by linarith [(mem_filter.mp ha).2]⟩
  have mate {x a b : Plane} (hx : x ∈ Y) (ha : a ∈ A) (hb : b ∈ P)
      (h : dist x a = dist x b) : b ∈ S := by
    refine mem_filter.mpr ⟨hb,?_⟩
    have t := dist_triangle a x o
    have u := dist_triangle x o b
    rw [dist_comm a x,h] at t
    rw [dist_comm o b] at u
    linarith [(mem_filter.mp ha).2, hp x hx]
  have localEq {x a : Plane} (hx : x ∈ Y) (ha : a ∈ A) :
      pinBaseWeight P (x,a) = ↑(∑ b ∈ S, (S.filter (GoodTriple P x a b)).card) := by
    unfold pinBaseWeight
    simp only [Nat.cast_sum]
    rw [← sum_subset hSP (f := fun b => (completions P x a b : ℝ)) (by
      intro b hb hbs
      have hem : P.filter (GoodTriple P x a b) = ∅ := filter_eq_empty_iff.mpr
        (fun c _ hg => hbs (mate hx ha hb hg.equal_distances.1))
      simp [completions,hem])]
    apply sum_congr rfl
    intro b _
    have he : S.filter (GoodTriple P x a b) = P.filter (GoodTriple P x a b) := by
      ext c
      simp only [mem_filter]
      exact ⟨fun h => ⟨hSP h.1,h.2⟩,fun h => ⟨mate hx ha h.1 h.2.equal_distances.2,h.2⟩⟩
    rw [he]; rfl
  have H := (pinBase_discrepancy P (Y ×ˢ A) (product_subset_product hY hAP)).2
  rw [sum_product, card_product, Nat.cast_mul] at H
  have cmp : (∑ x ∈ Y, ∑ a ∈ A, pinBaseWeight P (x,a)) ≤ (localThreeBaseCount P Y S : ℝ) := by
    unfold localThreeBaseCount
    push_cast
    apply sum_le_sum
    intro x hx
    calc
      _ = ∑ a ∈ A, ∑ b ∈ S, ((S.filter (GoodTriple P x a b)).card : ℝ) := by
        apply sum_congr rfl; intro a ha; simpa using localEq hx ha
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hAS (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
  change 2*(Y.card : ℝ)*A.card ≤ (localThreeBaseCount P Y S : ℝ) + _
  linarith

end
end ErdosPinnedDistances
