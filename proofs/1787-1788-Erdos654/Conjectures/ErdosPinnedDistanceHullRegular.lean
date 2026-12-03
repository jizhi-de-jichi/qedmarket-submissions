import Conjectures.ErdosPinnedDistanceHullSampling
import Conjectures.ErdosPinnedDistances

/-! The fraction of nonregular uniform subsets is negligible for sparse carrier lines. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset Set
noncomputable section
open Classical

/-- If no line has more than s sites, at most O(k³s/n) of the k-subsets have
a collinear triple. The precise finite bound keeps the falling factorial denominator. -/
theorem irregular_subsets (P : Finset Plane) (s k : ℕ) (hk : 3 ≤ k)
    (hs : ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
      (P.filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s) :
    ((P.powersetCard k).filter (fun R => ¬NoThreeCollinear R)).card ≤
      P.card^2*s*(P.card-3).choose (k-3) := by
  let F := P.powersetCard k
  let C (a b : Plane) := (P.filter (fun c => Collinear ℝ ({a,b,c} : Set Plane)))
    |>.filter (fun c => a ≠ b ∧ a ≠ c ∧ b ≠ c)
  let U (a b c : Plane) := F.filter (fun R => ({a,b,c} : Finset Plane) ⊆ R)
  let V (a b : Plane) := (C a b).biUnion (U a b)
  have hbad : F.filter (fun R => ¬NoThreeCollinear R) ⊆ P.biUnion (fun a => P.biUnion (V a)) := by
    intro R hR
    obtain ⟨hR,hN⟩ := mem_filter.mp hR
    have hRP := (mem_powersetCard.mp hR).1
    unfold NoThreeCollinear at hN
    push Not at hN
    obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,hline⟩ := hN
    refine mem_biUnion.mpr ⟨a,hRP ha,mem_biUnion.mpr ⟨b,hRP hb,mem_biUnion.mpr ⟨c,?_,?_⟩⟩⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hRP hc,hline⟩,hab,hac,hbc⟩
    · exact mem_filter.mpr ⟨hR,insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))⟩
  have hC (a : Plane) (ha : a ∈ P) (b : Plane) (hb : b ∈ P) : (C a b).card ≤ s := by
    by_cases he : a = b
    · simp [C,he]
    · exact (Finset.card_le_card (filter_subset ..)).trans (hs a ha b hb he)
  have hV (a : Plane) (ha : a ∈ P) (b : Plane) (hb : b ∈ P) :
      (V a b).card ≤ s*(P.card-3).choose (k-3) := by
    have hU (c : Plane) (hc : c ∈ C a b) : (U a b c).card = (P.card-3).choose (k-3) := by
      obtain ⟨hmem,hab,hac,hbc⟩ := mem_filter.mp hc
      have hcP := (mem_filter.mp hmem).1
      have hcard : ({a,b,c} : Finset Plane).card = 3 := by simp [hab,hac,hbc]
      exact (card_filter_powersetCard_subset {a,b,c} P k
        (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hcP))) (hcard ▸ hk)).trans (by rw [hcard])
    calc
      _ ≤ ∑ c ∈ C a b, (U a b c).card := card_biUnion_le
      _ = (C a b).card*(P.card-3).choose (k-3) := by rw [sum_congr rfl hU]; simp
      _ ≤ _ := Nat.mul_le_mul_right _ (hC a ha b hb)
  calc
    _ ≤ _ := (Finset.card_le_card hbad).trans card_biUnion_le
    _ ≤ ∑ a ∈ P, ∑ b ∈ P, (V a b).card := sum_le_sum fun _ _ => card_biUnion_le
    _ ≤ ∑ _a ∈ P, ∑ _b ∈ P, s*(P.card-3).choose (k-3) :=
      sum_le_sum fun a ha => sum_le_sum (hV a ha)
    _ = _ := by simp; ring

theorem irregular_fraction (P : Finset Plane) (s k : ℕ) (hk : 3 ≤ k) (hn : k ≤ P.card)
    (hs : ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
      (P.filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s) :
    (((P.powersetCard k).filter (fun R => ¬NoThreeCollinear R)).card : ℝ) /
      (P.card.choose k) ≤
      ((P.card:ℝ)^2*s*(k.choose 3)) / P.card.choose 3 := by
  have h := irregular_subsets P s k hk hs
  have hc : ((P.card.choose k : ℕ) : ℝ) * k.choose 3 =
      (P.card.choose 3 : ℝ)*(P.card-3).choose (k-3) := by exact_mod_cast Nat.choose_mul hk
  have h₁ : (0:ℝ) < P.card.choose k := by exact_mod_cast Nat.choose_pos hn
  have h₂ : (0:ℝ) < P.card.choose 3 := by exact_mod_cast Nat.choose_pos (hk.trans hn)
  apply (div_le_div_iff₀ h₁ h₂).mpr
  have h' : (((P.powersetCard k).filter (fun R => ¬NoThreeCollinear R)).card : ℝ) ≤
      (P.card:ℝ)^2*s*(P.card-3).choose (k-3) := by exact_mod_cast h
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h' h₂.le
    _ = _ := by linear_combination (-(P.card:ℝ)^2*s)*hc

end
end HullSampling
end ErdosPinnedDistances
