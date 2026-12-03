import Conjectures.ErdosPinnedDistanceHullSampling
import Conjectures.ErdosPinnedDistances

/-! Farthest ranks in uniform subsets, with an explicit lower bound in the presence of ties. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset
noncomputable section
open Classical

/-- The top l ranks, breaking ties arbitrarily. -/
private theorem highest_sites {α : Type*} (P : Finset α) (f : α → ℝ) (l : ℕ) (hl : l ≤ P.card) :
    ∃ T ⊆ P, T.card=l ∧ ∀ a ∈ T, ∀ b ∈ P, b ∉ T → f b ≤ f a := by
  obtain ⟨T,hT,hmax⟩ := (P.powersetCard l).exists_max_image (fun U => ∑ z ∈ U, f z)
    (powersetCard_nonempty.mpr hl)
  obtain ⟨hTP,ht⟩ := mem_powersetCard.mp hT
  refine ⟨T,hTP,ht,?_⟩
  intro a ha b hb hbt
  let T' := insert b (T.erase a)
  have hba : b ∉ T.erase a := fun h => hbt (mem_of_mem_erase h)
  have ht' : T' ∈ P.powersetCard l := mem_powersetCard.mpr
    ⟨insert_subset hb ((erase_subset ..).trans hTP),by have hpos := card_pos.mpr (show T.Nonempty from ⟨a,ha⟩); rw [show T' = _ from rfl,card_insert_of_notMem hba,card_erase_of_mem ha]; omega⟩
  have H := hmax T' ht'
  dsimp [T'] at H
  rw [sum_insert hba] at H
  linarith [sum_erase_add T f ha]

private theorem many_missed_samples {α : Type*} [DecidableEq α] (P T : Finset α) (hT : T ⊆ P)
    (k : ℕ) (hk : 0 < k) (hsmall : 2*k*T.card ≤ P.card) (hn : 0 < P.card) :
    (P.powersetCard k).card ≤ 2*((P.powersetCard k).filter (fun S => Disjoint S T)).card := by
  let F := P.powersetCard k
  let H := F.filter fun S => ¬ Disjoint S T
  have hcover : H ⊆ T.biUnion (fun z => F.filter (z ∈ ·)) := by
    intro S hS
    obtain ⟨hSF,hd⟩ := mem_filter.mp hS
    obtain ⟨z,hzS,hzT⟩ := Finset.not_disjoint_iff.mp hd
    exact mem_biUnion.mpr ⟨z,hzT,mem_filter.mpr ⟨hSF,hzS⟩⟩
  have hrow (z : α) (hz : z ∈ T) : (F.filter (z ∈ ·)).card = (P.card-1).choose (k-1) := by
    have h := card_filter_powersetCard_subset {z} P k (singleton_subset_iff.mpr (hT hz))
      (by simp; omega)
    simpa [F] using h
  have hH : H.card ≤ T.card*((P.card-1).choose (k-1)) := by
    apply (Finset.card_le_card hcover).trans
    apply card_biUnion_le.trans
    simp [sum_congr rfl hrow]
  have hmult : P.card * (P.card-1).choose (k-1) = (P.card.choose k)*k := by
    simpa using (Nat.choose_mul (n := P.card) (k := k) (s := 1) hk).symm
  have h2 : 2*H.card ≤ P.card.choose k := by
    apply le_of_mul_le_mul_right (a := P.card) _ hn
    calc
      _ ≤ 2*(T.card*((P.card-1).choose (k-1)))*P.card := by gcongr
      _ = 2*T.card*(P.card*(P.card-1).choose (k-1)) := by ring
      _ = 2*k*T.card*(P.card.choose k) := by rw [hmult]; ring
      _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right (P.card.choose k) hsmall
  have he := card_filter_add_card_filter_not (s := F) (fun S => Disjoint S T)
  change _ + H.card = F.card at he
  change F.card ≤ 2*(F.filter (fun S => Disjoint S T)).card
  have hfc : F.card = P.card.choose k := card_powersetCard ..
  omega

set_option maxHeartbeats 600000 in
/-- The expected number of ambient sites strictly beyond the farthest sampled radius is
at least (l-3)/2 when at most half the samples can see the top l sites. -/
theorem farthest_rank_lower (P : Finset Plane) (hc : NoFourCocircular P) (x : Plane)
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hlP : l ≤ P.card) (hsmall : 2*k*l ≤ P.card) :
    (l-3)*(P.powersetCard k).card ≤
      2*∑ S ∈ P.powersetCard k, (P.filter (fun z => ∀ s ∈ S, dist x s < dist x z)).card := by
  obtain ⟨T,hTP,hT,hord⟩ := highest_sites P (dist x) l hlP
  obtain ⟨c,hcT,hmin⟩ := T.exists_min_image (dist x) (card_pos.mp (by omega))
  let V := T.filter fun z => dist x c < dist x z
  let E := T.filter fun z => dist x z = dist x c
  have hE : E.card ≤ 3 := (Finset.card_le_card (filter_subset_filter _ hTP)).trans (hc x _)
  have hV : l-3 ≤ V.card := by
    have he : T.filter (fun z => ¬ dist x c < dist x z) = E := by
      apply filter_congr; intro z hz
      exact ⟨fun h => (le_of_not_gt h).antisymm (hmin _ hz),fun h => by simp [h]⟩
    have hc' := card_filter_add_card_filter_not (s := T) (fun z => dist x c < dist x z)
    rw [he] at hc'
    change V.card + E.card = _ at hc'
    omega
  let F := P.powersetCard k
  let H := F.filter (fun S => Disjoint S T)
  have hrow (S : Finset Plane) (hS : S ∈ H) :
      V.card ≤ (P.filter (fun z => ∀ s ∈ S, dist x s < dist x z)).card := by
    obtain ⟨hS,hd⟩ := mem_filter.mp hS
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hzT,hz⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hTP hzT,fun s hs => (hord c hcT s ((mem_powersetCard.mp hS).1 hs)
      (Finset.disjoint_left.mp hd hs)).trans_lt hz⟩
  have hmiss := many_missed_samples P T hTP k hk (by rwa [hT]) (by omega)
  let counts (S : Finset Plane) := (P.filter (fun z => ∀ s ∈ S, dist x s < dist x z)).card
  change F.card ≤ 2*H.card at hmiss
  change ∀ S ∈ H, V.card ≤ counts S at hrow
  change (l-3)*F.card ≤ 2*∑ S ∈ F, counts S
  have hsum : H.card*V.card ≤ ∑ S ∈ H, counts S := by
    simpa using (sum_le_sum hrow : (∑ _S ∈ H, V.card) ≤ ∑ S ∈ H, counts S)
  have hsub : ∑ S ∈ H, counts S ≤ ∑ S ∈ F, counts S :=
    sum_le_sum_of_subset_of_nonneg (show H ⊆ F from filter_subset ..) (fun _ _ _ => Nat.zero_le _)
  calc
    _ ≤ V.card*(2*H.card) := Nat.mul_le_mul hV hmiss
    _ = 2*(H.card*V.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (hsum.trans hsub)

end
end HullSampling
end ErdosPinnedDistances
