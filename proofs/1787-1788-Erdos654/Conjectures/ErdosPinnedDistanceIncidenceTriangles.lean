import Conjectures.ErdosPinnedDistanceIncidenceST
import Mathlib.Geometry.Euclidean.Sphere.Basic

/-! Local three-base counts and collisions at intersections of rich carriers. -/

namespace ErdosPinnedDistances
open Finset AffineSubspace EuclideanGeometry
noncomputable section
open Classical

/-- Ordered good quadruples whose pin belongs to `Y` and all three bases belong to `S`. -/
def localThreeBaseCount (P Y S : Finset Plane) : ℕ :=
  ∑ x ∈ Y, ∑ a ∈ S, ∑ b ∈ S, (S.filter (GoodTriple P x a b)).card

/-- Sites common to at least two of the specified carriers. -/
def sharedCarrierSites (S : Finset Plane) (L : Finset (AffineSubspace ℝ Plane)) :=
  S.filter fun z => ∃ q ∈ L.offDiag, z ∈ q.1 ∧ z ∈ q.2

theorem shared_carrier_sites_bound (S : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
    (hL : ProperLineFamily L) : (sharedCarrierSites S L).card ≤ L.card^2 := by
  let T := sharedCarrierSites S L
  have H (z) (hz : z ∈ T) : ∃ q ∈ L.offDiag, z ∈ q.1 ∧ z ∈ q.2 := (mem_filter.mp hz).2
  let tag (z : Plane) := if hz : z ∈ T then Classical.choose (H z hz) else (⊥,⊥)
  have tag_spec (z) (hz : z ∈ T) : tag z ∈ L.offDiag ∧ z ∈ (tag z).1 ∧ z ∈ (tag z).2 := by
    simpa [tag,hz] using Classical.choose_spec (H z hz)
  calc
    T.card ≤ L.offDiag.card := by
      apply card_le_card_of_injOn tag (fun z hz => (tag_spec z hz).1)
      intro z hz w hw ht
      obtain ⟨hs,ha,hb⟩ := tag_spec z hz
      obtain ⟨_,hc,hd⟩ := tag_spec w hw
      rw [← ht] at hc hd
      obtain ⟨hl,hm,hn⟩ := mem_offDiag.mp hs
      obtain ⟨a,b,_,he⟩ := hL _ hl
      obtain ⟨c,d,_,he'⟩ := hL _ hm
      rw [he] at ha hc; rw [he'] at hb hd
      by_contra hne
      exact hn (he.trans ((affineSpan_pair_eq_of_mem_of_mem_of_ne ha hc hne).symm.trans
        ((affineSpan_pair_eq_of_mem_of_mem_of_ne hb hd hne).trans he'.symm)))
    _ ≤ _ := by simp [offDiag_card,pow_two]

private theorem distinct_sides {P : Finset Plane} {x a b c : Plane} (h : GoodTriple P x a b c) :
    baseCarrier (a,b) ≠ baseCarrier (a,c) := by
  intro he
  have hcos : Cospherical ({a,b,c} : Set Plane) := by
    refine ⟨x,dist x a,?_⟩; intro z hz
    rcases hz with rfl | rfl | hz
    · exact dist_comm ..
    · rw [dist_comm]; exact h.equal_distances.1.symm
    · rw [Set.mem_singleton_iff.mp hz,dist_comm]; exact h.equal_distances.2.symm
  have hc : c ∈ baseCarrier (a,b) := by rw [he]; exact right_mem_affineSpan_pair ..
  have hcol := collinear_insert_of_mem_affineSpan_pair hc
  have hs : ({c,a,b} : Set Plane) = {a,b,c} := by ext z; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
  exact affineIndependent_iff_not_collinear_set.mp (hcos.affineIndependent_of_ne h.1 h.2.1 h.2.2.1) (hs ▸ hcol)

/-- A triangle either has one of the two sides at its first base outside `L`, or its
first base lies on two distinct carriers from `L`. -/
private theorem triangle_carrier_alternative {P S : Finset Plane} {L : Finset (AffineSubspace ℝ Plane)}
    {x a b c : Plane} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (h : GoodTriple P x a b c) :
    (a,b) ∈ S.offDiag.filter (fun ab => baseCarrier ab ∉ L) ∨
    (a,c) ∈ S.offDiag.filter (fun ab => baseCarrier ab ∉ L) ∨ a ∈ sharedCarrierSites S L := by
  by_cases hab : baseCarrier (a,b) ∈ L
  · by_cases hac : baseCarrier (a,c) ∈ L
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨ha,(baseCarrier (a,b),baseCarrier (a,c)),mem_offDiag.mpr ⟨hab,hac,distinct_sides h⟩,
        left_mem_affineSpan_pair ..,left_mem_affineSpan_pair ..⟩))
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hc,h.2.1⟩,hac⟩))
  · exact Or.inl (mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hb,h.1⟩,hab⟩)

/-- The large-carrier term in the local three-base count is at most twice the number
of pins times the number of ordered pairs of large carriers. -/
theorem local_three_base_carrier_split (P Y S : Finset Plane) (hSP : S ⊆ P)
    (L : Finset (AffineSubspace ℝ Plane)) (hL : ProperLineFamily L) :
    localThreeBaseCount P Y S ≤ 2*(∑ ab ∈ S.offDiag.filter (fun ab => baseCarrier ab ∉ L),
      ∑ x ∈ Y, completions P x ab.1 ab.2) + 2*Y.card*L.card^2 := by
  let D := S.offDiag.filter (fun ab => baseCarrier ab ∉ L)
  let T := sharedCarrierSites S L
  let f (x a b c) : ℕ := if GoodTriple P x a b c then 1 else 0
  have comp (x a b) : ∑ c ∈ S, f x a b c ≤ completions P x a b := by
    rw [← card_filter]; exact card_le_card (filter_subset_filter _ hSP)
  have symmetry (x a b c) : f x a b c = f x a c b := by
    have H : GoodTriple P x a b c ↔ GoodTriple P x a c b := ⟨fun h => h.swap_last,fun h => h.swap_last⟩
    simp [f,H]
  have per (x a) (ha : a ∈ S) : (∑ b ∈ S, ∑ c ∈ S, f x a b c) ≤
      2*(∑ b ∈ S, if (a,b) ∈ D then completions P x a b else 0) + (if a ∈ T then 2 else 0) := by
    by_cases hT : a ∈ T
    · have hp : ∑ b ∈ S, ∑ c ∈ S, f x a b c ≤ 2 := by
        apply (sum_le_sum fun b _ => comp x a b).trans
        apply (sum_le_sum_of_subset (f := completions P x a) hSP).trans
        rw [pin_base_multiplicity]; split <;> omega
      simp only [hT,ite_true]; omega
    · let g (b c) := if (a,b) ∈ D then f x a b c else 0
      have step (b) (hb : b ∈ S) (c) (hc : c ∈ S) : f x a b c ≤ g b c + g c b := by
        by_cases H : GoodTriple P x a b c
        · rcases triangle_carrier_alternative (L := L) ha hb hc H with h | h | h
          · change (a,b) ∈ D at h; simp only [g,h,ite_true]; omega
          · change (a,c) ∈ D at h; rw [symmetry x a b c]; simp only [g,h,ite_true]; omega
          · exact False.elim (hT h)
        · simp [f,H]
      have hg (b) : ∑ c ∈ S, g b c ≤ (if (a,b) ∈ D then completions P x a b else 0) := by
        by_cases h : (a,b) ∈ D <;> simp [g,h,comp]
      calc
        _ ≤ ∑ b ∈ S, ∑ c ∈ S, (g b c + g c b) := sum_le_sum fun b hb => sum_le_sum fun c hc => step b hb c hc
        _ = 2*(∑ b ∈ S, ∑ c ∈ S, g b c) := by
          simp_rw [sum_add_distrib]; rw [sum_comm (f := fun b c => g c b)]; omega
        _ ≤ _ := by simp only [hT,ite_false,add_zero]; exact Nat.mul_le_mul_left 2 (sum_le_sum fun b _ => hg b)
  have hD : ∀ ab ∈ D, ab ∈ S ×ˢ S := fun ab h =>
    mem_product.mpr ⟨(mem_offDiag.mp (mem_filter.mp h).1).1,(mem_offDiag.mp (mem_filter.mp h).1).2.1⟩
  have perSum (x) : ∑ a ∈ S, ∑ b ∈ S, (if (a,b) ∈ D then completions P x a b else 0) =
      ∑ ab ∈ D, completions P x ab.1 ab.2 := by
    rw [← sum_product',← sum_filter]
    congr 1; ext z; simp only [mem_filter]; exact and_iff_right_of_imp (hD z)
  have hTsub : T ⊆ S := filter_subset ..
  have hshared : ∑ a ∈ S, (if a ∈ T then 2 else 0 : ℕ) = 2*T.card := by
    rw [← sum_filter]; simp [filter_mem_eq_inter,inter_eq_right.mpr hTsub,mul_comm]
  calc
    _ = ∑ x ∈ Y, ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, f x a b c := by simp only [localThreeBaseCount,f,card_filter]
    _ ≤ ∑ x ∈ Y, ∑ a ∈ S, (2*(∑ b ∈ S, if (a,b) ∈ D then completions P x a b else 0) + (if a ∈ T then 2 else 0)) :=
      sum_le_sum fun x _ => sum_le_sum fun a ha => per x a ha
    _ = 2*(∑ ab ∈ D, ∑ x ∈ Y, completions P x ab.1 ab.2) + 2*Y.card*T.card := by
      simp_rw [sum_add_distrib,← mul_sum,perSum,hshared]; rw [sum_comm (s := Y) (t := D)]; simp; ring
    _ ≤ _ := by gcongr; exact shared_carrier_sites_bound S L hL

end
end ErdosPinnedDistances
