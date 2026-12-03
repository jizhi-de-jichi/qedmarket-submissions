import Conjectures.ErdosPinnedDistanceCarrierRetention
import Conjectures.ErdosPinnedDistanceCarrierFlags
import Conjectures.ErdosPinnedDistanceIncidenceCoincidences

/-! Concrete counting bound for wholly unmarked good circles with a specified rich side. -/

namespace ErdosPinnedDistances
open Finset AffineSubspace
noncomputable section
open Classical

def unmarkedSample {ι : Type*} (P : Finset Plane) (assign : Plane → Option ι) (q : SamplePoint) :=
  ¬(markedBases assign (fiber P q.1 (dist q.1 q.2.1))).Nonempty

def richUnmarked (P : Finset Plane) (R t : ℝ) (K : ℕ) :=
  let L := largeCarriers P R
  let assign := siteAssignment P L (retainedCarriers P L t)
  (goodSamples P).filter fun q => unmarkedSample P assign q ∧ K < lineOccupancy P (baseAxis (q.2.1,q.2.2.1))

private theorem count_side (P : Finset Plane) (D : Plane → Finset (Plane × Plane))
    (hD : ∀ x, D x ⊆ P ×ˢ P) :
    ((goodSamples P).filter fun q => (q.2.1,q.2.2.1) ∈ D q.1).card =
      ∑ x ∈ P, ∑ ab ∈ D x, completions P x ab.1 ab.2 := by
  unfold goodSamples
  rw [filter_filter,card_filter]
  simp only [sum_product]
  apply sum_congr rfl; intro x _
  have eq : (P ×ˢ P).filter (fun ab => ab ∈ D x) = D x := by
    ext ab; exact mem_filter.trans (and_iff_right_of_imp (fun h => hD x h))
  conv_rhs => rw [← eq]
  rw [sum_filter,sum_product]
  apply sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : (a,b) ∈ D x
  · simp only [h,and_true,ite_true,completions,card_filter]
  · simp [h]

private theorem count_shared (P T : Finset Plane) :
    ((goodSamples P).filter fun q => q.1 ∈ T ∨ q.2.1 ∈ T ∨ q.2.2.1 ∈ T ∨ q.2.2.2 ∈ T).card =
      quadruplesMeeting P T := by
  unfold goodSamples quadruplesMeeting
  rw [filter_filter,card_filter]
  simp only [sum_product,card_filter]

private theorem side_marked {P : Finset Plane} {R t : ℝ} {q : SamplePoint}
    (hq : q ∈ goodSamples P) (hl : baseCarrier (q.2.1,q.2.2.1) ∈ retainedCarriers P (largeCarriers P R) t)
    (ha : q.2.1 ∉ sharedCarrierSites P (largeCarriers P R))
    (hb : q.2.2.1 ∉ sharedCarrierSites P (largeCarriers P R)) :
    ¬unmarkedSample P (siteAssignment P (largeCarriers P R) (retainedCarriers P (largeCarriers P R) t)) q := by
  let l := baseCarrier (q.2.1,q.2.2.1)
  have h := (mem_filter.mp hq).2
  have a := goodSamples_coord_mem hq 1
  have b := goodSamples_coord_mem hq 2
  have m₁ : q.2.1 ∈ exclusiveSites P (largeCarriers P R) l :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨a,left_mem_affineSpan_pair ..⟩,ha⟩
  have m₂ : q.2.2.1 ∈ exclusiveSites P (largeCarriers P R) l :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨b,right_mem_affineSpan_pair ..⟩,hb⟩
  let I := retainedCarriers P (largeCarriers P R) t
  have sub : I ⊆ largeCarriers P R := filter_subset ..
  have aa := (assigned_iff sub q.2.1 l).mpr ⟨hl,m₁⟩
  have ab := (assigned_iff sub q.2.2.1 l).mpr ⟨hl,m₂⟩
  intro hu; apply hu
  refine ⟨q.2.1,mem_filter.mpr ⟨h.2.2.2 ▸ by simp,l,aa,q.2.2.1,h.2.2.2 ▸ by simp,h.1.symm,ab⟩⟩

theorem rich_unmarked_bound {P : Finset Plane} (hP : NoFourCocircular P)
    (R t : ℝ) (K s : ℕ) (hmax : ∀ a b : Plane, a≠b → (P.filter fun z => z ∈ line[ℝ,a,b]).card ≤ s) :
    ((richUnmarked P R t K).card : ℝ) ≤ sideCount P P (collisionPairs P K R) +
      8*P.card*(sharedCarrierSites P (largeCarriers P R)).card +
      P.card*((heavyDirections P (largeCarriers P R) t).card:ℝ)*s := by
  let L := largeCarriers P R
  let T := sharedCarrierSites P L
  let V := heavyDirections P L t
  let G := goodSamples P
  let A := G.filter fun q => (q.2.1,q.2.2.1) ∈ collisionPairs P K R
  let B := G.filter fun q => q.1 ∈ T ∨ q.2.1 ∈ T ∨ q.2.2.1 ∈ T ∨ q.2.2.2 ∈ T
  let C := G.filter fun q => (q.2.1,q.2.2.1) ∈ reflectedInDirections P q.1 V
  have cover : richUnmarked P R t K ⊆ A ∪ B ∪ C := by
    intro q hq
    obtain ⟨hg,hu,hrich⟩ := mem_filter.mp hq
    have h := (mem_filter.mp hg).2
    have hab : (q.2.1,q.2.2.1) ∈ P.offDiag :=
      mem_offDiag.mpr ⟨goodSamples_coord_mem hg 1,goodSamples_coord_mem hg 2,h.1⟩
    let l := baseCarrier (q.2.1,q.2.2.1)
    simp only [mem_union]
    by_cases small : (lineOccupancy P l : ℝ) < R
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨hg,mem_filter.mpr ⟨hab,hrich.le,small⟩⟩))
    have hl : l ∈ L := mem_filter.mpr ⟨mem_image_of_mem _ hab,le_of_not_gt small⟩
    by_cases ha : q.2.1 ∈ T
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨hg,Or.inr (Or.inl ha)⟩))
    by_cases hb : q.2.2.1 ∈ T
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨hg,Or.inr (Or.inr (Or.inl hb))⟩))
    by_cases hd : l.direction ∈ V
    · exact Or.inr (mem_filter.mpr ⟨hg,mem_filter.mpr ⟨hab,h.equal_distances.1,hd⟩⟩)
    exact (side_marked hg (mem_filter.mpr ⟨hl,hd⟩) ha hb hu).elim
  have counts := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have off (ab : Plane × Plane) (h : ab ∈ P.offDiag) : ab ∈ P ×ˢ P :=
    mem_product.mpr ⟨(mem_offDiag.mp h).1,(mem_offDiag.mp h).2.1⟩
  have aeq : (A.card : ℝ) = sideCount P P (collisionPairs P K R) := by
    change (((G.filter _).card : ℕ) : ℝ) = _
    rw [count_side P (fun _ => collisionPairs P K R) (fun _ _ h => off _ (mem_filter.mp h).1),sum_comm]
    simp [sideCount]
  have bbound : B.card ≤ 8*P.card*T.card := (count_shared P T).trans_le (quadruples_meeting_bound P T)
  have cbound : C.card ≤ P.card*(V.card*s) := by
    rw [show C.card = _ from count_side P (fun x => reflectedInDirections P x V)
      (fun _ _ h => off _ (mem_filter.mp h).1)]
    apply le_trans _ (removed_orientation_incidences hP (Subset.rfl : P ⊆ P) P V hmax)
    apply sum_le_sum; intro x _
    rw [card_eq_sum_ones]
    apply sum_le_sum; intro ab _
    rw [completions_eq]; split <;> omega
  have bound : (A.card:ℝ) + B.card + C.card ≤ (A.card:ℝ) + 8*P.card*T.card + P.card*(V.card*s) := by exact_mod_cast Nat.add_le_add (Nat.add_le_add_left bbound A.card) cbound
  change _ ≤ sideCount P P (collisionPairs P K R) + 8*P.card*T.card + P.card*(V.card:ℝ)*s
  rw [← aeq]
  exact (by exact_mod_cast counts : ((richUnmarked P R t K).card:ℝ) ≤ _).trans (bound.trans_eq (by ring))

end
end ErdosPinnedDistances
