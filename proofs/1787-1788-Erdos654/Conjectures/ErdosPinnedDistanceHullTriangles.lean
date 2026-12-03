import Conjectures.ErdosPinnedDistanceHullEstimate
import Conjectures.ErdosPinnedDistanceHullHolder
import Conjectures.ErdosPinnedDistanceQuadruples

/-! Farther-than-sample good pin–base pairs supply complete triples in the conflict set. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset
noncomputable section
open Classical

def tailSites (P S : Finset Plane) (x : Plane) :=
  P.filter (fun a => ∀ s ∈ S, dist x s < dist x a)

def badAt (P : Finset Plane) (x : Plane) : ℕ :=
  ∑ a ∈ P.erase x, if (fiber P x (dist x a)).card = 3 then 0 else 1

theorem bad_sum (P : Finset Plane) : (∑ x ∈ P, (badAt P x : ℝ)) = exceptionalPairs P := by
  unfold badAt exceptionalPairs
  push_cast
  apply sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  split <;> rfl

private theorem local_tail (P S : Finset Plane) {x : Plane} (hs : S.Nonempty)
    {B : Finset Plane} (hB : tailSites P S x ⊆ B) :
    (tailSites P S x).card ≤ badAt P x + ∑ a ∈ B, ∑ b ∈ B, (B.filter (GoodTriple P x a b)).card := by
  let T := tailSites P S x
  let eligible (a : Plane) := (fiber P x (dist x a)).card=3
  let G := T.filter eligible
  let E := T.filter fun a => ¬eligible a
  have hTP : T ⊆ P.erase x := by
    intro z hz
    obtain ⟨hzP,hzF⟩ := mem_filter.mp hz
    obtain ⟨w,hw⟩ := hs
    exact mem_erase_of_ne_of_mem (fun he => by
      have h := hzF w hw; rw [he,dist_self] at h; exact h.not_ge dist_nonneg) hzP
  have hE : E.card ≤ badAt P x := by
    have he : badAt P x = ((P.erase x).filter fun a => ¬eligible a).card := by
      rw [card_eq_sum_ones,sum_filter]
      unfold badAt eligible
      apply sum_congr rfl
      intro a _
      split <;> simp_all
    rw [he]; exact Finset.card_le_card (filter_subset_filter _ hTP)
  have hG (a : Plane) (ha : a ∈ G) : 1 ≤ ∑ b ∈ B, (B.filter (GoodTriple P x a b)).card := by
    obtain ⟨hat,hae⟩ := mem_filter.mp ha
    have hpos : 0 < ∑ b ∈ P, completions P x a b := by
      rw [pin_base_multiplicity,ite_eq_left ⟨hTP hat,hae⟩]; decide
    obtain ⟨b,hb,hb'⟩ := sum_pos_iff.mp hpos
    obtain ⟨c,hc⟩ := card_pos.mp hb'
    obtain ⟨hcP,hg⟩ := mem_filter.mp hc
    obtain ⟨hd₁,hd₂⟩ := GoodTriple.equal_distances hg
    have hmem {w : Plane} (hw : w ∈ P) (he : dist x a = dist x w) : w ∈ B :=
      hB (mem_filter.mpr ⟨hw,fun z hz => ((mem_filter.mp hat).2 z hz).trans_eq he⟩)
    change 0 < ∑ b ∈ B, (B.filter (GoodTriple P x a b)).card
    apply sum_pos_iff.mpr
    exact ⟨b,hmem hb hd₁,card_pos.mpr ⟨c,mem_filter.mpr ⟨hmem hcP hd₂,hg⟩⟩⟩
  have hg : G.card ≤ ∑ a ∈ B, ∑ b ∈ B, (B.filter (GoodTriple P x a b)).card := by
    calc
      _ = ∑ _a ∈ G, 1 := by simp
      _ ≤ ∑ a ∈ G, ∑ b ∈ B, (B.filter (GoodTriple P x a b)).card := sum_le_sum hG
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg ((filter_subset ..).trans hB) (fun _ _ _ => Nat.zero_le _)
  have hc := card_filter_add_card_filter_not (s := T) eligible
  change G.card+E.card=T.card at hc
  change T.card ≤ _
  omega

/-- Partition pins among their covering pieces. Every tail site and its two mates
are in that piece's conflict set. -/
theorem tail_partition (P S : Finset Plane) (K : ℝ) (hs : S.Nonempty)
    (hproj : Set.InjOn (fun p : Plane => p 1) (S : Set Plane))
    (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K) :
    ∃ Y : Piece → Finset Plane, (∀ d, Y d ⊆ P) ∧
      (∑ d ∈ piecesOf P K S, (Y d).card) = P.card ∧
      (∑ x ∈ P, (tailSites P S x).card) ≤ (∑ x ∈ P, badAt P x) +
        ∑ d ∈ piecesOf P K S, ∑ x ∈ Y d, ∑ a ∈ pieceConflicts P d, ∑ b ∈ pieceConflicts P d,
          ((pieceConflicts P d).filter (GoodTriple P x a b)).card := by
  let cover (x : Plane) (hx : x ∈ P) := pieces_cover P S K hproj hs hx (hframe _ hx).1 (hframe _ hx).2
  let assign (x : Plane) : Piece := if h : x ∈ P then (cover x h).choose else ⟨0,∅⟩
  have hcov (x : Plane) (hx : x ∈ P) : assign x ∈ piecesOf P K S ∧ x ∈ (assign x).pins := by
    simpa only [assign,dite_eq_left hx] using (cover x hx).choose_spec
  let Y (d : Piece) := P.filter (assign · = d)
  let W (d : Piece) (x : Plane) := ∑ a ∈ pieceConflicts P d, ∑ b ∈ pieceConflicts P d,
    ((pieceConflicts P d).filter (GoodTriple P x a b)).card
  refine ⟨Y,fun _ => filter_subset ..,(card_eq_sum_card_fiberwise (fun x hx => (hcov x hx).1)).symm,?_⟩
  have hlocal (x : Plane) (hx : x ∈ P) : (tailSites P S x).card ≤ badAt P x + W (assign x) x := by
    apply local_tail P S hs
    obtain ⟨_,u,hu,i,_,j,_,he⟩ := piece_data (hcov x hx).1
    intro a ha
    obtain ⟨haP,hfar⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨haP,x,(hcov x hx).2,by rw [← he]; exact hfar u hu⟩
  have hsum : (∑ x ∈ P, W (assign x) x) = ∑ d ∈ piecesOf P K S, ∑ x ∈ Y d, W d x := by
    symm
    calc
      _ = ∑ d ∈ piecesOf P K S, ∑ x ∈ Y d, W (assign x) x := by
        apply sum_congr rfl fun d _ => sum_congr rfl fun x hx => ?_
        rw [(mem_filter.mp hx).2]
      _ = _ := sum_fiberwise_of_maps_to (fun x hx => (hcov x hx).1) _
  exact (sum_le_sum hlocal).trans_eq (by rw [sum_add_distrib,hsum])

end
end HullSampling
end ErdosPinnedDistances
