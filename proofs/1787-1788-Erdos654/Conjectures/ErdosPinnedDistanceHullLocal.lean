import Conjectures.ErdosPinnedDistanceHullTriangles

/-! Normalized local-triangle counts control the farthest rank of each sampled hull. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset
noncomputable section
open Classical

def LocalTriangleBound (P : Finset Plane) (C : ℝ) : Prop :=
  ∀ Y ⊆ P, ∀ B ⊆ P,
    ((∑ x ∈ Y, ∑ a ∈ B, ∑ b ∈ B, (B.filter (GoodTriple P x a b)).card : ℕ) : ℝ) ≤
      C*((Y.card : ℝ)^(2/3:ℝ)*(B.card:ℝ)^(4/3:ℝ) + (B.card:ℝ)^2 + (P.card:ℝ)^(17/9:ℝ))

def conflictMoment (P : Finset Plane) (K : ℝ) (k : ℕ) (S : Finset Plane) :=
  ∑ d ∈ regularPieces P K S, ((pieceConflicts P d).card/(P.card:ℝ))^k

def tailDensity (P S : Finset Plane) : ℝ :=
  ((∑ x ∈ P, (tailSites P S x).card : ℕ) : ℝ)/(P.card:ℝ)^2

private theorem scaled {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < n) :
    (a^(2/3:ℝ)*b^(4/3:ℝ)+b^2+n^(17/9:ℝ))/n^2 =
      (a/n)^(2/3:ℝ)*(b/n)^(4/3:ℝ)+(b/n)^2+n^(-1/9:ℝ) := by
  rw [Real.div_rpow ha hn.le,Real.div_rpow hb hn.le,div_mul_div_comm,← Real.rpow_add hn,
    div_pow,show (2/3:ℝ)+4/3=2 by norm_num,Real.rpow_two,
    show (-1/9:ℝ) = 17/9-(2:ℕ) by norm_num,Real.rpow_sub_natCast hn.ne']
  ring

theorem local_tail_density (P S : Finset Plane) (K C : ℝ) (hn : 0 < P.card)
    (hS : S ⊆ P) (h3 : 3 ≤ S.card) (hreg : NoThreeCollinear S) (hc : NoFourCocircular P)
    (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K)
    (hx : Set.InjOn (fun p : Plane => p 0) (P : Set Plane))
    (hy : Set.InjOn (fun p : Plane => p 1) (P : Set Plane))
    (hC : 0 ≤ C) (hlocal : LocalTriangleBound P C) :
    tailDensity P S ≤ exceptionalPairs P/(P.card:ℝ)^2 +
      C*((conflictMoment P K 4 S)^(1/3:ℝ) + conflictMoment P K 2 S +
        152*S.card*(P.card:ℝ)^(-1/9:ℝ)) := by
  let D := piecesOf P K S
  let n := (P.card : ℝ)
  have hn' : 0 < n := by dsimp [n]; exact_mod_cast hn
  obtain ⟨Y,hYP,hY,ht⟩ := tail_partition P S K (card_pos.mp (by omega)) (hy.mono hS) hframe
  let a (d : Piece) := (Y d).card/n
  let b (d : Piece) := (pieceConflicts P d).card/n
  have ha (d : Piece) : 0 ≤ a d := by dsimp [a]; positivity
  have hb (d : Piece) : 0 ≤ b d := by dsimp [b]; positivity
  have hmass : ∑ d ∈ D, a d = 1 := by
    dsimp [a]; rw [← sum_div,div_eq_one_iff_eq hn'.ne']
    dsimp [D,n]
    exact_mod_cast hY
  have hhold := fourth_moment_holder D a b (fun d _ => ha d) (fun d _ => hb d)
  rw [hmass,Real.one_rpow,one_mul] at hhold
  have hsize : (D.card:ℝ) ≤ 152*S.card := by
    exact_mod_cast (piecesOf_card hS hframe hreg (noFour_subset hc hS) h3 (hx.mono hS) (hy.mono hS)).trans
      (Nat.mul_le_mul_left _ (show (hullVertices S).card ≤ S.card from Finset.card_le_card (filter_subset ..)))
  let W (d : Piece) : ℕ := ∑ x ∈ Y d, ∑ a ∈ pieceConflicts P d, ∑ b ∈ pieceConflicts P d,
    ((pieceConflicts P d).filter (GoodTriple P x a b)).card
  have bound (d : Piece) : (W d:ℝ)/n^2 ≤ C*((a d)^(2/3:ℝ)*(b d)^(4/3:ℝ) + (b d)^2 + n^(-1/9:ℝ)) := by
    have h := div_le_div_of_nonneg_right (hlocal (Y d) (hYP d) (pieceConflicts P d) (filter_subset ..))
      (sq_nonneg n)
    rw [mul_div_assoc,scaled (Nat.cast_nonneg _) (Nat.cast_nonneg _) hn'] at h
    exact h
  have hreal : tailDensity P S ≤ exceptionalPairs P/n^2 + ∑ d ∈ D, (W d:ℝ)/n^2 := by
    rw [← sum_div,← add_div,← bad_sum]
    apply div_le_div_of_nonneg_right _ (sq_nonneg n)
    exact_mod_cast ht
  have hsum := sum_le_sum (s := D) fun d _ => bound d
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
  have hm (k : ℕ) : conflictMoment P K k S = ∑ d ∈ D, (b d)^k := by
    simp [conflictMoment,regularPieces,hreg,D,b,n]
  rw [hm,hm]
  apply hreal.trans
  apply add_le_add_right
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ hC
  exact add_le_add (add_le_add_left hhold _) (mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg hn'.le _))

end
end HullSampling
end ErdosPinnedDistances
