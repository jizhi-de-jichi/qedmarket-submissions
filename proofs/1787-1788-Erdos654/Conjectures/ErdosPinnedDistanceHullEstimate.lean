import Conjectures.ErdosPinnedDistanceHullMoments
import Conjectures.ErdosPinnedDistanceHullComplexity

/-! The double-sampling conflict moments for the actual farthest-site cells. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset Set
noncomputable section
open Classical

def regularPieces (P : Finset Plane) (K : ℝ) (S : Finset Plane) : Finset Piece :=
  if NoThreeCollinear S then piecesOf P K S else ∅

theorem noThree_subset {R S : Finset Plane} (h : NoThreeCollinear S) (hR : R ⊆ S) :
    NoThreeCollinear R :=
  fun a ha b hb c hc => h a (hR ha) b (hR hb) c (hR hc)

theorem noFour_subset {R S : Finset Plane} (h : NoFourCocircular S) (hR : R ⊆ S) :
    NoFourCocircular R := fun x r => (Finset.card_le_card (filter_subset_filter _ hR)).trans (h x r)

/-- Averaging k-th powers of the conflict fractions of full-sample pieces costs
at most 152·4⁷·k!/(m+1)^k times the expected half-sample hull size. -/
theorem farthest_sample_moment (P : Finset Plane) (K : ℝ) (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K)
    (hc : NoFourCocircular P) (hx : Set.InjOn (fun p : Plane => p 0) (P : Set Plane))
    (hy : Set.InjOn (fun p : Plane => p 1) (P : Set Plane)) (m k : ℕ)
    (hm : 14 ≤ m) (hn : 2*m ≤ P.card) :
    (∑ F ∈ P.powersetCard (2*m), ∑ d ∈ regularPieces P K F,
      ((pieceConflicts P d).card / (P.card : ℝ))^k) / (P.card.choose (2*m)) ≤
      (152*4^7*k.factorial / ((m:ℝ)+1)^k) *
        ((∑ R ∈ P.powersetCard m, ((hullVertices R).card : ℝ)) / P.card.choose m) := by
  have avoid (F : Finset Plane) (hF : F ⊆ P) (d : Piece) (hd : d ∈ regularPieces P K F) :
      Disjoint F (pieceConflicts P d) := by
    by_cases h : NoThreeCollinear F
    · exact piece_disjoint (hy.mono hF) (by simpa [regularPieces,h] using hd)
    · simp [regularPieces,h] at hd
  have cert (F : Finset Plane) (_ : F ∈ P.powersetCard (2*m)) (d : Piece)
      (hd : d ∈ regularPieces P K F) : ∃ D ⊆ F, D.card ≤ 7 ∧
        ∀ R ∈ F.powersetCard m, D ⊆ R → d ∈ regularPieces P K R := by
    by_cases h : NoThreeCollinear F
    · obtain ⟨D,hD,hDc,hkeep⟩ := piece_certificate (by simpa [regularPieces,h] using hd :
          d ∈ piecesOf P K F)
      refine ⟨D,hD,by omega,?_⟩
      intro R hR hDR
      have hr := (mem_powersetCard.mp hR).1
      simpa [regularPieces,noThree_subset h hr] using hkeep R hDR hr
    · simp [regularPieces,h] at hd
  have size (R : Finset Plane) (hR : R ∈ P.powersetCard m) :
      ((regularPieces P K R).card : ℝ) ≤ 152*((hullVertices R).card : ℝ) := by
    obtain ⟨hRP,hr⟩ := mem_powersetCard.mp hR
    by_cases h : NoThreeCollinear R
    · simp only [regularPieces,ite_eq_left h]
      exact_mod_cast piecesOf_card hRP hframe h (noFour_subset hc hRP) (by omega)
        (hx.mono hRP) (hy.mono hRP)
    · simp [regularPieces,h]
  have H := full_sample_moment P m k hm hn (regularPieces P K) (pieceConflicts P)
    (fun _ => filter_subset ..) avoid cert
  apply H.trans
  calc
    _ ≤ (4^7*k.factorial / ((m:ℝ)+1)^k) *
        ((∑ R ∈ P.powersetCard m, 152*((hullVertices R).card : ℝ)) / P.card.choose m) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact sum_le_sum size
    _ = _ := by rw [← mul_sum]; ring

end
end HullSampling
end ErdosPinnedDistances
