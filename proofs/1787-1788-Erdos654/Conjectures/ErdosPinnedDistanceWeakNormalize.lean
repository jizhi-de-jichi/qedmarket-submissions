import Conjectures.ErdosPinnedDistanceWeakCounts
import Conjectures.ErdosPinnedDistanceDisks

/-! Crop after normalization at the smallest two-thirds disk. The discarded quadruples have
vanishing density; every disk of half the normalizing radius still contains at most three
quarters of the retained sites. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

def NoThreeMeanGap : Prop :=
  ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ P : Finset Plane, N ≤ P.card → NoThreeCollinear P →
    (1/3+η) * (P.card : ℝ)^2 < totalCount P

/-- Finite configurations retained by the compactness argument. -/
theorem crop_of_no_gap (hn : ¬NoThreeMeanGap) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    ∃ (P A : Finset Plane) (o : Plane) (R : ℝ),
      NoThreeCollinear P ∧ 0 < R ∧ A ⊆ P ∧ A.Nonempty ∧ (nearSamples P A).Nonempty ∧
      (∀ p ∈ A, dist p o ≤ 3*R) ∧
      (∀ z, 4 * ((inDisk A z (R/2)).card) ≤ 3 * A.card) ∧
      (1-t)*2*(A.card : ℝ)^2 ≤ (nearSamples P A).card := by
  unfold NoThreeMeanGap at hn
  push Not at hn
  obtain ⟨N : ℕ,hN⟩ := exists_nat_gt (10000/t)
  obtain ⟨P,hP,hgeo,hD⟩ := hn (t/10000) (max N 3) (by positivity)
  let n := P.card
  have hn₃ : 3 ≤ n := le_trans (le_max_right _ _) hP
  have hnR : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hn₃)
  have hN' : (N:ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hP
  have hBig : 10000 < (n:ℝ)*t := (div_lt_iff₀ ht).mp (hN.trans_le hN')
  have hnSmall := mul_pos hnR (sub_pos.mpr hBig)
  have hExc := exceptionalPairs_le_of_noThree hgeo
  change exceptionalPairs P ≤ 12*(3*totalCount P - (n:ℝ)*(n-1)) at hExc
  change totalCount P ≤ (1/3+t/10000)*(n:ℝ)^2 at hD
  have hdef : (n:ℝ) + exceptionalPairs P ≤ t/100*(n:ℝ)^2 := by nlinarith
  let m := (2*n+2)/3
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hmn : m ≤ n := by dsimp [m]; omega
  obtain ⟨o,R,hR,hcover,hmin⟩ := smallest_covering_disk P m hm hmn
  let A := inDisk P o (3*R)
  have hsub : A ⊆ P := filter_subset ..
  have hmass : 2 * P.card ≤ 3 * (inDisk P o R).card := by change 2*n ≤ _; dsimp [m] at hcover; omega
  have htail := threefold_disk_tail hgeo o R hmass
  have hfar : P \ A = P.filter (fun x => 3*R < dist x o) := by
    ext x; simp [A,inDisk]; tauto
  change (n:ℝ)*(_ : ℝ) ≤ 3*((n:ℝ)+exceptionalPairs P) at htail
  rw [← hfar] at htail
  have hdiff : ((P \ A).card : ℝ) = (n:ℝ) - A.card := by
    rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
  have hsmall : ((P \ A).card : ℝ) ≤ (3*t/100)*n := by
    apply le_of_mul_le_mul_left (a := (n:ℝ)) _ hnR
    nlinarith only [htail,hdef]
  have hA : (8:ℝ)*n ≤ 9*A.card := by
    rw [hdiff] at hsmall
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') hnR.le]
  have hApos : A.Nonempty := card_pos.mp (by exact_mod_cast (show (0:ℝ)<A.card by linarith))
  have hQ := discarded_samples_le hgeo A
  rw [goodSamples_card,quadrupleCount_eq] at hQ
  change 2*((n:ℝ)*(n-1)-exceptionalPairs P) - _ ≤ 8*(n:ℝ)*(P \ A).card at hQ
  have hweight : (1-t)*2*(n:ℝ)^2 ≤ (nearSamples P A).card := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) hnR.le,mul_pos ht (sq_pos_of_pos hnR)]
  have hQpos : (nearSamples P A).Nonempty := by
    apply card_pos.mp
    exact_mod_cast (show (0:ℝ) < (nearSamples P A).card from lt_of_lt_of_le
      (mul_pos (mul_pos (by linarith) (by norm_num)) (sq_pos_of_pos hnR)) hweight)
  refine ⟨P,A,o,R,hgeo,hR,hsub,hApos,hQpos,fun p hp => (mem_filter.mp hp).2,?_,?_⟩
  · intro z
    have htiny : (inDisk P z (R/2)).card < m := by
      by_contra! H
      linarith [hmin z (R/2) H]
    have hsub' : (inDisk A z (R/2)).card ≤ (inDisk P z (R/2)).card :=
      card_le_card (filter_subset_filter _ hsub)
    have hnum : 3*(inDisk A z (R/2)).card < 2*n := by dsimp [m] at htiny; omega
    have hA' : 8*n ≤ 9*A.card := by exact_mod_cast hA
    omega
  · have hc : (A.card : ℝ) ≤ n := by exact_mod_cast card_le_card hsub
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)
      (by linarith)) hweight

end
end ErdosPinnedDistances
