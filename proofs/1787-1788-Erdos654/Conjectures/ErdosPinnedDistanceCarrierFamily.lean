import Conjectures.ErdosPinnedDistanceCarrierEstimate
import Conjectures.ErdosPinnedDistanceCarrierBalance
import Conjectures.ErdosPinnedDistanceCarrierScale

/-! Appendix B for actual Euclidean lines in a no-four-cocircular point set. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

/-- The number of ordered source–target site pairs with a distinct reflected partner on
their target line, including perpendicular source and target lines. -/
def reflectedPartnerCount {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (M : ι → CarrierFrame) (D : κ → CarrierFrame) (A : ι → Finset ℝ) (B : κ → Finset ℝ) : ℝ :=
  ∑ i ∈ I, ∑ x ∈ A i, ∑ j ∈ J, ((reflectedBases (B j) ((D j).projection ((M i).site x))).card : ℝ)

def parallelSourcePairs {ι : Type*} (I : Finset ι) (M : ι → CarrierFrame) :=
  (I ×ˢ I).filter (fun p => (M p.1).parallel (M p.2))

theorem perpendicular_partner_loss {ι κ : Type*} {P : Finset Plane} (hP : NoFourCocircular P)
    (I : Finset ι) (J : Finset κ) (M : ι → CarrierFrame) (D : κ → CarrierFrame)
    (A : ι → Finset ℝ) (B : κ → Finset ℝ) {N : ℝ} (hN : 0 ≤ N)
    (hA : ∀ i ∈ I, ((A i).card : ℝ) ≤ N) (hB : ∀ j ∈ J, ((B j).card : ℝ) ≤ N)
    (targets : Set.InjOn (fun j => (D j).line) (J : Set κ))
    (sites : ∀ j ∈ J, ∀ b ∈ B j, (D j).site b ∈ P) :
    reflectedPartnerCount I J M D A B ≤
      nonperpPartnerCount I J A B (fun i j => (M i).coeff (D j)) (fun i j => (M i).offset (D j)) +
        I.card*N^2 := by
  let cnt := fun (i : ι) x (j : κ) => ((reflectedBases (B j) ((D j).projection ((M i).site x))).card : ℝ)
  let bad := fun (i : ι) (j : κ) => (M i).coeff (D j)=0
  have one (i x) : (∑ j ∈ J, if bad i j then cnt i x j else 0) ≤ N := by
    exact perpendicular_partner_at_pin hP J (M i) D B ((M i).site x) hN hB targets sites
  let reg := fun i x j => if ¬bad i j then cnt i x j else 0
  have per (i) (x) : ∑ j ∈ J, cnt i x j ≤ (∑ j ∈ J, reg i x j) + N := by
    have spl (j) : cnt i x j = reg i x j + (if bad i j then cnt i x j else 0) := by
      by_cases he : bad i j <;> simp [reg,he]
    calc
      _ = (∑ j ∈ J, reg i x j) + ∑ j ∈ J, if bad i j then cnt i x j else 0 := by
        rw [← sum_add_distrib]; exact sum_congr rfl (fun j _ => spl j)
      _ ≤ _ := by linarith only [one i x]
  have sumReg (i) : (∑ x ∈ A i, ∑ j ∈ J, reg i x j) = ∑ j ∈ J, ∑ x ∈ A i,
      (if (M i).coeff (D j) ≠ 0 then ((reflectedBases (B j) ((M i).offset (D j)+(M i).coeff (D j)*x)).card : ℝ) else 0) := by
    rw [sum_comm]
    simp only [reg,bad,cnt,CarrierFrame.project_site,ne_eq]
  have row (i) (hi : i ∈ I) : (∑ x ∈ A i, ∑ j ∈ J, cnt i x j) ≤
      (∑ x ∈ A i, ∑ j ∈ J, reg i x j) + N^2 := by
    have h := sum_le_sum (fun x (_ : x ∈ A i) => per i x)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
    nlinarith only [h,mul_le_mul_of_nonneg_right (hA i hi) hN]
  change (∑ i ∈ I, ∑ x ∈ A i, ∑ j ∈ J, cnt i x j) ≤ _
  apply (sum_le_sum row).trans_eq
  simp only [sum_add_distrib,sumReg,sum_const,nsmul_eq_mul,nonperpPartnerCount]

/-- Explicit finite form of Appendix B. Once source and target site sizes are at most
N, a fixed positive density of reflected partners bounds the number of target lines
by a constant depending only on k, provided the source orientations are diffuse. -/
theorem euclidean_carrier_family_bound {ι κ : Type*} {P : Finset Plane} (hP : NoFourCocircular P)
    (I : Finset ι) (J : Finset κ) (hi : I.Nonempty) (hj : J.Nonempty)
    (M : ι → CarrierFrame) (D : κ → CarrierFrame) (A : ι → Finset ℝ) (B : κ → Finset ℝ)
    (targets : Set.InjOn (fun j => (D j).line) (J : Set κ))
    (sites : ∀ j ∈ J, ∀ b ∈ B j, (D j).site b ∈ P) {N k : ℝ} (hk : 1 ≤ k)
    (hs : 16*(overlapFactor (2*k))^2 ≤ N) (hq : 2*k ≤ J.card)
    (hA : ∀ i ∈ I, ((A i).card : ℝ) ≤ N) (hB : ∀ j ∈ J, ((B j).card : ℝ) ≤ N)
    (hne : ∀ j ∈ J, (B j).Nonempty)
    (few : 4*(overlapFactor (2*k))^2*(parallelSourcePairs I M).card ≤ (I.card : ℝ)^2)
    (dense : N^2*I.card*J.card ≤ k*reflectedPartnerCount I J M D A B) :
    (J.card : ℝ) ≤ 8*(overlapFactor (2*k))^2*(1+(reflectedDoublingFactor (2*k))^2)*
      (16*(overlapFactor (2*k))^2)^3 := by
  have hk' : 1 ≤ 2*k := by linarith
  have hK : 1 ≤ overlapFactor (2*k) := by
    dsimp [overlapFactor]
    linarith only [one_le_pow₀ hk' (n := 4)]
  have hN : 0 < N := by nlinarith only [hs,one_le_pow₀ hK (n := 2)]
  have hnp := perpendicular_partner_loss hP I J M D A B hN.le hA hB targets sites
  let a := fun i j => (M i).coeff (D j)
  let o := fun i j => (M i).offset (D j)
  have raw : N^2*I.card*J.card ≤ 2*k*nonperpPartnerCount I J A B a o := by
    have hlow := mul_le_mul_of_nonneg_left hq (show 0 ≤ N^2*(I.card : ℝ) by positivity)
    have hup := mul_le_mul_of_nonneg_left hnp (show 0 ≤ k by linarith)
    dsimp [a,o]
    nlinarith only [hlow,hup,dense]
  apply bounded_target_count_from_scales (Nat.cast_nonneg _) hk' hK hs
  intro t ht
  apply reflected_carrier_family_bound I J hi hj A B a o (parallelSourcePairs I M) hN hk' hA hB hne raw few _ _ ht
  · intro u hu hf
    have hn : ¬ (M u.1).parallel (M u.2) := fun h => hf (mem_filter.mpr ⟨hu,h⟩)
    obtain ⟨v,w,hw⟩ := CarrierFrame.crossing hn
    refine ⟨v,w,fun j _ => ?_⟩
    simpa only [CarrierFrame.project_site,o,a] using congrArg (D j).projection hw
  · intro u hu hf j hj' h hh jd hd eq x _ jr hr
    have hn : ¬ (M u.1).parallel (M u.2) := fun h => hf (mem_filter.mpr ⟨hu,h⟩)
    exact CarrierFrame.exclusive_of_noFour hP hn D B J targets sites hj' hh jd hd eq x jr hr

end
end ErdosPinnedDistances
