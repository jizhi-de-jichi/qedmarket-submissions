import Conjectures.ErdosPinnedDistanceCarrierAssigned
import Conjectures.ErdosPinnedDistanceCarrierBalance

/-! Appendix C's loss estimate between unequal source and target populations. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

theorem assignedPartnerCount_sum {ι : Type*} (I : Finset ι) (D : ι → CarrierFrame) (A : ι → Finset ℝ)
    (rel : ι → ι → Prop) [DecidableRel rel] : (assignedPartnerCount I D A rel : ℝ) =
    ∑ i ∈ I, ∑ j ∈ I, if rel i j then ∑ t ∈ A i,
      ((reflectedBases (A j) ((D j).projection ((D i).site t))).card : ℝ) else 0 := by
  simp only [assignedPartnerCount,Nat.cast_sum,sum_filter,sum_product]
  apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : rel i j <;> simp [h]

/-- Population imbalance costs at most M²/L+Ms reflected pairs, where M is the
total assigned population and s is its maximum per carrier. -/
theorem imbalance_loss_bound {ι : Type*} {P : Finset Plane} (hP : NoFourCocircular P)
    (I : Finset ι) (D : ι → CarrierFrame) (A : ι → Finset ℝ)
    (targets : Set.InjOn (fun i => (D i).line) (I : Set ι))
    (sites : ∀ i ∈ I, ∀ b ∈ A i, (D i).site b ∈ P) (L : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (bound : ∀ i ∈ I, ((A i).card : ℝ) ≤ s) :
    (L : ℝ)*assignedPartnerCount I D A (fun i j => (A j).card ≤ L*(A i).card) ≤
      L*assignedPartnerCount I D A (fun i j => (A j).card ≤ L*(A i).card ∧ (A i).card ≤ L*(A j).card) +
      (∑ i ∈ I, ((A i).card : ℝ))^2 + L*(∑ i ∈ I, ((A i).card : ℝ))*s := by
  let n := fun i => (A i).card
  let C := fun i j => ∑ t ∈ A i, ((reflectedBases (A j) ((D j).projection ((D i).site t))).card : ℝ)
  let r := fun i j => n j ≤ L*n i
  let cmp := fun i j => r i j ∧ r j i
  let perp := fun i j => (D i).coeff (D j)=0
  let far := fun i j => ¬perp i j ∧ ¬ r j i
  have hpos (i j) : 0 ≤ C i j := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have pt (i j) : (if r i j then C i j else 0) ≤ (if cmp i j then C i j else 0) +
      (if far i j then C i j else 0) + (if perp i j then C i j else 0) := by
    by_cases h : r i j <;> by_cases h' : r j i <;> by_cases p : perp i j
    all_goals simp [cmp,far,h,h',p,hpos i j]
  let M := ∑ i ∈ I, (n i : ℝ)
  have perpAll : (∑ i ∈ I, ∑ j ∈ I, if perp i j then C i j else 0) ≤ M*s := by
    rw [show M*s = ∑ i ∈ I, (n i : ℝ)*s by simp [M,sum_mul]]
    apply sum_le_sum
    intro i _
    have val (j) : (if perp i j then C i j else 0) =
        ∑ t ∈ A i, (if perp i j then ((reflectedBases (A j) ((D j).projection ((D i).site t))).card : ℝ) else 0) := by
      by_cases h : perp i j <;> simp [C,h]
    simp_rw [val]
    rw [sum_comm]
    simpa [n] using sum_le_sum (fun t (_ : t ∈ A i) =>
      perpendicular_partner_at_pin hP I (D i) D A ((D i).site t) hs bound targets sites)
  have farAll : (L : ℝ)*(∑ i ∈ I, ∑ j ∈ I, if far i j then C i j else 0) ≤ M^2 := by
    have h := large_source_nonperp_bound I I A A (fun i j => (D i).coeff (D j)) (fun i j => (D i).offset (D j))
      (L := (L : ℝ)) (Nat.cast_nonneg L)
    have eq i j : far i j ↔ (D i).coeff (D j) ≠ 0 ∧ (L : ℝ)*(A j).card < (A i).card := by
      simp only [far,perp,r,n,not_le,← Nat.cast_mul,Nat.cast_lt]
    simpa only [C,CarrierFrame.project_site,eq,M,n,sq] using h
  have h := sum_le_sum fun i (_ : i ∈ I) => sum_le_sum fun j (_ : j ∈ I) => pt i j
  simp only [sum_add_distrib] at h
  rw [assignedPartnerCount_sum,assignedPartnerCount_sum]
  change (L : ℝ)*(∑ i ∈ I, ∑ j ∈ I, if r i j then C i j else 0) ≤
    L*(∑ i ∈ I, ∑ j ∈ I, if cmp i j then C i j else 0) + M^2 + L*M*s
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L),farAll,
    mul_le_mul_of_nonneg_left perpAll (Nat.cast_nonneg L)]

end
end ErdosPinnedDistances
