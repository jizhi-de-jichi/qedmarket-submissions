import Conjectures.ErdosPinnedDistanceCarrierFrames

/-! Bound the matched pairs lost by requiring comparable carrier populations. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

/-- On a nonperpendicular source, every distinct target pair fixes at most one pin. -/
theorem nonperp_partner_sum_le (A B : Finset ℝ) {a : ℝ} (ha : a ≠ 0) (o : ℝ) :
    ∑ x ∈ A, (reflectedBases B (o+a*x)).card ≤ B.card^2 := by
  let f := fun x => o+a*x
  have inj : Function.Injective f := fun _ _ h => (mul_right_inj' ha).mp (add_left_cancel h)
  have hs := reflected_midpoint_sum_le B (A.image f)
  rw [sum_image inj.injOn] at hs
  exact hs

/-- A source larger by a factor L than its target contributes at most |A||B|/L on
nonperpendicular line pairs. The sum is controlled by the two total populations. -/
theorem large_source_nonperp_bound {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (A : ι → Finset ℝ) (B : κ → Finset ℝ) (a o : ι → κ → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    L*(∑ i ∈ I, ∑ j ∈ J, if a i j ≠ 0 ∧ L*(B j).card < (A i).card
      then ∑ x ∈ A i, ((reflectedBases (B j) (o i j+a i j*x)).card : ℝ) else 0) ≤
      (∑ i ∈ I, ((A i).card : ℝ))*(∑ j ∈ J, ((B j).card : ℝ)) := by
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  split
  · rename_i h
    have hs : (∑ x ∈ A i, ((reflectedBases (B j) (o i j+a i j*x)).card : ℝ)) ≤ ((B j).card : ℝ)^2 := by
      exact_mod_cast nonperp_partner_sum_le (A i) (B j) h.1 (o i j)
    nlinarith only [mul_le_mul_of_nonneg_left hs hL,
      mul_le_mul_of_nonneg_right h.2.le (Nat.cast_nonneg (B j).card)]
  · simp only [mul_zero]; positivity

/-- At any pin, all targets perpendicular to a fixed source have the same orientation.
A no-four-cocircular set therefore admits reflected partners on at most one of them. -/
theorem perpendicular_partner_at_pin {κ : Type*} {P : Finset Plane} (hP : NoFourCocircular P)
    (J : Finset κ) (M : CarrierFrame) (D : κ → CarrierFrame) (B : κ → Finset ℝ) (z : Plane)
    {N : ℝ} (hN : 0 ≤ N) (hB : ∀ j ∈ J, ((B j).card : ℝ) ≤ N)
    (targets : Set.InjOn (fun j => (D j).line) (J : Set κ))
    (sites : ∀ j ∈ J, ∀ b ∈ B j, (D j).site b ∈ P) :
    (∑ j ∈ J, if M.coeff (D j)=0 then ((reflectedBases (B j) ((D j).projection z)).card : ℝ) else 0) ≤ N := by
  by_cases h : ∃ j ∈ J, M.coeff (D j)=0 ∧ (reflectedBases (B j) ((D j).projection z)).Nonempty
  · obtain ⟨j,hj,hz,hj'⟩ := h
    rw [sum_eq_single j _ (fun hn => (hn hj).elim),ite_eq_left hz]
    · exact (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans (hB j hj)
    intro m hm hmj
    by_cases hb : M.coeff (D m)=0
    · have empty : reflectedBases (B m) ((D m).projection z) = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        intro hn
        exact hmj (CarrierFrame.active_parallel_targets_eq hP D B J targets sites hm hj
          (CarrierFrame.perpendicular_targets_parallel hb hz) z hn hj')
      simp [hb,empty]
    · simp [hb]
  · have hz (j) (hj : j ∈ J) : (if M.coeff (D j)=0 then
        ((reflectedBases (B j) ((D j).projection z)).card : ℝ) else 0) = 0 := by
      by_cases hb : M.coeff (D j)=0
      · have hem : reflectedBases (B j) ((D j).projection z) = ∅ :=
          not_nonempty_iff_eq_empty.mp (fun hne => h ⟨j,hj,hb,hne⟩)
        simp [hb,hem]
      · simp [hb]
    rwa [sum_eq_zero hz]

end
end ErdosPinnedDistances
