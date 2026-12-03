import Conjectures.ErdosPinnedDistanceCarrierAssembly
import Conjectures.ErdosPinnedDistanceCarrierMidpoints

/-! The finite two-family reflected-partner estimate of Appendix B in scalar line
coordinates. The constants are explicit and independent of the line populations. -/

namespace ErdosPinnedDistances
open Finset
open scoped Pointwise
noncomputable section
open Classical

/-- Constants for the projected-overlap and the small-doubling bounds at density 1/k. -/
def overlapFactor (k : ℝ) := 256*k^4
def reflectedDoublingFactor (k : ℝ) := (16*(2*k)^2*(64*(2*k)^2)^2*(4*k)^2)^2

private theorem retained_mass {N k p q H Z : ℝ} (hN : 0 < N) (hk : 0 < k)
    (hf : N*p*q ≤ 2*k*H)
    (hs : N/(4*k)*H ≤ p*(N/(4*k)*(q*(N/(4*k)))) + 8*k*N*Z) :
    2*k*N*p*q ≤ 256*k^4*Z := by
  have nn : (4*k)^2 * (N/(4*k)*H) ≤ (4*k)^2*(p*(N/(4*k)*(q*(N/(4*k))))+8*k*N*Z) :=
    mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  have hh : 4*k*N*H ≤ p*q*N^2+128*k^3*N*Z := by
    convert nn using 1 <;> field_simp; ring
  apply (mul_le_mul_iff_left₀ hN).mp
  nlinarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ 4*k*N by positivity),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*k by positivity)]

set_option maxHeartbeats 1200000 in
/-- If nonperpendicular reflected pairs have positive density and parallel source pairs are
rare, the target population is bounded. The hypotheses crossing and exclusive describe
the source intersections and the restriction on parallel targets in line coordinates. -/
theorem reflected_carrier_family_bound {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (hi : I.Nonempty) (hj : J.Nonempty) (A : ι → Finset ℝ) (B : κ → Finset ℝ)
    (a o : ι → κ → ℝ) (F : Finset (ι × ι)) {N k : ℝ}
    (hN : 0 < N) (hk : 1 ≤ k) (hA : ∀ i ∈ I, ((A i).card : ℝ) ≤ N)
    (hB : ∀ j ∈ J, ((B j).card : ℝ) ≤ N) (hne : ∀ j ∈ J, (B j).Nonempty)
    (dense : N^2*I.card*J.card ≤ k*nonperpPartnerCount I J A B a o)
    (few : 4*(overlapFactor k)^2*F.card ≤ (I.card : ℝ)^2)
    (crossing : ∀ u ∈ I ×ˢ I, u ∉ F → ∃ v w : ℝ, ∀ j ∈ J,
      o u.1 j+a u.1 j*v = o u.2 j+a u.2 j*w)
    (exclusive : ∀ u ∈ I ×ˢ I, u ∉ F → ∀ j ∈ J, ∀ h ∈ J,
      a u.2 j ≠ 0 → a u.2 h ≠ 0 → a u.1 j/a u.2 j = a u.1 h/a u.2 h →
      ∀ x ∈ A u.1, (reflectedBases (B j) (o u.1 j+a u.1 j*x)).Nonempty →
        (reflectedBases (B h) (o u.1 h+a u.1 h*x)).Nonempty → j=h)
    {t : ℕ} (ht : 4*(overlapFactor k)^2*(2*t+1) ≤ 2*k*N) :
    (J.card : ℝ)*(2*t+1)*(t : ℝ)^2 ≤
      4*(overlapFactor k)^2*N*(2*(t : ℝ)^2+2*(reflectedDoublingFactor k*N)^2) := by
  let S := fun j => popularMidpoints (B j) N k
  let E := fun i j => popularAbscissae (A i) (B j) (a i j) (o i j) N k
  let score := fun i (R : Finset ℝ) => ∑ j ∈ J, ((R ∩ E i j).card : ℝ)
  let d := N/(4*k)
  have hp : 0 < k := by linarith
  have hd : 0 < d := div_pos hN (by positivity)
  have hdk : 4*k*d = N := by dsimp [d]; field_simp
  have hfull : N*I.card*J.card ≤ 2*k*∑ i ∈ I, score i (A i) := by
    have h := popular_abscissae_density I J A B a o hN hp hA hB dense
    have he i j : A i ∩ E i j = E i j := inter_eq_right.mpr (filter_subset ..)
    simpa only [score,he,E] using h
  have pick (i : ι) : ∃ W ⊆ A i, ((W+W).card : ℝ) ≤ reflectedDoublingFactor k*W.card ∧
      d*score i (A i) ≤ d*(J.card*d) + 8*k*(A i).card*score i W := by
    apply (select_reflected_source_piece (A i) J (E i) B (a i) (o i) hd (show 1 ≤ 2*k by linarith)
      (show 0 ≤ 4*k by linarith) (fun j _ h => ?_) hne (fun j hj' => ?_)
      (fun j _ x hx => ?_)).imp
    · rintro W ⟨hs,hg,he⟩
      exact ⟨hs,hg,by dsimp [score]; linarith only [he]⟩
    · obtain ⟨x,hx⟩ := h
      exact (mem_filter.mp hx).2.1
    · simpa only [hdk] using hB j hj'
    · have hrich := (mem_filter.mp (mem_filter.mp hx).2.2).2
      have hsub : reflectedBases (B j) (o i j+a i j*x) ⊆
          (B j).filter (fun b => 2*(o i j+a i j*x)-b ∈ B j) :=
        fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2.1⟩
      exact (hB j ‹j ∈ J›).trans (hrich.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)))
  choose W hW hD hscore using pick
  let Z := fun i j => W i ∩ E i j
  have hsum : d*∑ i ∈ I, score i (A i) ≤ I.card*(d*(J.card*d)) + (8*k*N)*∑ i ∈ I, score i (W i) := by
    have row i (h : i ∈ I) : d*score i (A i) ≤ d*(J.card*d) + (8*k*N)*score i (W i) := by
      apply (hscore i).trans
      have hs : 0 ≤ score i (W i) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hA i h) (by positivity)) hs) _
    have h := sum_le_sum row
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
    exact h
  have retained : 2*k*N*I.card*J.card ≤ overlapFactor k*∑ i ∈ I, ∑ j ∈ J, ((Z i j).card : ℝ) := by
    change 2*k*N*I.card*J.card ≤ 256*k^4*∑ i ∈ I, score i (W i)
    exact retained_mass hN hp hfull hsum
  have proj (i) (_ : i ∈ I) (j) (_ : j ∈ J) (x) (hx : x ∈ Z i j) :
      o i j+a i j*x ∈ S j := (mem_filter.mp (mem_inter.mp hx).2).2.2
  have nz (i) (_ : i ∈ I) (j) (_ : j ∈ J) (h : (Z i j).Nonempty) : a i j ≠ 0 := by
    obtain ⟨x,hx⟩ := h
    exact (mem_filter.mp (mem_inter.mp hx).2).2.1
  have bases (i j x) (hx : x ∈ E i j) : (reflectedBases (B j) (o i j+a i j*x)).Nonempty := by
    have h := (mem_filter.mp (mem_filter.mp hx).2.2).2
    apply card_pos.mp
    by_contra! hn
    have he := Nat.eq_zero_of_le_zero hn
    rw [he,Nat.cast_zero,mul_zero] at h
    linarith
  exact selected_carrier_targets_bound hi hj W Z S a o F (by positivity)
    (show 1 ≤ overlapFactor k by dsimp [overlapFactor]; nlinarith [one_le_pow₀ hk (n := 4)])
    (fun j hj' => popular_midpoints_card hN hp.le (B j) (hB j hj'))
    (fun _ _ _ _ => inter_subset_left) proj nz retained few crossing
    (fun u hu hf j hj' h hh hjnz hhnz eq x hx hy => exclusive u hu hf j hj' h hh
      hjnz hhnz eq x (hW _ (mem_inter.mp hx).1)
        (bases _ _ _ (mem_inter.mp hx).2) (bases _ _ _ (mem_inter.mp hy).2))
    (fun i h => (Nat.cast_le.mpr (card_le_card (hW i))).trans (hA i h))
    (fun i h => (hD i).trans (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr (card_le_card (hW i))).trans (hA i h)) (by dsimp [reflectedDoublingFactor]; positivity)))
    ht

end
end ErdosPinnedDistances
