import Conjectures.ErdosPinnedDistanceCarrierBlocks
import Conjectures.ErdosPinnedDistanceCarrierFamily

/-! Orientation and population estimates for dyadic families of Euclidean carriers. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

theorem dyadic_group_range {ι : Type*} {I : Finset ι} {size : ι → ℕ} {i : ι} {g : ℕ}
    (hi : i ∈ carrierGroup I size g) (hpos : 0 < size i) :
    2^g ≤ size i ∧ size i < 2^(g+1) := by
  have eq := (mem_filter.mp hi).2
  rw [← eq]
  exact ⟨Nat.pow_log_le_self _ hpos.ne',Nat.lt_pow_succ_log_self Nat.one_lt_two _⟩

private theorem group_upper {ι : Type*} (I : Finset ι) (size : ι → ℕ) (g : ℕ) :
    (∑ i ∈ carrierGroup I size g, (size i : ℝ)) ≤ (carrierGroup I size g).card*(2:ℝ)^(g+1) := by
  have h (i) (hi : i ∈ carrierGroup I size g) : (size i : ℝ) ≤ (2:ℝ)^(g+1) := by
    rw [← (mem_filter.mp hi).2]
    exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two (size i)).le
  simpa using sum_le_sum h

/-- An orientation carrying little total site mass yields few ordered parallel source
pairs inside every dyadic group with appreciable site mass. -/
theorem few_parallel_in_heavy_group {ι : Type*} (I : Finset ι) (M : ι → CarrierFrame)
    (size : ι → ℕ) (g : ℕ) {N u e K : ℝ} (hK : 0 < K) (small : 8*K^2*e ≤ u)
    (hn : 0 ≤ N) (hpos : ∀ i ∈ I, 0 < size i)
    (hor : ∀ i ∈ I, (∑ j ∈ I.filter (fun j => (M i).parallel (M j)), (size j : ℝ)) ≤ e*N)
    (heavy : u*N ≤ ∑ i ∈ carrierGroup I size g, (size i : ℝ)) :
    4*K^2*(parallelSourcePairs (carrierGroup I size g) M).card ≤
      ((carrierGroup I size g).card : ℝ)^2 := by
  let G := carrierGroup I size g
  let row := fun i => G.filter (fun j => (M i).parallel (M j))
  have pop := group_upper I size g
  change _ ≤ (G.card : ℝ)*(2:ℝ)^(g+1) at pop
  rw [pow_succ] at pop
  have per (i) (hi : i ∈ G) : 4*K^2*((row i).card : ℝ) ≤ G.card := by
    have hrow j (hj : j ∈ row i) : (2:ℝ)^g ≤ size j := by
      have hG := (mem_filter.mp hj).1
      exact_mod_cast (dyadic_group_range hG (hpos j (mem_filter.mp hG).1)).1
    have hsub : row i ⊆ I.filter (fun j => (M i).parallel (M j)) :=
      fun j hj => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩
    have hsum := (sum_le_sum hrow).trans ((sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => Nat.cast_nonneg (size j))).trans (hor i (mem_filter.mp hi).1))
    rw [sum_const,nsmul_eq_mul] at hsum
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < 2^g by positivity)).mp
    nlinarith only [mul_le_mul_of_nonneg_left hsum (show 0 ≤ 8*K^2 by positivity),
      mul_le_mul_of_nonneg_right small hn,heavy,pop]
  have eq : (parallelSourcePairs G M).card = ∑ i ∈ G, (row i).card := by
    rw [parallelSourcePairs,card_eq_sum_ones,sum_filter,sum_product]
    apply sum_congr rfl
    intro i _
    conv_rhs => rw [show row i = G.filter (fun j => (M i).parallel (M j)) from rfl,card_eq_sum_ones,sum_filter]
  rw [eq,Nat.cast_sum,mul_sum]
  simpa [sq] using sum_le_sum per

/-- The minimum site population in a group controls the number of carriers in that
group, even when the upper population scale is chosen from its neighboring group. -/
theorem comparable_group_population {ι : Type*} (I : Finset ι) (size : ι → ℕ) {g h d : ℕ}
    (hh : h ≤ g+d) {N : ℝ} (mass : ∑ i ∈ I, (size i : ℝ) ≤ N)
    (hpos : ∀ i ∈ I, 0 < size i) :
    ((carrierGroup I size g).card : ℝ)*(2:ℝ)^(max g h+1) ≤ (2:ℝ)^(d+1)*N := by
  let G := carrierGroup I size g
  have upper : (2:ℝ)^(max g h+1) ≤ (2:ℝ)^(d+1)*2^g := by
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have per (i) (hi : i ∈ G) : (2:ℝ)^g ≤ size i := by
    exact_mod_cast (dyadic_group_range hi (hpos i (mem_filter.mp hi).1)).1
  have hsum := (sum_le_sum per).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun i _ _ => Nat.cast_nonneg (size i))).trans mass)
  rw [sum_const,nsmul_eq_mul] at hsum
  nlinarith only [mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg G.card),
    mul_le_mul_of_nonneg_left hsum (show (0:ℝ) ≤ 2^(d+1) by positivity)]

end
end ErdosPinnedDistances
