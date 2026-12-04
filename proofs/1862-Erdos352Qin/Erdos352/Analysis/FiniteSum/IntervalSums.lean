module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Finset

theorem sum_Icc_int_sub {α : Type*} [AddCommGroup α] (seq : ℤ → α)
    {lower upper : ℤ} (hle : lower ≤ upper + 1) :
    (∑ index ∈ Icc lower upper, (seq index - seq (index - 1))) =
      seq upper - seq (lower - 1) := by
  rw [Int.Icc_eq_finset_map, sum_map]
  have hsub := sum_range_sub (fun index : ℕ ↦ seq (lower - 1 + (index : ℤ)))
    (upper + 1 - lower).toNat
  have htop : lower - 1 + ((upper + 1 - lower).toNat : ℤ) = upper := by omega
  rw [htop, Nat.cast_zero, add_zero] at hsub
  refine Eq.trans (sum_congr rfl fun index _ ↦ ?_) hsub
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  rw [show lower + (index : ℤ) = lower - 1 + ((index + 1 : ℕ) : ℤ) by omega]
  congr 2
  omega

end Finset
