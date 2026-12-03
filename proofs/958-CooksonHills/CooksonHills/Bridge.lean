import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The Cookson Hills series is bounded by 32 times the even Flint Hills terms.
    The Flint Hills input here is stated in the form used by OpenAI's Lean proof. -/

namespace CooksonHills

private theorem sin_nat_ne_zero (n : ℕ) (hn : 0 < n) :
    Real.sin (n : ℝ) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk' : k ≠ 0 := by
    intro hzero
    apply hn'
    simpa [hzero] using hk.symm
  have hi := irrational_mul_intCast_iff.mpr ⟨hk', irrational_pi⟩
  apply hi.ne_nat n
  exact (mul_comm _ _).trans hk

theorem summable_of_flint
    (flint : Summable (fun n : ℕ =>
      1 / (((n + 1 : ℕ) : ℝ) ^ 3 * Real.sin (n + 1 : ℕ) ^ 2))) :
    Summable (fun n : ℕ =>
      1 / ((((n + 1) : ℝ) ^ 3) * Real.cos (n + 1) ^ 2)) := by
  have heven := flint.comp_injective
    (fun _ _ hab => mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0)
      (Nat.add_right_cancel hab) : Function.Injective (fun n : ℕ => 2 * n + 1))
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ (heven.mul_left (32 : ℝ))
  intro n
  let x : ℝ := n + 1
  have hx : 0 < x := by positivity
  have he : (((2 * n + 1 + 1 : ℕ)) : ℝ) = 2 * x := by push_cast; dsimp [x]; ring
  change 1 / (x ^ 3 * Real.cos x ^ 2) ≤
    32 * (1 / (((2 * n + 1 + 1 : ℕ) : ℝ) ^ 3 * Real.sin (2 * n + 1 + 1 : ℕ) ^ 2))
  rw [he]
  have hs : Real.sin (2 * x) ≠ 0 := he ▸ sin_nat_ne_zero (2 * n + 1 + 1) (Nat.succ_pos _)
  have hc : Real.cos x ≠ 0 := by
    intro hz
    exact hs (by rw [Real.sin_two_mul, hz, mul_zero])
  have hsle : Real.sin x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    simpa only [one_pow] using
      (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (Real.abs_sin_le_one x)
  have hden : 0 < (2 * x) ^ 3 * Real.sin (2 * x) ^ 2 :=
    mul_pos (pow_pos (mul_pos two_pos hx) _) (sq_pos_of_ne_zero hs)
  rw [mul_one_div, div_le_div_iff₀ (mul_pos (pow_pos hx _) (sq_pos_of_ne_zero hc)) hden, one_mul]
  calc
    (2 * x) ^ 3 * Real.sin (2 * x) ^ 2 =
        (32 * (x ^ 3 * Real.cos x ^ 2)) * Real.sin x ^ 2 := by rw [Real.sin_two_mul]; ring
    _ ≤ 32 * (x ^ 3 * Real.cos x ^ 2) := mul_le_of_le_one_right (by positivity) hsle

end CooksonHills
