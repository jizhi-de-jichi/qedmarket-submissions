import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! Eliminate the auxiliary ray richness via a floor at a fixed fraction of the
coordinate population scale in Appendix B. -/

namespace ErdosPinnedDistances
noncomputable section

theorem bounded_target_count_from_scales {q k K C N : ℝ} (hq : 0 ≤ q)
    (hk : 1 ≤ k) (hK : 1 ≤ K) (hs : 16*K^2 ≤ N)
    (all : ∀ t : ℕ, 4*K^2*(2*t+1) ≤ 2*k*N →
      q*(2*t+1)*(t : ℝ)^2 ≤ 4*K^2*N*(2*(t : ℝ)^2+2*(C*N)^2)) :
    q ≤ 8*K^2*(1+C^2)*(16*K^2)^3 := by
  have hK2 : 1 ≤ K^2 := one_le_pow₀ hK
  have hN : 0 < N := by linarith
  have hd : 0 < 8*K^2 := by positivity
  let t := ⌊N/(8*K^2)⌋₊
  have floor_le : (t : ℝ) ≤ N/(8*K^2) := Nat.floor_le (by positivity)
  have lt_add : N/(8*K^2) < (t : ℝ)+1 := Nat.lt_floor_add_one _
  have hlow0 := (div_lt_iff₀ hd).mp lt_add
  have hfloor := (le_div_iff₀ hd).mp floor_le
  have hmin : N ≤ 16*K^2*(t : ℝ) := by nlinarith only [hs,hlow0]
  have hr : 4*K^2*(2*(t : ℝ)+1) ≤ 2*k*N := by
    nlinarith only [hfloor,hs,mul_le_mul_of_nonneg_right hk hN.le]
  have ht : (t : ℝ) ≤ N := by nlinarith only [hfloor,mul_le_mul_of_nonneg_right hK2 (Nat.cast_nonneg t)]
  have hpos : 0 < (t : ℝ) := by
    by_contra! hz
    nlinarith only [hmin,hN,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 16*K^2 by positivity) hz]
  have h := all t hr
  have hcube := pow_le_pow_left₀ hN.le hmin 3
  have hts := pow_le_pow_left₀ (Nat.cast_nonneg t) ht 2
  apply (mul_le_mul_iff_left₀ (pow_pos hpos 3)).mp
  calc
    q*(t : ℝ)^3 ≤ q*(2*t+1)*(t : ℝ)^2 := by nlinarith only [mul_nonneg hq (sq_nonneg (t : ℝ)),mul_nonneg hq (pow_nonneg hpos.le 3)]
    _ ≤ 4*K^2*N*(2*(t : ℝ)^2+2*(C*N)^2) := h
    _ ≤ 4*K^2*N*(2*N^2+2*(C*N)^2) := by gcongr
    _ = 8*K^2*(1+C^2)*N^3 := by ring
    _ ≤ 8*K^2*(1+C^2)*(16*K^2*(t : ℝ))^3 := by gcongr
    _ = (8*K^2*(1+C^2)*(16*K^2)^3)*(t : ℝ)^3 := by ring

end
end ErdosPinnedDistances
