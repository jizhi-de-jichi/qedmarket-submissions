import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

/-! Hölder and Jensen estimates in the exponents used by farthest-site sampling. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset
noncomputable section

theorem fourth_moment_holder {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) :
    ∑ i ∈ S, (a i)^(2/3:ℝ)*(b i)^(4/3:ℝ) ≤
      (∑ i ∈ S, a i)^(2/3:ℝ)*(∑ i ∈ S, (b i)^4)^(1/3:ℝ) := by
  have hpq : (3/2:ℝ).HolderConjugate 3 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg S (f := fun i => (a i)^(2/3:ℝ))
    (g := fun i => (b i)^(4/3:ℝ)) hpq
    (fun i hi => Real.rpow_nonneg (ha i hi) _) (fun i hi => Real.rpow_nonneg (hb i hi) _)
  have h₁ (i) (hi : i ∈ S) : ((a i)^(2/3:ℝ))^(3/2:ℝ) = a i := by
    rw [← Real.rpow_mul (ha i hi)]; norm_num
  have h₂ (i) (hi : i ∈ S) : ((b i)^(4/3:ℝ))^(3:ℝ) = (b i)^4 := by
    rw [← Real.rpow_mul (hb i hi)]; norm_num
  simpa only [sum_congr rfl h₁,sum_congr rfl h₂,show 1/(3/2:ℝ) = 2/3 by norm_num] using h

theorem average_cube_root {ι : Type*} (S : Finset ι) (hn : S.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    (∑ i ∈ S, (f i)^(1/3:ℝ)) / S.card ≤ ((∑ i ∈ S, f i) / S.card)^(1/3:ℝ) := by
  have hc : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hn
  have h := (Real.concaveOn_rpow (p := (1/3:ℝ)) (by norm_num) (by norm_num)).le_map_sum
    (t := S) (w := fun _ => ((S.card:ℝ))⁻¹) (p := f)
    (fun _ _ => inv_nonneg.mpr hc.le) (by simp [hc.ne']) hf
  simpa only [smul_eq_mul,← mul_sum,div_eq_inv_mul] using h

/-- The limiting numerical inequality forces a uniform positive proportion. -/
theorem normalized_hull_fraction {C a : ℝ} (hC : 1 ≤ C) (ha : 0 ≤ a)
    (H : 1/8 ≤ C*(a^(1/3:ℝ)+a)) : (1/(16*C))^3 ≤ a := by
  have hpos : 0 < C := by linarith
  have hr : 0 < 1/(16*C) := by positivity
  have hr' : 1/(16*C) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  by_contra! h
  have hc : a^(1/3:ℝ) < 1/(16*C) := by
    have hh := Real.rpow_lt_rpow ha h (by norm_num : (0:ℝ) < 1/3)
    simpa only [← Real.rpow_natCast_mul hr.le, Nat.cast_ofNat,
      show (3:ℝ)*(1/3)=1 by norm_num,Real.rpow_one] using hh
  have hl : (1/(16*C))^3 ≤ 1/(16*C) := by
    calc
      _ = (1/(16*C))^2*(1/(16*C)) := by ring
      _ ≤ 1*(1/(16*C)) := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ hr.le hr' 2).trans_eq (by norm_num)) hr.le
      _ = _ := one_mul _
  have hca := (h.trans_le hl)
  have h₁ := (lt_div_iff₀ (by positivity : 0 < 16*C)).mp hc
  have h₂ := (lt_div_iff₀ (by positivity : 0 < 16*C)).mp hca
  nlinarith

end
end HullSampling
end ErdosPinnedDistances
