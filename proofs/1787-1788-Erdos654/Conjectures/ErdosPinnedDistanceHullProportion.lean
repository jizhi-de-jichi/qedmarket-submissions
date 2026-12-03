import Conjectures.ErdosPinnedDistanceHullAverages

/-! A uniform positive hull fraction once the finite error terms are small. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset
noncomputable section
open Classical

def hullFraction (P : Finset Plane) (m : ℕ) : ℝ :=
  sampleAverage P m (fun S => ((hullVertices S).card : ℝ)) / m

private def momentConstant : ℝ := 152*4^7*24

/-- The constant depends only on the uniform local triangle estimate. All dependence on
the ambient set is explicit in the error hypothesis. -/
theorem positive_hull_fraction (P : Finset Plane) (K C : ℝ)
    (hc : NoFourCocircular P) (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K)
    (hx : Set.InjOn (fun p : Plane => p 0) (P : Set Plane))
    (hy : Set.InjOn (fun p : Plane => p 1) (P : Set Plane))
    (hC : 1 ≤ C) (hlocal : LocalTriangleBound P C) (m : ℕ) (hm : 14 ≤ m) (hn : 32*m ≤ P.card)
    (herr : (m:ℝ)*(exceptionalPairs P/(P.card:ℝ)^2 + C*(152*(2*m)*(P.card:ℝ)^(-1/9:ℝ)) +
      (((P.powersetCard (2*m)).filter (fun S => ¬NoThreeCollinear S)).card : ℝ)/P.card.choose (2*m))
      ≤ 1/32) :
    (1/(64*C*(152*4^7*24)))^3 ≤ hullFraction P m := by
  let n := (P.card:ℝ)
  let a := hullFraction P m
  let H := sampleAverage P m (fun S => ((hullVertices S).card : ℝ))
  let b (k : ℕ) := sampleAverage P (2*m) (conflictMoment P K k)
  let D := momentConstant
  have hD : 1 ≤ D := by norm_num [D,momentConstant]
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
  have hH : 0 ≤ H := div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ha : 0 ≤ a := div_nonneg hH hm'.le
  have h₀ (k : ℕ) : 0 ≤ b k := div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)
  have moment (k : ℕ) (hk : k.factorial ≤ 24) : b k ≤ D*H/(m:ℝ)^k := by
    apply (farthest_sample_moment P K hframe hc hx hy m k hm (by omega)).trans
    change (152*4^7*k.factorial / ((m:ℝ)+1)^k)*H ≤ _
    rw [div_mul_eq_mul_div]
    apply div_le_div₀ (by positivity) _ (pow_pos hm' _) (by gcongr; linarith)
    apply mul_le_mul_of_nonneg_right _ hH
    dsimp [D,momentConstant]; gcongr; exact_mod_cast hk
  have m₂ : (m:ℝ)*b 2 ≤ D*a := by
    have h := (le_div_iff₀ (pow_pos hm' _)).mp (moment 2 (by decide))
    change _ ≤ D*(H/m)
    rw [← mul_div_assoc,le_div_iff₀ hm']
    linarith
  have m₄ : (m:ℝ)*(b 4)^(1/3:ℝ) ≤ D*a^(1/3:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3≠0) (mul_nonneg (by linarith) (Real.rpow_nonneg ha _))
    have hp (x : ℝ) (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
      rw [← Real.rpow_mul_natCast hx]; norm_num
    rw [mul_pow,mul_pow,hp _ (h₀ 4),hp _ ha]
    have H₄ := (le_div_iff₀ (pow_pos hm' _)).mp (moment 4 (by decide))
    have hA : (m:ℝ)^3*b 4 ≤ D*a := by
      change _ ≤ D*(H/m)
      rw [← mul_div_assoc,le_div_iff₀ hm']
      nlinarith only [H₄]
    exact hA.trans (mul_le_mul_of_nonneg_right (by norm_num [D,momentConstant]) ha)
  have hlow := average_tail_lower P hc (2*m) (by omega) (by omega)
  have hhigh := average_tail_upper P K C hc hframe hx hy (by linarith) hlocal (2*m)
    (by omega) (by omega)
  have hh := hlow.trans hhigh
  change _ ≤ exceptionalPairs P/n^2 + C*((b 4)^(1/3:ℝ)+b 2+152*((2*m:ℕ):ℝ)*n^(-1/9:ℝ)) +
    (((P.powersetCard (2*m)).filter (fun S => ¬NoThreeCollinear S)).card : ℝ)/P.card.choose (2*m) at hh
  push_cast at hh
  have hh' := (div_le_iff₀ (by positivity)).mp hh
  have hmult := mul_le_mul_of_nonneg_left (add_le_add m₄ m₂) (show 0≤C by linarith)
  dsimp [n] at hh'
  have hl : 1/8 ≤ (4*C*D)*(a^(1/3:ℝ)+a) := by nlinarith only [hh',hmult,herr]
  have hCD : 1 ≤ 4*C*D := by nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hD)]
  have hpos := normalized_hull_fraction hCD ha hl
  convert hpos using 1
  congr 2
  dsimp [D,momentConstant]
  ring

end
end HullSampling
end ErdosPinnedDistances
