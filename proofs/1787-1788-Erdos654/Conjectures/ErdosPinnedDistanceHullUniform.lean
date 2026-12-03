import Conjectures.ErdosPinnedDistanceHullFrames
import Conjectures.ErdosPinnedDistanceIncidenceLocal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform positive hull density for every fixed large sample size in a sparse-line,
near-extremal sequence of sets with no four cocircular sites. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset Filter
open scoped Topology
noncomputable section
open Classical

private def triangleConstant : ℝ := 1000000000000000

theorem irregular_fraction_simple (P : Finset Plane) (s k : ℕ) (hk : 3 ≤ k) (hn : k ≤ P.card)
    (hsize : 4 ≤ P.card) (hs : ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
      (P.filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s) :
    (((P.powersetCard k).filter (fun R => ¬NoThreeCollinear R)).card : ℝ) / P.card.choose k ≤
      (48 * k.choose 3)*((s:ℝ)/P.card) := by
  have h1 := Nat.pow_le_choose (α := ℝ) 3 P.card
  have h2 : P.card ≤ 2*(P.card+1-3) := by omega
  have h3 := Nat.pow_le_pow_left h2 3
  have h3' : (P.card:ℝ)^3 ≤ 8*(((P.card+1-3:ℕ):ℝ)^3) := by
    exact_mod_cast (by simpa [mul_pow] using h3)
  have h4 : (P.card:ℝ)^3 ≤ 48*P.card.choose 3 := by
    rw [show P.card+1-3 = P.card-2 by omega] at h3' h1
    norm_num at h1
    nlinarith only [h1,h3']
  have hcp : (0:ℝ) < P.card.choose 3 := by exact_mod_cast Nat.choose_pos (hk.trans hn)
  have hn' : (0:ℝ) < P.card := by exact_mod_cast (show 0<P.card by omega)
  apply (irregular_fraction P s k hk hn hs).trans
  rw [← mul_div_assoc,div_le_div_iff₀ hcp hn']
  nlinarith only [mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (s:ℝ)*(k.choose 3))]

/-- Affine frame choices used in the farthest-site construction disappear from the
proportion statement. The conclusion also uses the proved local incidence estimate. -/
theorem finite_hull_fraction (P : Finset Plane) (hc : NoFourCocircular P) (m s : ℕ)
    (hm : 14 ≤ m) (hn : 32*m ≤ P.card)
    (hs : ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
      (P.filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s)
    (herr : (m:ℝ)*(exceptionalPairs P/(P.card:ℝ)^2 + triangleConstant*(152*(2*m)*(P.card:ℝ)^(-1/9:ℝ)) +
      (48*(2*m).choose 3)*((s:ℝ)/P.card)) ≤ 1/32) :
    (1/(64*triangleConstant*(152*4^7*24)))^3 ≤ hullFraction P m := by
  obtain ⟨e,K,hframe,hx,hy⟩ := generic_frame P
  let Q := transform e P
  have hq : NoFourCocircular Q := transform_nofour e hc
  have hcard : Q.card = P.card := card_map ..
  have hloc : LocalTriangleBound Q triangleConstant :=
    fun Y hY B hB => local_three_base_bound_explicit Q Y B hq hY hB
  have hirr := irregular_fraction_simple P s (2*m) (by omega) (by omega) (by omega) hs
  rw [← transform_hull_fraction e]
  apply positive_hull_fraction Q K triangleConstant hq hframe hx hy (by norm_num [triangleConstant])
    hloc m hm (hcard ▸ hn)
  rw [hcard,transform_exceptional,transform_irregular]
  exact (mul_le_mul_of_nonneg_left (add_le_add_right hirr _) (Nat.cast_nonneg _)).trans herr

/-- Fixed sample size first, ambient cardinality tending to infinity second. The single
positive lower bound is uniform over every m ≥ 14 and every sequence satisfying the hypotheses. -/
theorem eventual_hull_fraction :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : ℕ → Finset Plane) (s : ℕ → ℕ),
      (∀ n, NoFourCocircular (P n)) →
      (∀ n, ∀ a ∈ P n, ∀ b ∈ P n, a ≠ b →
        ((P n).filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s n) →
      Tendsto (fun n => (P n).card) atTop atTop →
      Tendsto (fun n => exceptionalPairs (P n)/((P n).card:ℝ)^2) atTop (𝓝 0) →
      Tendsto (fun n => (s n:ℝ)/(P n).card) atTop (𝓝 0) →
      ∀ m : ℕ, 14 ≤ m → ∀ᶠ n in atTop, δ ≤ hullFraction (P n) m := by
  refine ⟨(1/(64*triangleConstant*(152*4^7*24)))^3,by norm_num [triangleConstant],?_⟩
  intro P s hc hs hn he hline m hm
  have hnR : Tendsto (fun n => ((P n).card:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have ht : Tendsto (fun n => ((P n).card:ℝ)^(-1/9:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_div] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/9)).comp hnR
  have he' := ((he.add ((ht.const_mul (152*(2*m:ℝ))).const_mul triangleConstant)).add
    (hline.const_mul (48*((2*m).choose 3:ℝ)))).const_mul (m:ℝ)
  simp only [mul_zero,add_zero] at he'
  filter_upwards [hn.eventually_ge_atTop (32*m), he'.eventually_le_const (by norm_num : (0:ℝ)<1/32)]
    with n hsize herr
  exact finite_hull_fraction (P n) (hc n) m (s n) hm hsize (hs n) herr

end
end HullSampling
end ErdosPinnedDistances
