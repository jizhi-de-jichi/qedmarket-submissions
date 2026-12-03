import Conjectures.ErdosPinnedDistanceCarrierWeights
import Conjectures.ErdosPinnedDistances
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-! The Appendix C weight extends continuously to both compactified coordinates. -/

namespace ErdosPinnedDistances
open Filter Topology
noncomputable section

private def compactEnvelope (a : Plane) (R : ℝ) : OnePoint Plane → ℝ
  | OnePoint.infty => 0
  | OnePoint.some x => Real.exp (-(dist x a/R))

private theorem envelope_continuous (a : Plane) {R : ℝ} (hR : 0 < R) :
    Continuous (compactEnvelope a R) := by
  rw [OnePoint.continuous_iff,coclosedCompact_eq_cocompact]
  exact ⟨Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_dist_right_cocompact_atTop a).atTop_div_const hR),by
      change Continuous (fun x : Plane => Real.exp (-(dist x a/R)))
      fun_prop⟩

/-- Extend the localization weight by zero whenever a pin or a base escapes. -/
def compactCarrierWeight (a : Plane) (R τ : ℝ) (ψ : ℝ → ℝ) :
    OnePoint Plane × OnePoint Plane → ℝ
  | (OnePoint.some x,OnePoint.some y) => carrierWeight a R τ ψ x y
  | _ => 0

theorem continuous_compactCarrierWeight (a : Plane) {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ)
    {ψ : ℝ → ℝ} (hc : Continuous ψ) (lo : ∀ t, 0 ≤ ψ t) (hi : ∀ t, ψ t ≤ 1)
    (hs : ∀ t, 1 ≤ t → ψ t = 0) :
    Continuous (compactCarrierWeight a R τ ψ) := by
  let W := compactCarrierWeight a R τ ψ
  have hn (s : OnePoint Plane × OnePoint Plane) : 0 ≤ W s := by
    obtain ⟨x,y⟩ := s
    cases x <;> cases y
    all_goals first | exact le_rfl | exact mul_nonneg (Real.exp_pos _).le (lo _)
  have pin (s : OnePoint Plane × OnePoint Plane) : W s ≤ compactEnvelope a R s.1 := by
    obtain ⟨x,y⟩ := s
    cases x <;> cases y
    all_goals first | exact le_rfl | exact (Real.exp_pos _).le |
      exact (mul_le_mul_of_nonneg_left (hi _) (Real.exp_pos _).le).trans_eq (mul_one _)
  have base (s : OnePoint Plane × OnePoint Plane) : W s ≤ Real.exp τ * compactEnvelope a R s.2 := by
    obtain ⟨x,y⟩ := s
    cases x <;> cases y
    all_goals try first | exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le |
      exact mul_nonneg (Real.exp_pos _).le le_rfl
    rename_i x y
    exact (carrierWeight_swap hR hτ lo hs).trans
      (mul_le_mul_of_nonneg_left (pin (OnePoint.some y,OnePoint.some x)) (Real.exp_pos _).le)
  have env := envelope_continuous a hR
  rw [continuous_iff_continuousAt]
  rintro ⟨x,y⟩
  cases x with
  | infty =>
    exact squeeze_zero hn pin ((env.comp continuous_fst).continuousAt (x := (OnePoint.infty,y)))
  | coe x =>
    cases y with
    | infty =>
      have he : Tendsto (fun p : OnePoint Plane × OnePoint Plane => compactEnvelope a R p.2)
          (𝓝 (OnePoint.some x,OnePoint.infty)) (𝓝 0) := (env.comp continuous_snd).continuousAt
      have hb := he.const_mul (Real.exp τ)
      rw [mul_zero] at hb
      exact squeeze_zero hn base hb
    | coe y =>
      apply ((OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe).continuousAt_iff
        (x := (x,y))).mp
      change ContinuousAt (fun p : Plane × Plane => Real.exp (-(dist p.1 a/R))*
        ψ (dist p.1 p.2/(τ*R))) (x,y)
      fun_prop

end
end ErdosPinnedDistances
