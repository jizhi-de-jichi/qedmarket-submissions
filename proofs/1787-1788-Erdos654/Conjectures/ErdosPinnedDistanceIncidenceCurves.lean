import Conjectures.ErdosPinnedDistanceIncidence
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Algebraic rigidity of the two-coordinate curves in Appendix A. The discriminant of
the quadratic pin equation recovers the pole and positive residue. -/

namespace ErdosPinnedDistances
open Polynomial
open scoped Polynomial
noncomputable section

/-- The discriminant after pulling the pin equation back along one horizontal rational curve.
The coordinate is the displacement from its pole. -/
def pinDiscriminant (d h j : ℝ) : ℝ[X] :=
  (X^2 + C (2*d)*X - C h)^2 + C (4*j)*X^2

/-- A square polynomial discriminant forces the old and new poles and residues to agree. -/
theorem pinDiscriminant_square_rigid {d h j : ℝ} (hh : 0 < h) (hj : 0 < j)
    {p : ℝ[X]} (hp : p^2 = pinDiscriminant d h j) : d = 0 ∧ j = h := by
  have hdeg : (pinDiscriminant d h j).natDegree = 4 := by
    unfold pinDiscriminant
    compute_degree!
  have hdp : p.natDegree = 2 := by
    have he := congrArg natDegree hp
    rw [natDegree_pow, hdeg] at he
    omega
  let a := p.coeff 2
  let b := p.coeff 1
  let c := p.coeff 0
  have hp' : p = C c + C b*X + C a*X^2 := by
    simpa [Finset.sum_range_succ, a,b,c] using
      p.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  have he (x : ℝ) : (c+b*x+a*x^2)^2 - ((x^2+(2*d)*x-h)^2+(4*j)*x^2) = 0 := by
    have hd := congrArg (fun q : ℝ[X] => q.eval x) hp
    rw [hp'] at hd
    simpa [pinDiscriminant,sub_eq_zero] using hd
  have E₀ : c^2 = h^2 := by linear_combination he 0
  have E₄ : a^2 = 1 := by
    linear_combination (he (-2) - 4*he (-1) + 6*he 0 - 4*he 1 + he 2)/24
  have E₃ : 2*a*b = 4*d := by
    linear_combination (he 2 - he (-2) - 2*he 1 + 2*he (-1))/12
  have E₁ : 2*b*c = -4*d*h := by
    linear_combination (8*he 1 - 8*he (-1) - he 2 + he (-2))/12
  have E₂ : b^2+2*a*c = 4*d^2-2*h+4*j := by
    linear_combination (he (-1) + he 1 - 2*he 0)/2 - E₄
  have ha : a=1 ∨ a= -1 := by
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using E₄ : a^2 = (1:ℝ)^2))
  have hc := sq_eq_sq_iff_eq_or_eq_neg.mp E₀
  rcases ha with ha | ha <;> rcases hc with hc | hc <;> rw [ha] at E₃ E₂ <;> rw [hc] at E₁ E₂
  all_goals
    first
    | have hb : b = 2*d := by linarith only [E₃]
      rw [hb] at E₁ E₂
    | have hb : b = -(2*d) := by linarith only [E₃]
      rw [hb] at E₁ E₂
  all_goals
    first
    | exfalso; nlinarith only [E₂,hj]
    | have hz : d*h = 0 := by linarith only [E₁]
      exact ⟨(mul_eq_zero.mp hz).resolve_right (ne_of_gt hh),by nlinarith only [E₂]⟩

/-- Squares in the rational-function field which belong to the polynomial ring already
have a polynomial square root, by integral closedness. -/
theorem pinDiscriminant_fraction_square_rigid {d h j : ℝ} (hh : 0 < h) (hj : 0 < j)
    (p : RatFunc ℝ) (hp : p^2 = algebraMap ℝ[X] (RatFunc ℝ) (pinDiscriminant d h j)) :
    d = 0 ∧ j = h := by
  have hInt : IsIntegral ℝ[X] (p^2) := hp ▸ isIntegral_algebraMap
  obtain ⟨q,hq⟩ := (isIntegrallyClosed_iff (RatFunc ℝ)).mp
    (inferInstance : IsIntegrallyClosed ℝ[X]) (hInt.of_pow (by decide : 0 < 2))
  apply pinDiscriminant_square_rigid hh hj (p := q)
  apply (IsFractionRing.injective ℝ[X] (RatFunc ℝ))
  rw [map_pow,hq,hp]

end
end ErdosPinnedDistances
