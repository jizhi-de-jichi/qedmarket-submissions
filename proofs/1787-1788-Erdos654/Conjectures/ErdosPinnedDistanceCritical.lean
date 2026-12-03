import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! Classification of the critical set after translation and orthogonal diagonalization of the
quartic in the paraboloid-lift proof. Coordinates are the two real entries after that change. -/

namespace ErdosPinnedDistances
open Polynomial
open scoped Polynomial

def radiusSq (p : ℝ × ℝ) : ℝ := p.1^2 + p.2^2

/-- Divide the two critical equations by their common, nonzero leading coefficient. -/
def criticalSet (b c u v : ℝ) : Set (ℝ × ℝ) :=
  {p | (radiusSq p - b) * p.1 = u ∧ (radiusSq p - c) * p.2 = v}

private noncomputable def radialPolynomial (b c u v : ℝ) : ℝ[X] :=
  X * (X - C b)^2 * (X - C c)^2 - C (u^2) * (X - C c)^2 - C (v^2) * (X - C b)^2

private theorem radialPolynomial_ne_zero (b c u v : ℝ) : radialPolynomial b c u v ≠ 0 := by
  have hd : (radialPolynomial b c u v).natDegree = 5 := by
    unfold radialPolynomial
    compute_degree!
  intro he
  simp [he] at hd

theorem critical_radius_isRoot {b c u v : ℝ} {p : ℝ × ℝ} (h : p ∈ criticalSet b c u v) :
    (radialPolynomial b c u v).IsRoot (radiusSq p) := by
  obtain ⟨h₁,h₂⟩ := h
  simp only [Polynomial.IsRoot.def, radialPolynomial, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  rw [← h₁, ← h₂]
  unfold radiusSq
  ring

private theorem finite_square_fiber (r : ℝ) : Set.Finite {x : ℝ | x^2 = r} := by
  let q : ℝ[X] := X^2 - C r
  have hd : q.natDegree = 2 := by dsimp [q]; compute_degree!
  have hq : q ≠ 0 := by intro he; simp [he] at hd
  apply (finite_setOfPred_isRoot hq).subset
  intro x hx
  simp [Polynomial.IsRoot.def, q, show x^2 = r from hx]

private theorem finite_critical_slice {b c u v s : ℝ} (h : s ≠ b ∨ s ≠ c) :
    Set.Finite {p ∈ criticalSet b c u v | radiusSq p = s} := by
  rcases h with hb | hc
  · let k := u / (s - b)
    apply ((Set.finite_singleton k).prod (finite_square_fiber (s-k^2))).subset
    rintro ⟨x,y⟩ ⟨⟨hx,_⟩,hs⟩
    rw [hs] at hx
    have hk : x = k := (eq_div_iff (sub_ne_zero.mpr hb)).mpr (by simpa only [mul_comm] using hx)
    exact ⟨hk, by change y^2 = s-k^2; change x^2+y^2 = s at hs; rw [← hk]; linarith⟩
  · let k := v / (s - c)
    apply ((finite_square_fiber (s-k^2)).prod (Set.finite_singleton k)).subset
    rintro ⟨x,y⟩ ⟨⟨_,hy⟩,hs⟩
    rw [hs] at hy
    have hk : y = k := (eq_div_iff (sub_ne_zero.mpr hc)).mpr (by simpa only [mul_comm] using hy)
    exact ⟨by change x^2 = s-k^2; change x^2+y^2 = s at hs; rw [← hk]; linarith, hk⟩

/-- An infinite critical set forces equal quadratic coefficients and vanishing linear part.
In this case all critical points lie at the origin or at one squared radius. -/
theorem criticalSet_finite_or_radial (b c u v : ℝ) :
    (criticalSet b c u v).Finite ∨
      (b = c ∧ u = 0 ∧ v = 0 ∧ ∀ p ∈ criticalSet b c u v, p = (0,0) ∨ radiusSq p = b) := by
  by_cases deg : b = c ∧ u = 0 ∧ v = 0
  · right
    refine ⟨deg.1,deg.2.1,deg.2.2, ?_⟩
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases hs : radiusSq (x,y) = b
    · exact Or.inr hs
    apply Or.inl
    rw [deg.2.1] at hx
    rw [← deg.1,deg.2.2] at hy
    exact Prod.ext ((mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hs))
      ((mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr hs))
  left
  have roots := finite_setOfPred_isRoot (radialPolynomial_ne_zero b c u v)
  let S (s : ℝ) := {p ∈ criticalSet b c u v | radiusSq p = s}
  have hf (s : ℝ) : (S s).Finite := by
    by_cases h : s ≠ b ∨ s ≠ c
    · exact finite_critical_slice h
    push Not at h
    apply Set.finite_empty.subset
    rintro p ⟨⟨hx,hy⟩,hs⟩
    rw [hs,h.1] at hx
    rw [hs,h.2] at hy
    simp only [sub_self, zero_mul] at hx hy
    exact (deg ⟨h.1.symm.trans h.2, hx.symm, hy.symm⟩).elim
  apply (roots.biUnion (fun s _ => hf s)).subset
  intro p hp
  exact Set.mem_iUnion₂.mpr ⟨radiusSq p, critical_radius_isRoot hp, hp, rfl⟩

end ErdosPinnedDistances
