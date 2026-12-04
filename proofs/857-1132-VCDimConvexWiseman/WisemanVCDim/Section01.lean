/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Adapted 2026-12-04 to split the original proof at its section boundaries. See NOTICE. -/
module

public import FormalConjecturesForMathlib.Combinatorics.Additive.VCDim
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# Additive VCₙ dimension of convex sets in ℝⁿ⁺¹

This file proves that every convex set in $\mathbb{R}^{n+1}$ has additive $\mathrm{VC}_n$
dimension at most $2$ for every $n \ge 2$, and at most $3$ for $n = 1$ (hence at most $3$ for
every $n \ge 1$).

The proof for $n \ge 2$ proceeds in four elementary steps:
1. **Openness and generic perturbation:** Shattering a finite $n$-dimensional $3 \times \dots \times 3$
   grid by translates of a convex set is an open condition, so we may perturb the grid vectors and
   the translation vectors into general position where every $(n + 1) \times (n + 1)$ minor of
   every apex-shifted difference matrix is non-zero and no translation difference lies in the span
   of $n$ grid edges.
2. **$3^{n-2}$ odd-parity chamber count:** In the $(n - 1)$-dimensional kernel $W$ of the
   grid-sum map, each of the $3^{n-2}$ choices of $(n - 2)$ coordinate zeros on the first $n - 2$
   factors determines a unique line whose non-zero vectors force opposite sign types on the last
   two factors (by strict extremality of all $3^n$ grid sums). This yields a bijection showing
   that the sum of door-ray counts over all apexes $a \in \{0, 1, 2\}^n$ equals $3^{n-2}$ (odd),
   so some apex $a^*$ has an odd number of door rays.
3. **Bipartite parity handshaking:** For the two subsets $S_+$ (missing the $2$ points varying
   only on coordinate $n - 1$ from $a^*$) and $S_-$ (missing the $2^{n-1}$ points differing from
   $a^*$ on all coordinates $< n - 1$), the incidence count between vertices and door $(n - 2)$-faces
   of the feasible polyhedron $P(y(S_-) - y(S_+))$ is odd, forcing a vertex whose zero set either
   hits coordinate $n - 1$ or hits all $n - 1$ coordinates $< n - 1$.
4. **Primal convex combination:** In either case, the vertex yields an explicit non-negative
   linear representation of $y(S_-) - y(S_+)$ that places an excluded grid point inside the convex
   hull of included grid points, contradicting convexity.

The base case $n = 1$ ($\mathbb{R}^2$) follows from Radon's theorem on $4$ points in $\mathbb{R}^2$
and a two-subset complementary convex-combination dichotomy.
-/

namespace VCDimConvexLib

/- ### Section 1: Transport and convex shattering openness -/

/-- Additive $\mathrm{VC}_n$ dimension is preserved under additive group isomorphisms. -/
lemma hasAddVCNDimAtMost_of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {C : Set G} {n d : ℕ} (e : G ≃+ H) (h : HasAddVCNDimAtMost (e '' C) n d) :
    HasAddVCNDimAtMost C n d := by
  intro x y hxy
  apply h (fun k a => e (x k a)) (fun s => e (y s))
  intro i s
  have hsum : e (y s) + ∑ k, e (x k (i k)) = e (y s + ∑ k, x k (i k)) := by
    rw [map_add, map_sum]
  rw [hsum, Set.mem_image]
  constructor
  · rintro ⟨z, hz, hez⟩
    rw [e.injective hez] at hz
    exact (hxy i s).mp hz
  · intro hi
    exact ⟨y s + ∑ k, x k (i k), (hxy i s).mpr hi, rfl⟩

/-- Grid sum of `x : Fin n → Fin (d + 1) → E` at multi-index `i`. -/
def gridPt {n d : ℕ} {E : Type*} [AddCommMonoid E]
    (x : Fin n → Fin (d + 1) → E) (i : Fin n → Fin (d + 1)) : E :=
  ∑ k : Fin n, x k (i k)

/-- Strict separation of every excluded point from the convex hull of all included points. -/
lemma exists_strict_separator_of_shatters {n d : ℕ}
    {C : Set (Fin (n + 1) → ℝ)} (hC : Convex ℝ C)
    {x : Fin n → Fin (d + 1) → (Fin (n + 1) → ℝ)}
    {y : Set (Fin n → Fin (d + 1)) → (Fin (n + 1) → ℝ)}
    (hxy : ∀ i s, y s + gridPt x i ∈ C ↔ i ∈ s) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (x' : Fin n → Fin (d + 1) → (Fin (n + 1) → ℝ))
        (y' : Set (Fin n → Fin (d + 1)) → (Fin (n + 1) → ℝ)),
        (∀ k a r, |x' k a r - x k a r| < ε) →
        (∀ s r, |y' s r - y s r| < ε) →
        ∃ C' : Set (Fin (n + 1) → ℝ), Convex ℝ C' ∧
          ∀ i s, y' s + gridPt x' i ∈ C' ↔ i ∈ s := by
  classical
  let P : Set (Fin (n + 1) → ℝ) :=
    {p | ∃ (s : Set (Fin n → Fin (d + 1))) (i : Fin n → Fin (d + 1)),
      i ∈ s ∧ p = y s + gridPt x i}
  have hP_fin : P.Finite := by
    have hsub : P ⊆ (fun q : Set (Fin n → Fin (d + 1)) × (Fin n → Fin (d + 1)) =>
        y q.1 + gridPt x q.2) '' Set.univ := by
      rintro p ⟨s, i, _, rfl⟩
      exact ⟨(s, i), trivial, rfl⟩
    exact (Set.finite_univ.image _).subset hsub
  have hP_sub : P ⊆ C := by
    rintro p ⟨s, i, hi, rfl⟩
    exact (hxy i s).mpr hi
  let K : Set (Fin (n + 1) → ℝ) := convexHull ℝ P
  have hK_conv : Convex ℝ K := convex_convexHull ℝ P
  have hK_closed : IsClosed K := (hP_fin.isCompact_convexHull ℝ).isClosed
  have hK_sub : K ⊆ C := convexHull_min hP_sub hC
  let Out : Finset (Set (Fin n → Fin (d + 1)) × (Fin n → Fin (d + 1))) :=
    Finset.univ.filter (fun q => q.2 ∉ q.1)
  have hsep : ∀ q ∈ Out, ∃ (f : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (u : ℝ),
      (∀ p ∈ K, f p < u) ∧ u < f (y q.1 + gridPt x q.2) := by
    intro q hq
    have hnot : q.2 ∉ q.1 := (Finset.mem_filter.mp hq).2
    have hnotK : y q.1 + gridPt x q.2 ∉ K := fun hmem =>
      hnot ((hxy q.2 q.1).mp (hK_sub hmem))
    exact geometric_hahn_banach_closed_point hK_conv hK_closed hnotK
  choose f u hfu using hsep
  -- Bound the operator-like L1 norm of each functional f q
  let M : Set (Fin n → Fin (d + 1)) × (Fin n → Fin (d + 1)) → ℝ := fun q =>
    if hq : q ∈ Out then ∑ r : Fin (n + 1), |f q hq (Pi.single r 1)| else 0
  have hf_bound : ∀ (q : _) (hq : q ∈ Out) (v : Fin (n + 1) → ℝ) (δ : ℝ),
      0 ≤ δ → (∀ r, |v r| ≤ δ) → |f q hq v| ≤ M q * δ := by
    intro q hq v δ hδ hv
    have hv_eq : v = ∑ r : Fin (n + 1), v r • (Pi.single r (1 : ℝ) : Fin (n + 1) → ℝ) := by
      ext r
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_eq, map_sum]
    calc |∑ r : Fin (n + 1), f q hq (v r • Pi.single r 1)|
        ≤ ∑ r : Fin (n + 1), |f q hq (v r • Pi.single r 1)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin (n + 1), |v r| * |f q hq (Pi.single r 1)| := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_smul, smul_eq_mul, abs_mul]
      _ ≤ ∑ r : Fin (n + 1), δ * |f q hq (Pi.single r 1)| := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact mul_le_mul_of_nonneg_right (hv r) (abs_nonneg _)
      _ = (∑ r : Fin (n + 1), |f q hq (Pi.single r 1)|) * δ := by
          rw [← Finset.mul_sum, mul_comm]
      _ = M q * δ := by simp [M, hq]
  -- Pick a single ε > 0 working for every q ∈ Out and every included point (s', i')
  let InSet : Finset (Set (Fin n → Fin (d + 1)) × (Fin n → Fin (d + 1))) :=
    Finset.univ.filter (fun q => q.2 ∈ q.1)
  have hmargin : ∀ (q : _) (hq : q ∈ Out), ∃ εq : ℝ, 0 < εq ∧
      (∀ p ∈ InSet, f q hq (y p.1 + gridPt x p.2) + (M q + 1) * ((n + 1 : ℝ) * εq) < u q hq) ∧
      u q hq + (M q + 1) * ((n + 1 : ℝ) * εq) < f q hq (y q.1 + gridPt x q.2) := by
    intro q hq
    have hMnn : 0 ≤ M q := by
      simp only [M, hq, dite_true]
      exact Finset.sum_nonneg fun r _ => abs_nonneg _
    have hdenom_pos : 0 < (M q + 1) * (n + 1 : ℝ) := by positivity
    -- Minimum gap over InSet ∪ {q}
    let gapOut : ℝ := f q hq (y q.1 + gridPt x q.2) - u q hq
    have hgapOut_pos : 0 < gapOut := sub_pos.mpr (hfu q hq).2
    let gaps : Finset ℝ := insert gapOut (InSet.image (fun p => u q hq - f q hq (y p.1 + gridPt x p.2)))
    have hgaps_ne : gaps.Nonempty := Finset.insert_nonempty _ _
    let g : ℝ := gaps.min' hgaps_ne
    have hg_pos : 0 < g := by
      rw [Finset.lt_min'_iff]
      intro val hval
      rcases Finset.mem_insert.mp hval with rfl | hmem
      · exact hgapOut_pos
      · rcases Finset.mem_image.mp hmem with ⟨p, hp, rfl⟩
        have hpK : y p.1 + gridPt x p.2 ∈ K :=
          subset_convexHull ℝ P ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, rfl⟩
        exact sub_pos.mpr ((hfu q hq).1 _ hpK)
    refine ⟨g / (2 * ((M q + 1) * (n + 1 : ℝ))), by positivity, ?_, ?_⟩
    · intro p hp
      have hle : g ≤ u q hq - f q hq (y p.1 + gridPt x p.2) :=
        Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
      have hprod : (M q + 1) * ((n + 1 : ℝ) * (g / (2 * ((M q + 1) * (n + 1 : ℝ))))) = g / 2 := by
        field_simp [hdenom_pos.ne']
      linarith
    · have hle : g ≤ gapOut := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
      have hprod : (M q + 1) * ((n + 1 : ℝ) * (g / (2 * ((M q + 1) * (n + 1 : ℝ))))) = g / 2 := by
        field_simp [hdenom_pos.ne']
      linarith
  choose εq hεq_pos hεq_in hεq_out using hmargin
  let epsSet : Finset ℝ := insert 1 (Out.attach.image (fun q => εq q.1 q.2))
  have heps_ne : epsSet.Nonempty := Finset.insert_nonempty _ _
  let ε : ℝ := epsSet.min' heps_ne
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro val hval
    rcases Finset.mem_insert.mp hval with rfl | hmem
    · norm_num
    · rcases Finset.mem_image.mp hmem with ⟨q, _, rfl⟩
      exact hεq_pos q.1 q.2
  refine ⟨ε, hε_pos, ?_⟩
  intro x' y' hx' hy'
  let P' : Set (Fin (n + 1) → ℝ) :=
    {p | ∃ (s : Set (Fin n → Fin (d + 1))) (i : Fin n → Fin (d + 1)),
      i ∈ s ∧ p = y' s + gridPt x' i}
  refine ⟨convexHull ℝ P', convex_convexHull ℝ P', ?_⟩
  intro i s
  constructor
  · intro hmem
    by_contra hi
    have hq : (s, i) ∈ Out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hε_le : ε ≤ εq (s, i) hq :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨(s, i), hq⟩, Finset.mem_attach _ _, rfl⟩))
    have hdiff_bound : ∀ (s₁ : Set (Fin n → Fin (d + 1))) (i₁ : Fin n → Fin (d + 1)),
        |f (s, i) hq ((y' s₁ + gridPt x' i₁) - (y s₁ + gridPt x i₁))| ≤
          (M (s, i) + 1) * ((n + 1 : ℝ) * εq (s, i) hq) := by
      intro s₁ i₁
      have hcoord : ∀ r : Fin (n + 1),
          |((y' s₁ + gridPt x' i₁) - (y s₁ + gridPt x i₁)) r| ≤ (n + 1 : ℝ) * ε := by
        intro r
        have hrew : ((y' s₁ + gridPt x' i₁) - (y s₁ + gridPt x i₁)) r =
            (y' s₁ r - y s₁ r) + ∑ k : Fin n, (x' k (i₁ k) r - x k (i₁ k) r) := by
          simp [gridPt, Finset.sum_apply, Finset.sum_sub_distrib]
          ring
        rw [hrew]
        calc |(y' s₁ r - y s₁ r) + ∑ k : Fin n, (x' k (i₁ k) r - x k (i₁ k) r)|
            ≤ |y' s₁ r - y s₁ r| + |∑ k : Fin n, (x' k (i₁ k) r - x k (i₁ k) r)| := abs_add_le _ _
          _ ≤ |y' s₁ r - y s₁ r| + ∑ k : Fin n, |x' k (i₁ k) r - x k (i₁ k) r| :=
              add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ε + ∑ _k : Fin n, ε :=
              add_le_add (le_of_lt (hy' s₁ r))
                (Finset.sum_le_sum fun k _ => le_of_lt (hx' k (i₁ k) r))
          _ = (n + 1 : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hb := hf_bound (s, i) hq _ ((n + 1 : ℝ) * ε) (by positivity) hcoord
      have hMnn : 0 ≤ M (s, i) := by
        simp only [M, hq, dite_true]
        exact Finset.sum_nonneg fun r _ => abs_nonneg _
      have hstep : M (s, i) * ((n + 1 : ℝ) * ε) ≤ (M (s, i) + 1) * ((n + 1 : ℝ) * εq (s, i) hq) := by
        have h1 : M (s, i) * ((n + 1 : ℝ) * ε) ≤ (M (s, i) + 1) * ((n + 1 : ℝ) * ε) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h2 : (M (s, i) + 1) * ((n + 1 : ℝ) * ε) ≤
            (M (s, i) + 1) * ((n + 1 : ℝ) * εq (s, i) hq) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hε_le (by positivity)) (by linarith)
        exact h1.trans h2
      exact hb.trans hstep
    -- Every point of P' has f (s, i) hq p < u (s, i) hq
    have hP'_lt : P' ⊆ {p | f (s, i) hq p < u (s, i) hq} := by
      rintro p ⟨s₁, i₁, hi₁, rfl⟩
      have hpIn : (s₁, i₁) ∈ InSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩
      have hb := hdiff_bound s₁ i₁
      have hlin : f (s, i) hq (y' s₁ + gridPt x' i₁) - f (s, i) hq (y s₁ + gridPt x i₁) =
          f (s, i) hq ((y' s₁ + gridPt x' i₁) - (y s₁ + gridPt x i₁)) := by
        rw [map_sub]
      have hle := (abs_le.mp hb).2
      have hin := hεq_in (s, i) hq (s₁, i₁) hpIn
      change f (s, i) hq (y' s₁ + gridPt x' i₁) < u (s, i) hq
      linarith
    have hconv_lt : Convex ℝ {p | f (s, i) hq p < u (s, i) hq} := by
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      change f (s, i) hq (a • p₁ + b • p₂) < u (s, i) hq
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 : a * f (s, i) hq p₁ + b * f (s, i) hq p₂ < a * u (s, i) hq + b * u (s, i) hq := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hp₂
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp₁ ha')
            (mul_le_mul_of_nonneg_left (le_of_lt hp₂) hb)
      have h2 : a * u (s, i) hq + b * u (s, i) hq = u (s, i) hq := by
        calc a * u (s, i) hq + b * u (s, i) hq = (a + b) * u (s, i) hq := (add_mul _ _ _).symm
          _ = u (s, i) hq := by rw [hab, one_mul]
      linarith
    have hlt_u : f (s, i) hq (y' s + gridPt x' i) < u (s, i) hq :=
      convexHull_min hP'_lt hconv_lt hmem
    -- On the other hand, y' s + gridPt x' i has f > u
    have hb := hdiff_bound s i
    have hlin : f (s, i) hq (y' s + gridPt x' i) - f (s, i) hq (y s + gridPt x i) =
        f (s, i) hq ((y' s + gridPt x' i) - (y s + gridPt x i)) := by
      rw [map_sub]
    have hge := (abs_le.mp hb).1
    have hout := hεq_out (s, i) hq
    linarith
  · intro hi
    exact subset_convexHull ℝ P' ⟨s, i, hi, rfl⟩

/-- Every grid point in a shattered grid has a strictly supporting linear functional. -/
lemma exists_strict_normal_of_shatters {n d : ℕ}
    {C : Set (Fin (n + 1) → ℝ)} (hC : Convex ℝ C)
    {x : Fin n → Fin (d + 1) → (Fin (n + 1) → ℝ)}
    {y : Set (Fin n → Fin (d + 1)) → (Fin (n + 1) → ℝ)}
    (hxy : ∀ i s, y s + gridPt x i ∈ C ↔ i ∈ s)
    (j : Fin n → Fin (d + 1)) :
    ∃ w : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ,
      ∀ (k : Fin n) (b : Fin (d + 1)), b ≠ j k → w (x k b - x k (j k)) < 0 := by
  classical
  let s : Set (Fin n → Fin (d + 1)) := {i | i ≠ j}
  let P : Set (Fin (n + 1) → ℝ) := (fun i => y s + gridPt x i) '' s
  have hP_fin : P.Finite := Set.toFinite P
  have hP_sub : P ⊆ C := by
    rintro _ ⟨i, hi, rfl⟩
    exact (hxy i s).mpr hi
  have hnot : y s + gridPt x j ∉ convexHull ℝ P := fun hmem => by
    have hj : j ∈ s := (hxy j s).mp (convexHull_min hP_sub hC hmem)
    exact hj rfl
  obtain ⟨f, u, hlt, hgt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ P) (hP_fin.isCompact_convexHull ℝ).isClosed hnot
  refine ⟨f.toLinearMap, fun k b hb => ?_⟩
  let i : Fin n → Fin (d + 1) := Function.update j k b
  have hi_ne : i ≠ j := fun heq => hb (by simpa [i] using congrFun heq k)
  have hi_mem : y s + gridPt x i ∈ convexHull ℝ P :=
    subset_convexHull ℝ P ⟨i, hi_ne, rfl⟩
  have hlti : f (y s + gridPt x i) < f (y s + gridPt x j) := (hlt _ hi_mem).trans hgt
  have hdiff : (y s + gridPt x i) - (y s + gridPt x j) = x k b - x k (j k) := by
    ext r
    have hsum : gridPt x i r - gridPt x j r = x k b r - x k (j k) r := by
      simp only [gridPt, Finset.sum_apply, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single k]
      · simp [i]
      · intro k' _ hk'
        simp [i, Function.update_of_ne hk']
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith
  change f (x k b - x k (j k)) < 0
  rw [← hdiff, map_sub]
  linarith

end VCDimConvexLib
