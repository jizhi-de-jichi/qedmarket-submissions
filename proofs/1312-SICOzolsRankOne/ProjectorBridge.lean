module

public import OQP23Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

open OpenQuantumProblem23
open Matrix

namespace SIC

/-- Every rank-one Hermitian idempotent is the outer product of a unit vector. -/
theorem exists_normalized_of_projector {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (hP : P.IsHermitian) (hIdem : P ^ 2 = P) (hRank : P.rank = 1) :
    ∃ ψ : StateVector d, IsNormalized ψ ∧ P = vecMulVec ψ (fun i => star (ψ i)) := by
  classical
  obtain ⟨index, hunique⟩ :=
    Fintype.card_eq_one_iff.mp (hP.rank_eq_card_non_zero_eigs.symm.trans hRank)
  let e : Fin d → ℂ := fun i => (hP.eigenvalues i : ℂ)
  let U := hP.eigenvectorUnitary
  have hD : Unitary.conjStarAlgAut ℂ _ (star U) P = diagonal e :=
    hP.conjStarAlgAut_star_eigenvectorUnitary
  have hDiag : diagonal e ^ 2 = diagonal e := by
    rw [← hD, ← map_pow, hIdem]
  have hMul (i : Fin d) : e i * e i = e i := by
    rw [pow_two, diagonal_mul_diagonal] at hDiag
    simpa using congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i i) hDiag
  have hOne : e index = 1 := by
    have hne : e index ≠ 0 := by simpa [e] using index.property
    exact mul_left_cancel₀ hne (by simpa using hMul index)
  have hZero (i : Fin d) (hi : i ≠ (index : Fin d)) : e i = 0 := by
    by_contra hn
    have hn' : hP.eigenvalues i ≠ 0 := by simpa [e] using hn
    exact hi (congrArg Subtype.val (hunique ⟨i, hn'⟩))
  refine ⟨hP.eigenvectorBasis index, hP.eigenvectorBasis.orthonormal.1 index, ?_⟩
  change P = vecMulVec (fun i => hP.eigenvectorBasis index i)
    (fun i => star (hP.eigenvectorBasis index i))
  have hPT : P = Unitary.conjStarAlgAut ℂ _ U (diagonal e) := hP.spectral_theorem
  conv_lhs => rw [hPT, Unitary.conjStarAlgAut_apply]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, vecMulVec_apply]
  rw [Finset.sum_eq_single (index : Fin d)]
  · simp [hOne, U]
  · intro k _ hk
    simp [hZero k hk]
  · simp

private theorem trace_outer_mul {d : ℕ} (ψ φ : StateVector d) :
    (vecMulVec ψ (fun i => star (ψ i)) * vecMulVec φ (fun i => star (φ i))).trace =
      (overlapSq ψ φ : ℂ) := by
  rw [vecMulVec_mul_vecMulVec]
  rw [vecMulVec_smul, trace_smul, trace_vecMulVec]
  change (∑ i, star (ψ i) * φ i) * (∑ i, ψ i * star (φ i)) =
    (Complex.normSq (∑ i, star (ψ i) * φ i) : ℂ)
  rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  congr 1
  change _ = star (∑ i, star (ψ i) * φ i)
  simp [star_sum, star_mul, mul_comm]

/-- Trace overlaps of rank-one projectors are squared overlaps of their unit vectors. -/
theorem hasSICPOVM_of_projectors (d : ℕ)
    (P : Fin d × Fin d → Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ p, (P p).conjTranspose = P p ∧ (P p) ^ 2 = P p ∧ (P p).rank = 1)
    (hTrace : ∀ p q, p ≠ q → (P p * P q).trace = 1 / ((d : ℂ) + 1)) :
    HasSICPOVM d := by
  classical
  choose ψ hNorm hOuter using
    fun p => exists_normalized_of_projector (P p) (hP p).1 (hP p).2.1 (hP p).2.2
  let index : Fin (d ^ 2) ≃ Fin d × Fin d := by
    rw [pow_two]
    exact finProdFinEquiv.symm
  refine ⟨ψ ∘ index, fun i => hNorm (index i), ?_⟩
  intro i j hij
  have h := hTrace (index i) (index j) (fun h => hij (index.injective h))
  rw [hOuter, hOuter, trace_outer_mul] at h
  change overlapSq (ψ (index i)) (ψ (index j)) = _
  apply Complex.ofReal_injective
  simpa [sicOverlapSq, one_div] using h

end SIC
