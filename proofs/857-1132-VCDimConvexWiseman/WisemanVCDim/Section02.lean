/-
Copyright 2026 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0

Adapted 2026-12-04 to split the original proof at its section boundaries.
Proof bodies are unchanged. See NOTICE.
-/

module

public import WisemanVCDim.Section01

@[expose] public section

namespace VCDimConvexLib

/- ### Section 2: 1-variable line-segment generic perturbation -/

/-- Avoiding a finite family of non-zero polynomial-along-lines functions inside an open box. -/
lemma exists_in_ball_forall_ne_zero {M : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → (Fin M → ℝ) → ℝ)
    (hcont : ∀ m, Continuous (F m))
    (hwit : ∀ m, ∃ w, F m w ≠ 0)
    (hpoly : ∀ m (z w : Fin M → ℝ), ∃ p : Polynomial ℝ,
      ∀ t : ℝ, p.eval t = F m ((1 - t) • z + t • w))
    (z₀ : Fin M → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : Fin M → ℝ, (∀ r, |z r - z₀ r| < ε) ∧ (∀ m, F m z ≠ 0) := by
  classical
  suffices h : ∀ (S : Finset ι), ∃ (z : Fin M → ℝ) (δ : ℝ), 0 < δ ∧
      (∀ r, |z r - z₀ r| + δ ≤ ε) ∧
      (∀ m ∈ S, ∀ z', (∀ r, |z' r - z r| < δ) → F m z' ≠ 0) by
    obtain ⟨z, δ, hδ, hbox, hnz⟩ := h Finset.univ
    refine ⟨z, fun r => by linarith [hbox r], fun m => hnz m (Finset.mem_univ m) z (fun r => by simpa using hδ)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨z₀, ε, hε, fun r => by simp, fun m hm => (Finset.notMem_empty m hm).elim⟩
  | @insert m₀ S' hm₀ ih =>
    obtain ⟨z, δ, hδ, hbox, hnz⟩ := ih
    obtain ⟨w, hw⟩ := hwit m₀
    obtain ⟨p, hp⟩ := hpoly m₀ z w
    have hp_ne : p ≠ 0 := by
      intro h0
      have h1 := hp 1
      simp [h0] at h1
      exact hw h1.symm
    -- Bound |w r - z r|
    let R : ℝ := 1 + ∑ r : Fin M, |w r - z r|
    have hR_pos : 0 < R := by
      have : 0 ≤ ∑ r : Fin M, |w r - z r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hdiff_le : ∀ r, |w r - z r| ≤ R := fun r => by
      have hle : |w r - z r| ≤ ∑ r' : Fin M, |w r' - z r'| :=
        Finset.single_le_sum (f := fun r' => |w r' - z r'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
      linarith
    -- Pick t* ∈ (0, δ / (2 * R)) which is not a root of p
    let η : ℝ := δ / (2 * R)
    have hη_pos : 0 < η := by positivity
    have hinf : (Set.Ioo (0 : ℝ) η).Infinite := Set.Ioo_infinite hη_pos
    have hfin_roots : ({t : ℝ | p.eval t = 0}).Finite := by
      have hsub : {t : ℝ | p.eval t = 0} ⊆ (p.roots.toFinset : Set ℝ) := by
        intro t ht
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hp_ne).mpr ht))
      exact (Finset.finite_toSet _).subset hsub
    obtain ⟨t, ht_Ioo, ht_nroot⟩ := (hinf.sdiff hfin_roots).nonempty
    have ht_pos : 0 < t := ht_Ioo.1
    have ht_lt : t < η := ht_Ioo.2
    let z' : Fin M → ℝ := (1 - t) • z + t • w
    have hz'_close : ∀ r, |z' r - z r| < δ / 2 := by
      intro r
      have heq : z' r - z r = t * (w r - z r) := by
        simp only [z', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq, abs_mul, abs_of_pos ht_pos]
      calc t * |w r - z r| ≤ t * R := mul_le_mul_of_nonneg_left (hdiff_le r) (le_of_lt ht_pos)
        _ < η * R := mul_lt_mul_of_pos_right ht_lt hR_pos
        _ = δ / 2 := by dsimp [η]; field_simp [hR_pos.ne']
    have hFm₀_ne : F m₀ z' ≠ 0 := by
      rw [← hp t]
      exact ht_nroot
    -- By continuity of F m₀ at z', find δ₁ > 0 on which F m₀ ≠ 0
    have hopen : IsOpen {u : Fin M → ℝ | F m₀ u ≠ 0} :=
      isOpen_ne.preimage (hcont m₀)
    obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.isOpen_iff.mp hopen z' hFm₀_ne
    let δ' : ℝ := min (δ / 2) δ₁
    have hδ'_pos : 0 < δ' := lt_min (by positivity) hδ₁_pos
    refine ⟨z', δ', hδ'_pos, ?_, ?_⟩
    · intro r
      have h1 : |z' r - z₀ r| ≤ |z' r - z r| + |z r - z₀ r| := by
        have := abs_add_le (z' r - z r) (z r - z₀ r)
        simpa [sub_add_sub_cancel] using this
      have h2 := hz'_close r
      have h3 : δ' ≤ δ / 2 := min_le_left _ _
      linarith [hbox r]
    · intro m hm u hu
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · apply hball
        rw [Metric.mem_ball, dist_pi_lt_iff hδ₁_pos]
        intro r
        rw [Real.dist_eq]
        exact (hu r).trans_le (min_le_right _ _)
      · apply hnz m hm' u
        intro r
        have h1 : |u r - z r| ≤ |u r - z' r| + |z' r - z r| := by
          have := abs_add_le (u r - z' r) (z' r - z r)
          simpa [sub_add_sub_cancel] using this
        have h2 := hz'_close r
        have h3 : δ' ≤ δ / 2 := min_le_left _ _
        linarith [hu r]

/-- Index type for the `2n` non-apex columns associated with an apex `a : Fin n → Fin 3`. -/
abbrev NonApexIdx (n : ℕ) (a : Fin n → Fin 3) := {p : Fin n × Fin 3 // p.2 ≠ a p.1}

/-- The `(n + 1) × (n + 1)` matrix formed by selecting `n + 1` columns from the apex-shifted
differences `x k b - x k (a k)`. -/
def subDiffMatrix {n : ℕ} (x : Fin n → Fin 3 → (Fin (n + 1) → ℝ))
    (a : Fin n → Fin 3) (cols : Fin (n + 1) → NonApexIdx n a) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun r j => x (cols j).1.1 (cols j).1.2 r - x (cols j).1.1 (a (cols j).1.1) r

/-- Generic position condition on `x`: every injective selection of `n + 1` apex-shifted columns
has non-zero determinant. -/
def IsGenericGrid {n : ℕ} (x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)) : Prop :=
  ∀ (a : Fin n → Fin 3) (cols : Fin (n + 1) → NonApexIdx n a),
    Function.Injective cols → (subDiffMatrix x a cols).det ≠ 0

/-- Flatten `Fin n → Fin 3 → (Fin (n + 1) → ℝ)` to `Fin (n * 3 * (n + 1)) → ℝ`. -/
def gridEquiv (n : ℕ) : (Fin n × Fin 3 × Fin (n + 1)) ≃ Fin (n * 3 * (n + 1)) :=
  (Equiv.prodAssoc (Fin n) (Fin 3) (Fin (n + 1))).symm.trans
    ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)

/-- Every grid `x` can be arbitrarily slightly perturbed to a generic grid `x'`. -/
lemma exists_generic_grid_close {n : ℕ}
    (x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x' : Fin n → Fin 3 → (Fin (n + 1) → ℝ),
      (∀ k b r, |x' k b r - x k b r| < ε) ∧ IsGenericGrid x' := by
  classical
  let e := gridEquiv n
  let toX : (Fin (n * 3 * (n + 1)) → ℝ) → (Fin n → Fin 3 → (Fin (n + 1) → ℝ)) :=
    fun z k b r => z (e (k, b, r))
  let fromX : (Fin n → Fin 3 → (Fin (n + 1) → ℝ)) → (Fin (n * 3 * (n + 1)) → ℝ) :=
    fun x0 idx => let t := e.symm idx; x0 t.1 t.2.1 t.2.2
  let ι := Σ a : Fin n → Fin 3, {cols : Fin (n + 1) → NonApexIdx n a // Function.Injective cols}
  let F : ι → (Fin (n * 3 * (n + 1)) → ℝ) → ℝ :=
    fun m z => (subDiffMatrix (toX z) m.1 m.2.1).det
  have hcont : ∀ m : ι, Continuous (F m) := by
    intro m
    apply Continuous.matrix_det
    refine continuous_pi fun r => continuous_pi fun j => ?_
    exact (continuous_apply _).sub (continuous_apply _)
  have hwit : ∀ m : ι, ∃ w, F m w ≠ 0 := by
    intro ⟨a, ⟨cols, hinj⟩⟩
    let wX : Fin n → Fin 3 → (Fin (n + 1) → ℝ) := fun k b r =>
      if hb : b = a k then 0
      else if h : ∃ j : Fin (n + 1), cols j = ⟨(k, b), hb⟩ then
        if r = Classical.choose h then 1 else 0
      else 0
    refine ⟨fromX wX, ?_⟩
    have hto : toX (fromX wX) = wX := by
      ext k b r
      simp [toX, fromX]
    have hmat : subDiffMatrix (toX (fromX wX)) a cols = 1 := by
      rw [hto]
      ext r j
      simp only [subDiffMatrix, wX, Matrix.one_apply]
      have hne : (cols j).1.2 ≠ a (cols j).1.1 := (cols j).2
      have hex : ∃ j' : Fin (n + 1), cols j' = ⟨((cols j).1.1, (cols j).1.2), hne⟩ :=
        ⟨j, Subtype.ext rfl⟩
      have hch : Classical.choose hex = j := hinj (Classical.choose_spec hex)
      simp [hne, hex, hch]
    change (subDiffMatrix (toX (fromX wX)) a cols).det ≠ 0
    rw [hmat, Matrix.det_one]
    norm_num
  have hpoly : ∀ (m : ι) (z w : Fin (n * 3 * (n + 1)) → ℝ),
      ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t = F m ((1 - t) • z + t • w) := by
    intro ⟨a, ⟨cols, _⟩⟩ z w
    let Mpoly : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial ℝ) := fun r j =>
      let i1 := e ((cols j).1.1, (cols j).1.2, r)
      let i0 := e ((cols j).1.1, a (cols j).1.1, r)
      Polynomial.C (z i1 - z i0) + Polynomial.X * Polynomial.C ((w i1 - w i0) - (z i1 - z i0))
    refine ⟨Mpoly.det, fun t => ?_⟩
    have heval : (Polynomial.evalRingHom t) Mpoly.det =
        (Mpoly.map (Polynomial.evalRingHom t)).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
    change (Polynomial.evalRingHom t) Mpoly.det = (subDiffMatrix (toX ((1 - t) • z + t • w)) a cols).det
    rw [heval]
    congr 1
    ext r j
    rw [Matrix.map_apply]
    simp only [Polynomial.coe_evalRingHom, Mpoly, subDiffMatrix, toX, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  obtain ⟨z', hz'_close, hz'_nz⟩ := exists_in_ball_forall_ne_zero F hcont hwit hpoly (fromX x) hε
  refine ⟨toX z', ?_, ?_⟩
  · intro k b r
    have h := hz'_close (e (k, b, r))
    simpa [toX, fromX] using h
  · intro a cols hinj
    exact hz'_nz ⟨a, ⟨cols, hinj⟩⟩

/-- Perturb a single vector `u₀ ∈ ℝ^{n+1}` slightly so that `u - y₀` lies outside the linear span
of every `n`-tuple of columns from `V : ι → (Fin (n + 1) → ℝ)` (assuming every `n + 1` columns
have non-zero determinant, or simply each `n`-tuple is linearly independent). -/
lemma exists_vec_avoiding_n_spans {n : ℕ} {ι : Type*} [Fintype ι]
    (V : ι → (Fin (n + 1) → ℝ))
    (hspan : ∀ f : Fin n → ι, Function.Injective f →
      ∃ w : Fin (n + 1) → ℝ,
        (Matrix.of (fun r (j : Fin (n + 1)) =>
          if h : j.1 < n then V (f ⟨j.1, h⟩) r else w r)).det ≠ 0)
    (y₀ u₀ : Fin (n + 1) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Fin (n + 1) → ℝ,
      (∀ r, |u r - u₀ r| < ε) ∧
      ∀ (f : Fin n → ι), Function.Injective f →
        (Matrix.of (fun r (j : Fin (n + 1)) =>
          if h : j.1 < n then V (f ⟨j.1, h⟩) r else (u - y₀) r)).det ≠ 0 := by
  classical
  let κ := {f : Fin n → ι // Function.Injective f}
  let F : κ → (Fin (n + 1) → ℝ) → ℝ := fun f u =>
    (Matrix.of (fun r (j : Fin (n + 1)) =>
      if h : j.1 < n then V (f.1 ⟨j.1, h⟩) r else (u - y₀) r)).det
  have hcont : ∀ f : κ, Continuous (F f) := by
    intro f
    apply Continuous.matrix_det
    refine continuous_pi fun r => continuous_pi fun j => ?_
    by_cases h : j.1 < n
    · simp only [Matrix.of_apply, h, dite_true]; exact continuous_const
    · simp only [Matrix.of_apply, h, dite_false]
      exact (continuous_apply r).sub continuous_const
  have hwit : ∀ f : κ, ∃ w, F f w ≠ 0 := by
    intro f
    obtain ⟨w, hw⟩ := hspan f.1 f.2
    refine ⟨w + y₀, ?_⟩
    simpa [F] using hw
  have hpoly : ∀ (f : κ) (z w : Fin (n + 1) → ℝ),
      ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t = F f ((1 - t) • z + t • w) := by
    intro f z w
    let Mpoly : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial ℝ) := fun r j =>
      if h : j.1 < n then Polynomial.C (V (f.1 ⟨j.1, h⟩) r)
      else Polynomial.C (z r - y₀ r) + Polynomial.X * Polynomial.C (w r - z r)
    refine ⟨Mpoly.det, fun t => ?_⟩
    have heval : (Polynomial.evalRingHom t) Mpoly.det =
        (Mpoly.map (Polynomial.evalRingHom t)).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
    change (Polynomial.evalRingHom t) Mpoly.det =
      (Matrix.of (fun r (j : Fin (n + 1)) =>
        if h : j.1 < n then V (f.1 ⟨j.1, h⟩) r else (((1 - t) • z + t • w) - y₀) r)).det
    rw [heval]
    congr 1
    ext r j
    rw [Matrix.map_apply]
    by_cases h : j.1 < n
    · simp only [Polynomial.coe_evalRingHom, Mpoly, Matrix.of_apply, h, dite_true, Polynomial.eval_C]
    · simp only [Polynomial.coe_evalRingHom, Mpoly, Matrix.of_apply, h, dite_false,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  obtain ⟨u, hu_close, hu_nz⟩ := exists_in_ball_forall_ne_zero F hcont hwit hpoly u₀ hε
  exact ⟨u, hu_close, fun f hf => hu_nz ⟨f, hf⟩⟩

end VCDimConvexLib
