/-
Copyright 2026 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0

Adapted 2026-12-04 to split the original proof at its section boundaries.
Proof bodies are unchanged. See NOTICE.
-/

module

public import WisemanVCDim.Section02

@[expose] public section

namespace VCDimConvexLib

/- ### Section 3: Kernel space W and the 3^(n-2) odd-parity chamber theorem -/

/-- The kernel subspace `W` of sum-zero coefficients annihilating `x`. -/
def gridKernel {n : ℕ} (x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)) :
    Submodule ℝ (Fin n → Fin 3 → ℝ) where
  carrier := {α | (∀ k : Fin n, ∑ b : Fin 3, α k b = 0) ∧
    ∑ k : Fin n, ∑ b : Fin 3, α k b • x k b = 0}
  add_mem' {α β} hα hβ := by
    refine ⟨fun k => ?_, ?_⟩
    · simp [Finset.sum_add_distrib, hα.1 k, hβ.1 k]
    · simp [add_smul, Finset.sum_add_distrib, hα.2, hβ.2]
  zero_mem' := by simp
  smul_mem' c {α} hα := by
    refine ⟨fun k => ?_, ?_⟩
    · simp [← Finset.mul_sum, hα.1 k]
    · simp [mul_smul, ← Finset.smul_sum, hα.2]

/-- A canonical non-equal element of `Fin 3`. -/
def otherFin3 (a : Fin 3) : {b : Fin 3 // b ≠ a} :=
  if h : a = 0 then ⟨1, by rw [h]; decide⟩ else ⟨0, Ne.symm h⟩

/-- Expressing the grid sum of a sum-zero family relative to any apex `a`. -/
lemma sum_grid_eq_apex_diff {n : ℕ} {x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)}
    {α : Fin n → Fin 3 → ℝ} (hzero : ∀ k : Fin n, ∑ b : Fin 3, α k b = 0)
    (a : Fin n → Fin 3) :
    ∑ k : Fin n, ∑ b : Fin 3, α k b • x k b =
      ∑ p : NonApexIdx n a, α p.1.1 p.1.2 • (x p.1.1 p.1.2 - x p.1.1 (a p.1.1)) := by
  classical
  have hinner : ∀ k : Fin n,
      ∑ b : Fin 3, α k b • x k b =
        ∑ b ∈ Finset.univ.erase (a k), α k b • (x k b - x k (a k)) := by
    intro k
    have h1 : α k (a k) = -∑ b ∈ Finset.univ.erase (a k), α k b := by
      have := hzero k
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a k))] at this
      linarith
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a k)), h1]
    simp only [smul_sub, Finset.sum_sub_distrib, neg_smul, Finset.sum_smul]
    abel
  simp_rw [hinner]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun q => if h : q.2 ≠ a q.1 then ⟨(q.1, q.2), h⟩ else ⟨(q.1, (otherFin3 (a q.1)).1), (otherFin3 (a q.1)).2⟩)
    (fun p => ⟨p.1.1, p.1.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro q _; exact Finset.mem_univ _
  · intro p _; exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩⟩
  · intro q hq
    have hne : q.2 ≠ a q.1 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1
    simp [hne]
  · intro p _
    simp [p.2]
  · intro q hq
    have hne : q.2 ≠ a q.1 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1
    simp [hne]

/-- The non-apex index type has cardinality `2 * n`. -/
lemma card_nonApexIdx {n : ℕ} (a : Fin n → Fin 3) : Fintype.card (NonApexIdx n a) = 2 * n := by
  classical
  have heq : Fintype.card (NonApexIdx n a) =
      (Finset.univ.sigma fun k : Fin n => Finset.univ.erase (a k)).card := by
    rw [← Finset.card_univ]
    refine Finset.card_nbij'
      (fun p => ⟨p.1.1, p.1.2⟩)
      (fun q => if h : q.2 ≠ a q.1 then ⟨(q.1, q.2), h⟩ else ⟨(q.1, (otherFin3 (a q.1)).1), (otherFin3 (a q.1)).2⟩)
      ?_ ?_ ?_ ?_
    · intro p _
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩⟩
    · intro q _; exact Finset.mem_univ _
    · intro p _; simp [p.2]
    · intro q hq
      have hne : q.2 ≠ a q.1 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1
      simp [hne]
  rw [heq, Finset.card_sigma]
  have hcard : ∀ k : Fin n, (Finset.univ.erase (a k)).card = 2 := fun k => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  simp [hcard, mul_comm]

/-- If `x` is generic and `α ∈ gridKernel x` vanishes outside `≤ n + 1` non-apex indices of some
apex `a`, then `α = 0`. -/
lemma eq_zero_of_support_le {n : ℕ} {x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)}
    (hgen : IsGenericGrid x) {α : Fin n → Fin 3 → ℝ} (hα : α ∈ gridKernel x)
    (a : Fin n → Fin 3) (S : Finset (NonApexIdx n a)) (hScard : S.card ≤ n + 1)
    (hsupp : ∀ p : NonApexIdx n a, p ∉ S → α p.1.1 p.1.2 = 0) :
    α = 0 := by
  classical
  have h2n : Fintype.card (NonApexIdx n a) = 2 * n := card_nonApexIdx a
  by_cases hn0 : n = 0
  · subst hn0
    ext k; exact Fin.elim0 k
  have hn1 : n + 1 ≤ 2 * n := by omega
  have hle_univ : n + 1 ≤ Fintype.card (NonApexIdx n a) := by
    rw [h2n]; exact hn1
  obtain ⟨S', hSS', hS'card⟩ := Finset.exists_superset_card_eq hScard hle_univ
  let eqv : Fin (n + 1) ≃ S' := (Fintype.equivFinOfCardEq (by simp [hS'card])).symm
  let cols : Fin (n + 1) → NonApexIdx n a := fun j => (eqv j).1
  have hinj : Function.Injective cols := fun j₁ j₂ h =>
    eqv.injective (Subtype.ext h)
  have hdet : (subDiffMatrix x a cols).det ≠ 0 := hgen a cols hinj
  let v : Fin (n + 1) → ℝ := fun j => α (cols j).1.1 (cols j).1.2
  have hmv : (subDiffMatrix x a cols).mulVec v = 0 := by
    ext r
    have hsum0 : (∑ p : NonApexIdx n a, α p.1.1 p.1.2 • (x p.1.1 p.1.2 - x p.1.1 (a p.1.1))) r = 0 := by
      rw [← sum_grid_eq_apex_diff hα.1 a, hα.2]; rfl
    have hsumS' : (∑ p ∈ S', α p.1.1 p.1.2 * (x p.1.1 p.1.2 r - x p.1.1 (a p.1.1) r)) = 0 := by
      have hsub := Finset.sum_subset (Finset.subset_univ S')
        (f := fun p : NonApexIdx n a => α p.1.1 p.1.2 * (x p.1.1 p.1.2 r - x p.1.1 (a p.1.1) r))
        (fun p _ hp => by rw [hsupp p (fun hpS => hp (hSS' hpS)), zero_mul])
      rw [hsub]
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsum0
    simp only [Matrix.mulVec, dotProduct, subDiffMatrix, v, Pi.zero_apply]
    rw [← hsumS']
    have hrew : ∑ j : Fin (n + 1), (x (cols j).1.1 (cols j).1.2 r - x (cols j).1.1 (a (cols j).1.1) r) *
        α (cols j).1.1 (cols j).1.2 =
        ∑ j : Fin (n + 1), α (cols j).1.1 (cols j).1.2 *
          (x (cols j).1.1 (cols j).1.2 r - x (cols j).1.1 (a (cols j).1.1) r) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hrew, ← Finset.sum_attach S']
    exact Fintype.sum_equiv eqv _ _ (fun _ => rfl)
  have hv0 : v = 0 := by
    have hU : IsUnit (subDiffMatrix x a cols) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinv : (subDiffMatrix x a cols)⁻¹ * (subDiffMatrix x a cols) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
    calc v = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).mulVec v := (Matrix.one_mulVec v).symm
      _ = ((subDiffMatrix x a cols)⁻¹ * (subDiffMatrix x a cols)).mulVec v := by rw [hinv]
      _ = (subDiffMatrix x a cols)⁻¹.mulVec ((subDiffMatrix x a cols).mulVec v) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmv, Matrix.mulVec_zero]
  ext k b
  by_cases hba : b = a k
  · subst hba
    have hsum0 := hα.1 k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a k))] at hsum0
    have hrest : ∑ c ∈ Finset.univ.erase (a k), α k c = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have hne : c ≠ a k := (Finset.mem_erase.mp hc).1
      let p : NonApexIdx n a := ⟨(k, c), hne⟩
      by_cases hp : p ∈ S'
      · have := congrFun hv0 (eqv.symm ⟨p, hp⟩)
        simpa [v, cols, p] using this
      · exact hsupp p (fun hpS => hp (hSS' hpS))
    rw [hrest, add_zero] at hsum0
    exact hsum0
  · let p : NonApexIdx n a := ⟨(k, b), hba⟩
    by_cases hp : p ∈ S'
    · have := congrFun hv0 (eqv.symm ⟨p, hp⟩)
      simpa [v, cols, p] using this
    · exact hsupp p (fun hpS => hp (hSS' hpS))

/-- For a generic grid `x` with `n ≥ 1`, `finrank ℝ (gridKernel x) = n - 1`. -/
lemma finrank_gridKernel {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)} (hgen : IsGenericGrid x) :
    Module.finrank ℝ (gridKernel x) = n - 1 := by
  classical
  let a₀ : Fin n → Fin 3 := fun _ => 0
  have h2n : Fintype.card (NonApexIdx n a₀) = 2 * n := card_nonApexIdx a₀
  -- Linear map Φ : (NonApexIdx n a₀ → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)
  let Φ : (NonApexIdx n a₀ → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun u => ∑ p : NonApexIdx n a₀, u p • (x p.1.1 p.1.2 - x p.1.1 0)
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [mul_smul, ← Finset.smul_sum] }
  have h1ne0 : (1 : Fin 3) ≠ 0 := by decide
  have h2ne0 : (2 : Fin 3) ≠ 0 := by decide
  let liftU : (NonApexIdx n a₀ → ℝ) → (Fin n → Fin 3 → ℝ) := fun u k b =>
    if hb : b = 0 then -(u ⟨(k, 1), h1ne0⟩ + u ⟨(k, 2), h2ne0⟩)
    else u ⟨(k, b), hb⟩
  have hliftU_zero : ∀ u k, ∑ b : Fin 3, liftU u k b = 0 := fun u k => by
    simp only [Fin.sum_univ_three, liftU, dite_true, h1ne0, h2ne0, dite_false]
    ring
  -- Equivalence between gridKernel x and LinearMap.ker Φ
  let eKer : gridKernel x ≃ₗ[ℝ] LinearMap.ker Φ :=
    { toFun := fun α => ⟨fun p => α.1 p.1.1 p.1.2, by
        rw [LinearMap.mem_ker]
        have h := sum_grid_eq_apex_diff (x := x) α.2.1 a₀
        rw [α.2.2] at h
        exact h.symm⟩
      invFun := fun u => ⟨liftU u.1, by
        refine ⟨hliftU_zero u.1, ?_⟩
        rw [sum_grid_eq_apex_diff (hliftU_zero u.1) a₀]
        have heq : ∑ p : NonApexIdx n a₀, liftU u.1 p.1.1 p.1.2 • (x p.1.1 p.1.2 - x p.1.1 (a₀ p.1.1)) =
            Φ u.1 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have hne : p.1.2 ≠ 0 := p.2
          simp [liftU, hne, a₀]
        rw [heq]
        exact LinearMap.mem_ker.mp u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun α => by
        ext k b
        by_cases hb : b = 0
        · subst hb
          have h0 : α.1 k 0 + α.1 k 1 + α.1 k 2 = 0 := by
            simpa [Fin.sum_univ_three] using α.2.1 k
          simp only [liftU, dite_true]
          linarith
        · simp [liftU, hb]
      right_inv := fun u => by
        ext p
        have hne : p.1.2 ≠ 0 := p.2
        simp [liftU, hne] }
  -- Φ is surjective because any n + 1 columns have det ≠ 0
  have hsurj : LinearMap.range Φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    have hle : n + 1 ≤ Fintype.card (NonApexIdx n a₀) := by rw [h2n]; omega
    obtain ⟨S', _, hS'card⟩ := Finset.exists_superset_card_eq
      (s := (∅ : Finset (NonApexIdx n a₀))) (by simp) hle
    let eqv : Fin (n + 1) ≃ S' := (Fintype.equivFinOfCardEq (by simp [hS'card])).symm
    let cols : Fin (n + 1) → NonApexIdx n a₀ := fun j => (eqv j).1
    have hinj : Function.Injective cols := fun j₁ j₂ h => eqv.injective (Subtype.ext h)
    have hdet : (subDiffMatrix x a₀ cols).det ≠ 0 := hgen a₀ cols hinj
    let c : Fin (n + 1) → ℝ := (subDiffMatrix x a₀ cols)⁻¹.mulVec v
    let u : NonApexIdx n a₀ → ℝ := fun p => if hp : p ∈ S' then c (eqv.symm ⟨p, hp⟩) else 0
    refine ⟨u, ?_⟩
    ext r
    have hmul : (subDiffMatrix x a₀ cols).mulVec c = v := by
      dsimp [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    rw [← congrFun hmul r]
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, subDiffMatrix]
    have hsub : ∑ p : NonApexIdx n a₀, u p * (x p.1.1 p.1.2 r - x p.1.1 0 r) =
        ∑ p ∈ S', u p * (x p.1.1 p.1.2 r - x p.1.1 0 r) :=
      (Finset.sum_subset (Finset.subset_univ S')
        (f := fun p : NonApexIdx n a₀ => u p * (x p.1.1 p.1.2 r - x p.1.1 0 r))
        (fun p _ hp => by simp [u, hp])).symm
    rw [hsub, ← Finset.sum_attach S', ← Finset.univ_eq_attach]
    refine (Fintype.sum_equiv eqv.symm _ _ fun p => ?_)
    dsimp only [u, cols, a₀]
    simp only [p.2, dite_true, Equiv.apply_symm_apply]
    ring
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, h2n] at hrn
  rw [eKer.finrank_eq]
  omega

/-- Helper: if `f : Fin 3 → ℝ` sums to `0` and vanishes at two distinct points, it vanishes everywhere. -/
lemma fin3_eq_zero_of_two_zeros {f : Fin 3 → ℝ} (hsum : f 0 + f 1 + f 2 = 0)
    {a b : Fin 3} (hab : a ≠ b) (ha : f a = 0) (hb : f b = 0) (c : Fin 3) : f c = 0 := by
  by_cases hca : c = a
  · exact hca ▸ ha
  · by_cases hcb : c = b
    · exact hcb ▸ hb
    · have huniv : ({a, b, c} : Finset (Fin 3)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · rfl
        · simp [Ne.symm hcb]
        · simp [hab, Ne.symm hca]
      have hs : ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three f
      rw [← huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hs
      · linarith
      · simp [Ne.symm hcb]
      · simp [hab, Ne.symm hca]

/-- Helper: if `f : Fin 3 → ℝ` sums to `0`, vanishes at `t`, and is non-zero elsewhere,
it has a unique positive entry `b₀ ≠ t` and all other entries are `≤ 0`. -/
lemma fin3_pos_of_one_zero {f : Fin 3 → ℝ} (hsum : f 0 + f 1 + f 2 = 0)
    {t : Fin 3} (ht : f t = 0) (hnz : ∀ b ≠ t, f b ≠ 0) :
    ∃ b₀ : Fin 3, b₀ ≠ t ∧ 0 < f b₀ ∧ ∀ b ≠ b₀, f b ≤ 0 := by
  match t with
  | 0 =>
    rcases lt_or_gt_of_ne (hnz 1 (by decide)) with h1' | h1'
    · refine ⟨2, by decide, by linarith, fun b hb => ?_⟩
      match b with | 0 => linarith | 1 => linarith | 2 => exact absurd rfl hb
    · refine ⟨1, by decide, h1', fun b hb => ?_⟩
      match b with | 0 => linarith | 1 => exact absurd rfl hb | 2 => linarith
  | 1 =>
    rcases lt_or_gt_of_ne (hnz 0 (by decide)) with h0' | h0'
    · refine ⟨2, by decide, by linarith, fun b hb => ?_⟩
      match b with | 0 => linarith | 1 => linarith | 2 => exact absurd rfl hb
    · refine ⟨0, by decide, h0', fun b hb => ?_⟩
      match b with | 0 => exact absurd rfl hb | 1 => linarith | 2 => linarith
  | 2 =>
    rcases lt_or_gt_of_ne (hnz 0 (by decide)) with h0' | h0'
    · refine ⟨1, by decide, by linarith, fun b hb => ?_⟩
      match b with | 0 => linarith | 1 => exact absurd rfl hb | 2 => linarith
    · refine ⟨0, by decide, h0', fun b hb => ?_⟩
      match b with | 0 => exact absurd rfl hb | 1 => linarith | 2 => linarith

/-- Helper: `∑ k : Fin n, (if k.1 < n - 2 then 1 else 2) = n + 2` for `n ≥ 2`. -/
lemma sum_lt_sub_two {n : ℕ} (hn : 2 ≤ n) :
    ∑ k : Fin n, (if k.1 < n - 2 then (1 : ℕ) else 2) = n + 2 := by
  classical
  let s1 := Finset.univ.filter (fun k : Fin n => k.1 < n - 2)
  let s2 := Finset.univ.filter (fun k : Fin n => ¬ k.1 < n - 2)
  have hsplit : ∑ k : Fin n, (if k.1 < n - 2 then (1 : ℕ) else 2) = s1.card + s2.card * 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.1 < n - 2)]
    have h1 : ∑ k ∈ s1, (if k.1 < n - 2 then (1 : ℕ) else 2) = s1.card := by
      rw [Finset.sum_congr rfl (fun k hk => if_pos (Finset.mem_filter.mp hk).2)]
      simp [s1]
    have h2 : ∑ k ∈ s2, (if k.1 < n - 2 then (1 : ℕ) else 2) = s2.card * 2 := by
      rw [Finset.sum_congr rfl (fun k hk => if_neg (Finset.mem_filter.mp hk).2)]
      simp [s2]
    exact congrArg₂ (· + ·) h1 h2
  have hc1 : s1.card = n - 2 := by
    let emb : Fin (n - 2) → Fin n := fun j => ⟨j.1, by omega⟩
    have hinj : Function.Injective emb := fun j₁ j₂ h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
    have heq : s1 = Finset.univ.image emb := by
      ext k; simp only [s1, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨⟨k.1, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.2⟩
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hc2 : s1.card + s2.card = n := by
    have h1 := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun k : Fin n => k.1 < n - 2) (f := fun _ => (1 : ℕ))
    simpa [s1, s2] using h1
  omega

/-- Auxiliary: for a generic grid `x` with `n ≥ 2` and a door tuple `T : Fin (n - 2) → Fin 3`,
the subspace `W_T = {α ∈ W | ∀ j, α (cast j) (T j) = 0}` has a non-zero element, and any two
elements are scalar multiples; moreover every non-zero element is non-zero on all unforced entries. -/
lemma doorSubspace_props {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)} (hgen : IsGenericGrid x)
    (T : Fin (n - 2) → Fin 3) :
    (∃ v ∈ gridKernel x, v ≠ 0 ∧ ∀ j : Fin (n - 2), v ⟨j.1, by omega⟩ (T j) = 0) ∧
    (∀ v ∈ gridKernel x, (∀ j : Fin (n - 2), v ⟨j.1, by omega⟩ (T j) = 0) →
      v ≠ 0 →
      (∀ (j : Fin (n - 2)) (b : Fin 3), b ≠ T j → v ⟨j.1, by omega⟩ b ≠ 0) ∧
      (∀ (b : Fin 3), v ⟨n - 2, by omega⟩ b ≠ 0) ∧
      (∀ (b : Fin 3), v ⟨n - 1, by omega⟩ b ≠ 0)) ∧
    (∀ v₁ ∈ gridKernel x, ∀ v₂ ∈ gridKernel x,
      (∀ j : Fin (n - 2), v₁ ⟨j.1, by omega⟩ (T j) = 0) →
      (∀ j : Fin (n - 2), v₂ ⟨j.1, by omega⟩ (T j) = 0) →
      v₁ ≠ 0 → ∃ c : ℝ, v₂ = c • v₁) := by
  classical
  -- Helper: if v ∈ W_T also vanishes at one extra unforced (k', b'), then v = 0
  have hvanish : ∀ (v : Fin n → Fin 3 → ℝ), v ∈ gridKernel x →
      (∀ j : Fin (n - 2), v ⟨j.1, by omega⟩ (T j) = 0) →
      ∀ (k' : Fin n) (b' : Fin 3),
        (∀ (h : k'.1 < n - 2), b' ≠ T ⟨k'.1, h⟩) →
        v k' b' = 0 → v = 0 := by
    intro v hv hT k' b' hne hzero'
    -- Pick an apex a such that all remaining non-zero entries fit inside ≤ n + 1 non-apex cols!
    -- For each j < n - 2: pick a_j ≠ T j (and if k' = j, pick a_j ≠ T j, b' so BOTH T j and b' are non-apex? Wait: if k' = j, v k' has BOTH T j and b' zero, so v k' = 0 identically!)
    -- For k ∈ {n-2, n-1}: if k = k', pick a_k ≠ b' (so b' is a non-apex zero, leaving 1 col!); else pick a_k = 0 (leaving 2 cols).
    let a : Fin n → Fin 3 := fun k =>
      if hk : k.1 < n - 2 then
        if T ⟨k.1, hk⟩ = 0 then 1 else 0
      else if k = k' then
        if b' = 0 then 1 else 0
      else 0
    -- Verify for every k < n - 2, T k ≠ a k
    have hTa : ∀ j : Fin (n - 2), T j ≠ a ⟨j.1, by omega⟩ := by
      intro j
      simp only [a, j.2, dite_true]
      split_ifs with h0
      · rw [h0]; decide
      · exact h0
    -- Build the support set S of non-apex indices where v is NOT forced to 0
    let S : Finset (NonApexIdx n a) := Finset.univ.filter fun p =>
      ¬ (∃ (h : p.1.1.1 < n - 2), p.1.2 = T ⟨p.1.1.1, h⟩) ∧ ¬ (p.1.1 = k' ∧ p.1.2 = b')
    have hsupp : ∀ p : NonApexIdx n a, p ∉ S → v p.1.1 p.1.2 = 0 := by
      intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      by_cases h1 : ∃ (h : p.1.1.1 < n - 2), p.1.2 = T ⟨p.1.1.1, h⟩
      · rcases h1 with ⟨h, hb⟩
        rw [hb]; exact hT ⟨p.1.1.1, h⟩
      · have h2 : p.1.1 = k' ∧ p.1.2 = b' := by tauto
        rw [h2.1, h2.2]; exact hzero'
    by_cases hk'_lt : k'.1 < n - 2
    · -- Then v k' (T k') = 0 and v k' b' = 0 with b' ≠ T k', so v k' = 0 identically!
      have hvk'_all : ∀ c : Fin 3, v k' c = 0 := fun c =>
        fin3_eq_zero_of_two_zeros (by simpa [Fin.sum_univ_three] using hv.1 k')
          (hne hk'_lt) hzero' (hT ⟨k'.1, hk'_lt⟩) c
      let S1 : Finset (NonApexIdx n a) := Finset.univ.filter fun p =>
        p.1.1 ≠ k' ∧ ¬ (∃ (h : p.1.1.1 < n - 2), p.1.2 = T ⟨p.1.1.1, h⟩)
      have hsupp1 : ∀ p : NonApexIdx n a, p ∉ S1 → v p.1.1 p.1.2 = 0 := by
        intro p hp
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        by_cases h1 : p.1.1 = k'
        · rw [h1]; exact hvk'_all p.1.2
        · have h2 : ∃ (h : p.1.1.1 < n - 2), p.1.2 = T ⟨p.1.1.1, h⟩ := by tauto
          rcases h2 with ⟨h, hb⟩
          rw [hb]; exact hT ⟨p.1.1.1, h⟩
      have hcard1 : S1.card ≤ n + 1 := by
        -- Sum over k : Fin n of #{b ≠ a k | (k, b) ∈ S1}
        have hfib : S1.card = ∑ k : Fin n, (S1.filter (fun p => p.1.1 = k)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp
          · intro k₁ _ k₂ _ hne
            exact Finset.disjoint_left.mpr fun p h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hfib]
        have hbound : ∀ k : Fin n, (S1.filter (fun p => p.1.1 = k)).card ≤
            if k = k' then 0 else if k.1 < n - 2 then 1 else 2 := by
          intro k
          split_ifs with h1 h2
          · rw [h1]
            have : S1.filter (fun p => p.1.1 = k') = ∅ := by
              ext p
              simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              rintro ⟨⟨hne, _⟩, heq⟩
              exact hne heq
            simp [this]
          · -- k < n - 2, k ≠ k': at most 1 non-apex element since T k is excluded
            let b0 : Fin 3 := T ⟨k.1, h2⟩
            have hsub : (S1.filter (fun p => p.1.1 = k)).image (fun p => p.1.2) ⊆
                (Finset.univ.erase (a k)).erase b0 := by
              intro c hc
              rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
              have hpS := (Finset.mem_filter.mp hp).1
              have hpk : p.1.1 = k := (Finset.mem_filter.mp hp).2
              have hpne : p.1.2 ≠ a k := by rw [← hpk]; exact p.2
              have hpT : p.1.2 ≠ b0 := by
                intro heq
                have := (Finset.mem_filter.mp hpS).2.2
                apply this
                refine ⟨by omega, ?_⟩
                simpa [b0, hpk] using heq
              exact Finset.mem_erase.mpr ⟨hpT, Finset.mem_erase.mpr ⟨hpne, Finset.mem_univ _⟩⟩
            have hinj : Set.InjOn (fun p : NonApexIdx n a => p.1.2) (S1.filter (fun p => p.1.1 = k)) := by
              intro p₁ hp₁ p₂ hp₂ heq
              have h1k := (Finset.mem_filter.mp hp₁).2
              have h2k := (Finset.mem_filter.mp hp₂).2
              exact Subtype.ext (Prod.ext (h1k.trans h2k.symm) heq)
            rw [← Finset.card_image_of_injOn hinj]
            have hle := Finset.card_le_card hsub
            have hTmem : b0 ∈ Finset.univ.erase (a k) :=
              Finset.mem_erase.mpr ⟨hTa ⟨k.1, h2⟩, Finset.mem_univ _⟩
            rw [Finset.card_erase_of_mem hTmem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_fin] at hle
            exact hle
          · -- k ≥ n - 2: at most 2 non-apex elements
            have hsub : (S1.filter (fun p => p.1.1 = k)).image (fun p => p.1.2) ⊆
                Finset.univ.erase (a k) := by
              intro c hc
              rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
              have hpk : p.1.1 = k := (Finset.mem_filter.mp hp).2
              exact Finset.mem_erase.mpr ⟨by rw [← hpk]; exact p.2, Finset.mem_univ _⟩
            have hinj : Set.InjOn (fun p : NonApexIdx n a => p.1.2) (S1.filter (fun p => p.1.1 = k)) := by
              intro p₁ hp₁ p₂ hp₂ heq
              exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp hp₁).2.trans
                (Finset.mem_filter.mp hp₂).2.symm) heq)
            rw [← Finset.card_image_of_injOn hinj]
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hle
            exact hle
        calc ∑ k : Fin n, (S1.filter (fun p => p.1.1 = k)).card
            ≤ ∑ k : Fin n, (if k = k' then 0 else if k.1 < n - 2 then 1 else 2) :=
              Finset.sum_le_sum fun k _ => hbound k
          _ = n + 1 := by
              have hadd : (∑ k : Fin n, (if k = k' then (0 : ℕ) else if k.1 < n - 2 then 1 else 2)) + 1 =
                  ∑ k : Fin n, (if k.1 < n - 2 then (1 : ℕ) else 2) := by
                have h1 : (1 : ℕ) = ∑ k : Fin n, if k = k' then 1 else 0 := by simp
                rw [h1, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ => ?_
                by_cases hk : k = k'
                · rw [hk]; simp [hk'_lt]
                · simp [hk]
              have htot := sum_lt_sub_two hn
              omega
          _ ≤ n + 1 := le_rfl
      exact eq_zero_of_support_le hgen hv a S1 hcard1 hsupp1
    · -- k' ≥ n - 2: a k' ≠ b', so b' is filtered out from k'!
      have hba' : b' ≠ a k' := by
        simp only [a, hk'_lt, dite_false, ite_true]
        split_ifs with h0
        · rw [h0]; decide
        · exact h0
      have hcardS : S.card ≤ n + 1 := by
        have hfib : S.card = ∑ k : Fin n, (S.filter (fun p => p.1.1 = k)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp
          · intro k₁ _ k₂ _ hne
            exact Finset.disjoint_left.mpr fun p h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hfib]
        have hbound : ∀ k : Fin n, (S.filter (fun p => p.1.1 = k)).card ≤
            if k.1 < n - 2 then 1 else if k = k' then 1 else 2 := by
          intro k
          split_ifs with h1 h2
          · let b0 : Fin 3 := T ⟨k.1, h1⟩
            have hsub : (S.filter (fun p => p.1.1 = k)).image (fun p => p.1.2) ⊆
                (Finset.univ.erase (a k)).erase b0 := by
              intro c hc
              rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
              have hpS := (Finset.mem_filter.mp hp).1
              have hpk : p.1.1 = k := (Finset.mem_filter.mp hp).2
              have hpT : p.1.2 ≠ b0 := fun heq =>
                (Finset.mem_filter.mp hpS).2.1 ⟨by omega, by simpa [b0, hpk] using heq⟩
              exact Finset.mem_erase.mpr ⟨hpT, Finset.mem_erase.mpr
                ⟨by rw [← hpk]; exact p.2, Finset.mem_univ _⟩⟩
            have hinj : Set.InjOn (fun p : NonApexIdx n a => p.1.2) (S.filter (fun p => p.1.1 = k)) := by
              intro p₁ hp₁ p₂ hp₂ heq
              exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp hp₁).2.trans
                (Finset.mem_filter.mp hp₂).2.symm) heq)
            rw [← Finset.card_image_of_injOn hinj]
            have hle := Finset.card_le_card hsub
            have hTmem : b0 ∈ Finset.univ.erase (a k) :=
              Finset.mem_erase.mpr ⟨hTa ⟨k.1, h1⟩, Finset.mem_univ _⟩
            rw [Finset.card_erase_of_mem hTmem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_fin] at hle
            exact hle
          · rw [h2]
            have hsub : (S.filter (fun p => p.1.1 = k')).image (fun p => p.1.2) ⊆
                (Finset.univ.erase (a k')).erase b' := by
              intro c hc
              rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
              have hpS := (Finset.mem_filter.mp hp).1
              have hpk : p.1.1 = k' := (Finset.mem_filter.mp hp).2
              have hpb : p.1.2 ≠ b' := fun heq => (Finset.mem_filter.mp hpS).2.2 ⟨hpk, heq⟩
              exact Finset.mem_erase.mpr ⟨hpb, Finset.mem_erase.mpr
                ⟨by rw [← hpk]; exact p.2, Finset.mem_univ _⟩⟩
            have hinj : Set.InjOn (fun p : NonApexIdx n a => p.1.2) (S.filter (fun p => p.1.1 = k')) := by
              intro p₁ hp₁ p₂ hp₂ heq
              exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp hp₁).2.trans
                (Finset.mem_filter.mp hp₂).2.symm) heq)
            rw [← Finset.card_image_of_injOn hinj]
            have hle := Finset.card_le_card hsub
            have hbmem : b' ∈ Finset.univ.erase (a k') :=
              Finset.mem_erase.mpr ⟨hba', Finset.mem_univ _⟩
            rw [Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_fin] at hle
            exact hle
          · have hsub : (S.filter (fun p => p.1.1 = k)).image (fun p => p.1.2) ⊆
                Finset.univ.erase (a k) := by
              intro c hc
              rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
              have hpk : p.1.1 = k := (Finset.mem_filter.mp hp).2
              exact Finset.mem_erase.mpr ⟨by rw [← hpk]; exact p.2, Finset.mem_univ _⟩
            have hinj : Set.InjOn (fun p : NonApexIdx n a => p.1.2) (S.filter (fun p => p.1.1 = k)) := by
              intro p₁ hp₁ p₂ hp₂ heq
              exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp hp₁).2.trans
                (Finset.mem_filter.mp hp₂).2.symm) heq)
            rw [← Finset.card_image_of_injOn hinj]
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hle
            exact hle
        have hadd : (∑ k : Fin n, (if k.1 < n - 2 then (1 : ℕ) else if k = k' then 1 else 2)) + 1 =
            ∑ k : Fin n, (if k.1 < n - 2 then (1 : ℕ) else 2) := by
          have h1 : (1 : ℕ) = ∑ k : Fin n, if k = k' then 1 else 0 := by simp
          rw [h1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k = k'
          · rw [hk]; simp [hk'_lt]
          · simp [hk]
        have htot := sum_lt_sub_two hn
        calc ∑ k : Fin n, (S.filter (fun p => p.1.1 = k)).card
            ≤ ∑ k : Fin n, (if k.1 < n - 2 then (1 : ℕ) else if k = k' then 1 else 2) :=
              Finset.sum_le_sum fun k _ => hbound k
          _ = n + 1 := by omega
      exact eq_zero_of_support_le hgen hv a S hcardS hsupp
  -- Now derive all 3 conclusions!
  refine ⟨?_, ?_, ?_⟩
  · -- Existence of non-zero v ∈ W_T via rank-nullity on W → ℝ^{n-2}
    let L : gridKernel x →ₗ[ℝ] (Fin (n - 2) → ℝ) :=
      { toFun := fun α j => α.1 ⟨j.1, by omega⟩ (T j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hW := finrank_gridKernel (by omega) hgen
    have hle : Module.finrank ℝ (LinearMap.range L) ≤ n - 2 := by
      calc Module.finrank ℝ (LinearMap.range L)
          ≤ Module.finrank ℝ (Fin (n - 2) → ℝ) := Submodule.finrank_le _
        _ = n - 2 := by rw [Module.finrank_pi, Fintype.card_fin]
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
    have hne_bot : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hpos
      omega
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    refine ⟨v.1, v.2, fun h0 => hv_ne (Subtype.ext h0), fun j => ?_⟩
    exact congrFun (LinearMap.mem_ker.mp hv_ker) j
  · -- Non-vanishing of all unforced entries
    intro v hv hT hv_ne
    refine ⟨fun j b hb h0 => hv_ne (hvanish v hv hT ⟨j.1, by omega⟩ b (fun _ => hb) h0),
      fun b h0 => hv_ne (hvanish v hv hT ⟨n - 2, by omega⟩ b (fun h => by dsimp at h; omega) h0),
      fun b h0 => hv_ne (hvanish v hv hT ⟨n - 1, by omega⟩ b (fun h => by dsimp at h; omega) h0)⟩
  · -- 1-dimensionality: v₂ = c • v₁
    intro v₁ hv₁ v₂ hv₂ hT₁ hT₂ hv₁_ne
    have hnz : v₁ ⟨n - 1, by omega⟩ 0 ≠ 0 :=
      fun h0 => hv₁_ne (hvanish v₁ hv₁ hT₁ ⟨n - 1, by omega⟩ 0 (fun h => by dsimp at h; omega) h0)
    let c : ℝ := v₂ ⟨n - 1, by omega⟩ 0 / v₁ ⟨n - 1, by omega⟩ 0
    refine ⟨c, ?_⟩
    have hdiff : v₂ - c • v₁ ∈ gridKernel x := (gridKernel x).sub_mem hv₂ ((gridKernel x).smul_mem c hv₁)
    have hTdiff : ∀ j : Fin (n - 2), (v₂ - c • v₁) ⟨j.1, by omega⟩ (T j) = 0 := fun j => by
      simp [hT₁ j, hT₂ j]
    have h0 : (v₂ - c • v₁) ⟨n - 1, by omega⟩ 0 = 0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
      field_simp [hnz]
      ring
    have heq0 := hvanish (v₂ - c • v₁) hdiff hTdiff ⟨n - 1, by omega⟩ 0 (fun h => by dsimp at h; omega) h0
    exact sub_eq_zero.mp heq0

/-- A triple of non-zero reals summing to `0` has either a unique negative entry or a unique
positive entry. -/
lemma sum_three_zero_sign_type {a b c : ℝ} (hsum : a + b + c = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (∃! i : Fin 3, (![a, b, c] i) < 0) ∨ (∃! i : Fin 3, 0 < (![a, b, c] i)) := by
  rcases lt_or_gt_of_ne ha with ha' | ha' <;>
  rcases lt_or_gt_of_ne hb with hb' | hb' <;>
  rcases lt_or_gt_of_ne hc with hc' | hc'
  · linarith
  · right; refine ⟨2, hc', fun i hi => ?_⟩; fin_cases i <;> simp_all <;> linarith
  · right; refine ⟨1, hb', fun i hi => ?_⟩; fin_cases i <;> simp_all <;> linarith
  · left; refine ⟨0, ha', fun i hi => ?_⟩; fin_cases i <;> simp_all <;> linarith
  · right; refine ⟨0, ha', fun i hi => ?_⟩; fin_cases i <;> simp_all <;> linarith
  · left; refine ⟨1, hb', fun i hi => ?_⟩; fin_cases i <;> simp_all <;> linarith
  · left; refine ⟨2, hc', fun i hi => ?_⟩; fin_cases i <;> simp_all <;> linarith
  · linarith

/-- Door ray predicate for an apex `a : Fin n → Fin 3` and door tuple `T : Fin (n - 2) → Fin 3`. -/
def IsDoorRay {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Fin 3 → (Fin (n + 1) → ℝ))
    (a : Fin n → Fin 3) (T : Fin (n - 2) → Fin 3) : Prop :=
  (∀ j : Fin (n - 2), T j ≠ a ⟨j.1, by omega⟩) ∧
  ∃ v ∈ gridKernel x, v ≠ 0 ∧
    (∀ j : Fin (n - 2), v ⟨j.1, by omega⟩ (T j) = 0) ∧
    (∀ (k : Fin n) (b : Fin 3), b ≠ a k →
      if k = ⟨n - 1, by omega⟩ then 0 ≤ v k b else v k b ≤ 0)

/-- The `3^(n - 2)` odd-parity chamber theorem: every generic shattered `3^n` grid in `ℝ^{n+1}`
(`n ≥ 2`) admits an apex `a*` with an odd number of door rays. -/
lemma exists_odd_door_rays_apex {n : ℕ} (hn : 2 ≤ n)
    {C : Set (Fin (n + 1) → ℝ)} (hC : Convex ℝ C)
    {x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)}
    {y : Set (Fin n → Fin 3) → (Fin (n + 1) → ℝ)}
    (hxy : ∀ i s, y s + gridPt x i ∈ C ↔ i ∈ s)
    (hgen : IsGenericGrid x) :
    ∃ a : Fin n → Fin 3,
      Odd (Set.ncard {T : Fin (n - 2) → Fin 3 | IsDoorRay hn x a T}) := by
  classical
  -- Step 1: For every T, show there exists a UNIQUE apex a such that IsDoorRay hn x a T!
  have huniq : ∀ T : Fin (n - 2) → Fin 3, ∃! a : Fin n → Fin 3, IsDoorRay hn x a T := by
    intro T
    obtain ⟨⟨v₀, hv₀_mem, hv₀_ne, hv₀_T⟩, hnz_all, h1d⟩ := doorSubspace_props hn hgen T
    obtain ⟨hnz_j, hnz_1, hnz_0⟩ := hnz_all v₀ hv₀_mem hv₀_T hv₀_ne
    -- Check sign types of k₁ = n - 2 and k₀ = n - 1 on v₀
    let k₁ : Fin n := ⟨n - 2, by omega⟩
    let k₀ : Fin n := ⟨n - 1, by omega⟩
    have hsum1 : v₀ k₁ 0 + v₀ k₁ 1 + v₀ k₁ 2 = 0 := by
      simpa [Fin.sum_univ_three] using hv₀_mem.1 k₁
    have hsum0 : v₀ k₀ 0 + v₀ k₀ 1 + v₀ k₀ 2 = 0 := by
      simpa [Fin.sum_univ_three] using hv₀_mem.1 k₀
    have ht1 := sum_three_zero_sign_type hsum1 (hnz_1 0) (hnz_1 1) (hnz_1 2)
    have ht0 := sum_three_zero_sign_type hsum0 (hnz_0 0) (hnz_0 1) (hnz_0 2)
    -- Helper: cannot have both k₁ and k₀ with unique negative entry (else contradicts extremality!)
    have hno_both_neg : ∀ v ∈ gridKernel x, (∀ j : Fin (n - 2), v ⟨j.1, by omega⟩ (T j) = 0) →
        v ≠ 0 →
        (∃ b₁ : Fin 3, ∀ b ≠ b₁, 0 < v k₁ b) →
        (∃ b₀ : Fin 3, ∀ b ≠ b₀, 0 < v k₀ b) → False := by
      intro v hv hTv hv_ne ⟨b₁, hb₁⟩ ⟨b₀, hb₀⟩
      obtain ⟨hnz_jv, _, _⟩ := hnz_all v hv hTv hv_ne
      have hex_j : ∀ j : Fin (n - 2), ∃ bj : Fin 3, bj ≠ T j ∧ v ⟨j.1, by omega⟩ bj < 0 ∧
          ∀ b ≠ bj, 0 ≤ v ⟨j.1, by omega⟩ b := by
        intro j
        have hsj : (-v ⟨j.1, by omega⟩ 0) + (-v ⟨j.1, by omega⟩ 1) + (-v ⟨j.1, by omega⟩ 2) = 0 := by
          have := hv.1 ⟨j.1, by omega⟩; rw [Fin.sum_univ_three] at this; linarith
        obtain ⟨bj, hbj_ne, hbj_pos, hbj_le⟩ :=
          fin3_pos_of_one_zero (f := fun b => -v ⟨j.1, by omega⟩ b) hsj
            (by simp [hTv j]) (fun b hb => neg_ne_zero.mpr (hnz_jv j b hb))
        exact ⟨bj, hbj_ne, by linarith, fun b hb => by linarith [hbj_le b hb]⟩
      choose bj hbj_ne hbj_neg hbj_ge using hex_j
      let a_bad : Fin n → Fin 3 := fun k =>
        if hk : k.1 < n - 2 then bj ⟨k.1, hk⟩
        else if k = k₁ then b₁
        else b₀
      obtain ⟨w, hw⟩ := exists_strict_normal_of_shatters hC hxy a_bad
      have hsum0 : w (∑ p : NonApexIdx n a_bad, v p.1.1 p.1.2 • (x p.1.1 p.1.2 - x p.1.1 (a_bad p.1.1))) = 0 := by
        rw [← sum_grid_eq_apex_diff hv.1 a_bad, hv.2, map_zero]
      rw [map_sum] at hsum0
      have hle : ∀ p : NonApexIdx n a_bad,
          w (v p.1.1 p.1.2 • (x p.1.1 p.1.2 - x p.1.1 (a_bad p.1.1))) ≤ 0 := by
        intro p
        rw [map_smul, smul_eq_mul]
        have hw_neg : w (x p.1.1 p.1.2 - x p.1.1 (a_bad p.1.1)) < 0 := hw p.1.1 p.1.2 p.2
        have hv_nn : 0 ≤ v p.1.1 p.1.2 := by
          by_cases hk : p.1.1.1 < n - 2
          · have hne : p.1.2 ≠ bj ⟨p.1.1.1, hk⟩ := by
              have := p.2; simp only [a_bad, hk, dite_true] at this; exact this
            exact hbj_ge ⟨p.1.1.1, hk⟩ p.1.2 hne
          · by_cases hk1 : p.1.1 = k₁
            · have hne : p.1.2 ≠ b₁ := by
                have hnotlt : ¬ k₁.1 < n - 2 := by dsimp [k₁]; omega
                have h2 := p.2
                rw [hk1] at h2
                simpa [a_bad, hnotlt] using h2
              rw [hk1]; exact le_of_lt (hb₁ p.1.2 hne)
            · have hne1 : p.1.1.1 ≠ n - 2 := fun h => hk1 (Fin.ext h)
              have hk0 : p.1.1 = k₀ := Fin.ext (by dsimp [k₀]; omega)
              have hne : p.1.2 ≠ b₀ := by
                have hnotlt : ¬ k₀.1 < n - 2 := by dsimp [k₀]; omega
                have hk01 : k₀ ≠ k₁ := fun h => by have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
                have h2 := p.2
                rw [hk0] at h2
                simpa [a_bad, hnotlt, hk01] using h2
              rw [hk0]; exact le_of_lt (hb₀ p.1.2 hne)
        exact mul_nonpos_of_nonneg_of_nonpos hv_nn (le_of_lt hw_neg)
      -- Pick one strictly negative term (at k₀, some b ≠ b₀)!
      let b0' : Fin 3 := (otherFin3 b₀).1
      have hb0'_ne : b0' ≠ b₀ := (otherFin3 b₀).2
      have ha_k0 : a_bad k₀ = b₀ := by
        have h1 : ¬ k₀.1 < n - 2 := by dsimp [k₀]; omega
        have h2 : k₀ ≠ k₁ := fun h => by have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
        simp [a_bad, h1, h2]
      let p0 : NonApexIdx n a_bad := ⟨(k₀, b0'), by rw [ha_k0]; exact hb0'_ne⟩
      have hlt : w (v p0.1.1 p0.1.2 • (x p0.1.1 p0.1.2 - x p0.1.1 (a_bad p0.1.1))) < 0 := by
        rw [map_smul, smul_eq_mul]
        exact mul_neg_of_pos_of_neg (hb₀ b0' hb0'_ne) (hw p0.1.1 p0.1.2 p0.2)
      have hsum_neg : ∑ p : NonApexIdx n a_bad,
          w (v p.1.1 p.1.2 • (x p.1.1 p.1.2 - x p.1.1 (a_bad p.1.1))) <
          ∑ _p : NonApexIdx n a_bad, (0 : ℝ) :=
        Finset.sum_lt_sum (fun p _ => hle p) ⟨p0, Finset.mem_univ _, hlt⟩
      simp only [Finset.sum_const_zero] at hsum_neg
      linarith
    -- Helper: convert `∃! i, (![a,b,c] i) < 0` into `∃ b₀, ∀ b ≠ b₀, 0 < v k b`
    have htype_pos : ∀ (v : Fin n → Fin 3 → ℝ) (k : Fin n),
        (∀ b : Fin 3, v k b ≠ 0) →
        (∃! i : Fin 3, (![v k 0, v k 1, v k 2] i) < 0) →
        ∃ b₀ : Fin 3, v k b₀ < 0 ∧ ∀ b ≠ b₀, 0 < v k b := by
      intro v k hnz ⟨b₀, hb₀, huniq'⟩
      refine ⟨b₀, ?_, fun b hb => ?_⟩
      · fin_cases b₀ <;> simpa using hb₀
      · rcases lt_or_gt_of_ne (hnz b) with hlt | hgt
        · exfalso; apply hb; apply huniq'; fin_cases b <;> simpa using hlt
        · exact hgt
    have htype_neg : ∀ (v : Fin n → Fin 3 → ℝ) (k : Fin n),
        (∀ b : Fin 3, v k b ≠ 0) →
        (∃! i : Fin 3, 0 < (![v k 0, v k 1, v k 2] i)) →
        ∃ b₀ : Fin 3, 0 < v k b₀ ∧ ∀ b ≠ b₀, v k b < 0 := by
      intro v k hnz ⟨b₀, hb₀, huniq'⟩
      refine ⟨b₀, ?_, fun b hb => ?_⟩
      · fin_cases b₀ <;> simpa using hb₀
      · rcases lt_or_gt_of_ne (hnz b) with hlt | hgt
        · exact hlt
        · exfalso; apply hb; apply huniq'; fin_cases b <;> simpa using hgt
    -- Choose v* ∈ {v₀, -v₀} with k₀ having unique negative entry and k₁ having unique positive entry!
    have hex_vstar : ∃ v ∈ gridKernel x, v ≠ 0 ∧
        (∀ j : Fin (n - 2), v ⟨j.1, by omega⟩ (T j) = 0) ∧
        (∃ b₀ : Fin 3, v k₀ b₀ < 0 ∧ ∀ b ≠ b₀, 0 < v k₀ b) ∧
        (∃ b₁ : Fin 3, 0 < v k₁ b₁ ∧ ∀ b ≠ b₁, v k₁ b < 0) := by
      rcases ht0 with ht0_neg | ht0_pos <;> rcases ht1 with ht1_neg | ht1_pos
      · obtain ⟨b₀, _, hb₀⟩ := htype_pos v₀ k₀ hnz_0 ht0_neg
        obtain ⟨b₁, _, hb₁⟩ := htype_pos v₀ k₁ hnz_1 ht1_neg
        exact (hno_both_neg v₀ hv₀_mem hv₀_T hv₀_ne ⟨b₁, hb₁⟩ ⟨b₀, hb₀⟩).elim
      · exact ⟨v₀, hv₀_mem, hv₀_ne, hv₀_T,
          htype_pos v₀ k₀ hnz_0 ht0_neg, htype_neg v₀ k₁ hnz_1 ht1_pos⟩
      · -- Flip sign: -v₀!
        obtain ⟨b₀, hb₀_pos, hb₀_neg⟩ := htype_neg v₀ k₀ hnz_0 ht0_pos
        obtain ⟨b₁, hb₁_neg, hb₁_pos⟩ := htype_pos v₀ k₁ hnz_1 ht1_neg
        refine ⟨-v₀, (gridKernel x).neg_mem hv₀_mem, neg_ne_zero.mpr hv₀_ne,
          fun j => by simp [hv₀_T j],
          ⟨b₀, by simp [hb₀_pos], fun b hb => by simp [hb₀_neg b hb]⟩,
          ⟨b₁, by simp [hb₁_neg], fun b hb => by simp [hb₁_pos b hb]⟩⟩
      · -- Both have unique positive entry on v₀ -> both have unique negative entry on -v₀!
        obtain ⟨b₀, _, hb₀_neg⟩ := htype_neg v₀ k₀ hnz_0 ht0_pos
        obtain ⟨b₁, _, hb₁_neg⟩ := htype_neg v₀ k₁ hnz_1 ht1_pos
        exact (hno_both_neg (-v₀) ((gridKernel x).neg_mem hv₀_mem)
          (fun j => by simp [hv₀_T j]) (neg_ne_zero.mpr hv₀_ne)
          ⟨b₁, fun b hb => by simp [hb₁_neg b hb]⟩
          ⟨b₀, fun b hb => by simp [hb₀_neg b hb]⟩).elim
    obtain ⟨vstar, hvs_mem, hvs_ne, hvs_T, ⟨b₀, hb₀_lt, hb₀_gt⟩, ⟨b₁, hb₁_gt, hb₁_lt⟩⟩ := hex_vstar
    obtain ⟨hnz_js, _, _⟩ := hnz_all vstar hvs_mem hvs_T hvs_ne
    -- For each j < n - 2, find unique positive entry of vstar j
    have hex_js : ∀ j : Fin (n - 2), ∃ bj : Fin 3, bj ≠ T j ∧ 0 < vstar ⟨j.1, by omega⟩ bj ∧
        ∀ b ≠ bj, vstar ⟨j.1, by omega⟩ b ≤ 0 := fun j =>
      fin3_pos_of_one_zero (f := vstar ⟨j.1, by omega⟩)
        (by simpa [Fin.sum_univ_three] using hvs_mem.1 ⟨j.1, by omega⟩)
        (hvs_T j) (hnz_js j)
    choose bj hbj_ne hbj_pos hbj_le using hex_js
    let aT : Fin n → Fin 3 := fun k =>
      if hk : k.1 < n - 2 then bj ⟨k.1, hk⟩
      else if k = k₁ then b₁
      else b₀
    refine ⟨aT, ?_, ?_⟩
    · -- Existence: vstar witnesses IsDoorRay hn x aT T
      refine ⟨fun j => by simp only [aT, j.2, dite_true]; exact (hbj_ne j).symm,
        vstar, hvs_mem, hvs_ne, hvs_T, fun k b hba => ?_⟩
      split_ifs with hk0
      · subst hk0
        have ha : aT k₀ = b₀ := by
          have h1 : ¬ k₀.1 < n - 2 := by dsimp [k₀]; omega
          have h2 : k₀ ≠ k₁ := fun h => by have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
          simp [aT, h1, h2]
        rw [ha] at hba
        exact le_of_lt (hb₀_gt b hba)
      · by_cases hk : k.1 < n - 2
        · simp only [aT, hk, dite_true] at hba
          exact hbj_le ⟨k.1, hk⟩ b hba
        · have hne0 : k.1 ≠ n - 1 := fun h => hk0 (Fin.ext h)
          have hk1 : k = k₁ := Fin.ext (by dsimp [k₁]; omega)
          subst hk1
          have ha : aT k₁ = b₁ := by simp [aT, hk]
          rw [ha] at hba
          exact le_of_lt (hb₁_lt b hba)
    · -- Uniqueness: any a with IsDoorRay hn x a T must equal aT!
      rintro a ⟨hTa, v, hv_mem, hv_ne, hv_T, hv_sgn⟩
      obtain ⟨c, rfl⟩ := h1d vstar hvs_mem v hv_mem hvs_T hv_T hvs_ne
      have hc_ne : c ≠ 0 := fun hc0 => hv_ne (by simp [hc0])
      -- Show c > 0 using k₀!
      have hc_pos : 0 < c := by
        by_contra hc_le
        have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_le) hc_ne
        -- On k₀, v k₀ b ≥ 0 for all b ≠ a k₀, so c * vstar k₀ b ≥ 0, hence vstar k₀ b ≤ 0 for two b's!
        -- Contradicts that vstar k₀ has TWO strictly positive entries!
        have hsum_nn : ∃ b : Fin 3, b ≠ a k₀ ∧ b ≠ b₀ := by
          generalize ha0 : a k₀ = a0
          fin_cases a0 <;> fin_cases b₀
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
          · exact ⟨0, by decide, by decide⟩
        obtain ⟨b, hba, hbb0⟩ := hsum_nn
        have h1 : 0 ≤ (c • vstar) k₀ b := by
          have := hv_sgn k₀ b hba; simpa [k₀] using this
        have h2 : 0 < vstar k₀ b := hb₀_gt b hbb0
        have h3 : c * vstar k₀ b < 0 := mul_neg_of_neg_of_pos hc_neg h2
        simp only [Pi.smul_apply, smul_eq_mul] at h1
        linarith
      -- Now match a k = aT k for every k!
      funext k
      by_cases hk : k.1 < n - 2
      · simp only [aT, hk, dite_true]
        by_contra hne
        have hk0 : k ≠ k₀ := fun h => by have := congrArg Fin.val h; dsimp [k₀] at this; omega
        have h1 : (c • vstar) k (bj ⟨k.1, hk⟩) ≤ 0 := by
          have := hv_sgn k (bj ⟨k.1, hk⟩) (Ne.symm hne)
          simpa [k₀, hk0] using this
        have h2 : 0 < c * vstar k (bj ⟨k.1, hk⟩) := mul_pos hc_pos (hbj_pos ⟨k.1, hk⟩)
        simp only [Pi.smul_apply, smul_eq_mul] at h1
        linarith
      · by_cases hk1 : k = k₁
        · subst hk1
          simp only [aT, hk, dite_false, ite_true]
          by_contra hne
          have hk0 : k₁ ≠ k₀ := fun h => by have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
          have h1 : (c • vstar) k₁ b₁ ≤ 0 := by
            have := hv_sgn k₁ b₁ (Ne.symm hne); simpa [k₀, hk0] using this
          have h2 : 0 < c * vstar k₁ b₁ := mul_pos hc_pos hb₁_gt
          simp only [Pi.smul_apply, smul_eq_mul] at h1
          linarith
        · have hne1 : k.1 ≠ n - 2 := fun h => hk1 (Fin.ext h)
          have hk0 : k = k₀ := Fin.ext (by dsimp [k₀]; omega)
          subst hk0
          simp only [aT, hk, dite_false, hk1, ite_false]
          by_contra hne
          have h1 : 0 ≤ (c • vstar) k₀ b₀ := by
            have := hv_sgn k₀ b₀ (Ne.symm hne); simpa [k₀] using this
          have h2 : c * vstar k₀ b₀ < 0 := mul_neg_of_pos_of_neg hc_pos hb₀_lt
          simp only [Pi.smul_apply, smul_eq_mul] at h1
          linarith
  -- Step 2: Sum of fiber cardinalities equals 3^(n - 2), which is odd!
  have hsum_card : ∑ a : Fin n → Fin 3,
      (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card =
      3 ^ (n - 2) := by
    have h1 : ∑ a : Fin n → Fin 3,
        (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card =
        ∑ T : Fin (n - 2) → Fin 3,
        (Finset.univ.filter (fun a : Fin n → Fin 3 => IsDoorRay hn x a T)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1]
    have h2 : ∀ T : Fin (n - 2) → Fin 3,
        (Finset.univ.filter (fun a : Fin n → Fin 3 => IsDoorRay hn x a T)).card = 1 := by
      intro T
      obtain ⟨a, ha, huniq_a⟩ := huniq T
      have heq : Finset.univ.filter (fun a' : Fin n → Fin 3 => IsDoorRay hn x a' T) = {a} := by
        ext a'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => huniq_a a' h, fun h => h ▸ ha⟩
      rw [heq, Finset.card_singleton]
    simp [h2]
  have hodd_sum : Odd (∑ a : Fin n → Fin 3,
      (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card) := by
    rw [hsum_card]
    exact Odd.pow (by decide : Odd 3)
  have hodd_exists : ∃ a : Fin n → Fin 3,
      Odd (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card := by
    by_contra hall
    push Not at hall
    have heven_sum : Even (∑ a : Fin n → Fin 3,
        (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card) := by
      have hmod : (∑ a : Fin n → Fin 3,
          (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card) % 2 = 0 := by
        rw [Finset.sum_nat_mod]
        have h0 : ∀ a ∈ (Finset.univ : Finset (Fin n → Fin 3)),
            (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card % 2 = 0 :=
          fun a _ => Nat.even_iff.mp (Nat.not_odd_iff_even.mp (hall a))
        rw [Finset.sum_eq_zero h0]; norm_num
      exact Nat.even_iff.mpr hmod
    exact (Nat.not_even_iff_odd.mpr hodd_sum) heven_sum
  obtain ⟨a, ha⟩ := hodd_exists
  refine ⟨a, ?_⟩
  have hnc : Set.ncard {T : Fin (n - 2) → Fin 3 | IsDoorRay hn x a T} =
      (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext T; simp
  rwa [hnc]

end VCDimConvexLib
