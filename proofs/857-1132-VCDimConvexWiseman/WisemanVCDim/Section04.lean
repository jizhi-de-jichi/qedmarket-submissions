/-
Copyright 2026 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0

Adapted 2026-12-04 to split the original proof at its section boundaries.
Proof bodies are unchanged. See NOTICE.
-/

module

public import WisemanVCDim.Section03

@[expose] public section

namespace VCDimConvexLib

/- ### Section 4: Finite bipartite parity handshaking on P(d) -/

/-- The unique third element of `Fin 3` distinct from two distinct elements `a` and `b`. -/
def thirdFin3 (a b : Fin 3) : Fin 3 :=
  if a = 0 then (if b = 1 then 2 else 1)
  else if a = 1 then (if b = 0 then 2 else 0)
  else (if b = 0 then 1 else 0)

lemma thirdFin3_ne_left {a b : Fin 3} (hab : a ≠ b) : thirdFin3 a b ≠ a := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

lemma thirdFin3_ne_right {a b : Fin 3} (hab : a ≠ b) : thirdFin3 a b ≠ b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

lemma fin3_eq_of_ne_ne {a b c : Fin 3} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    c = thirdFin3 a b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hab | exact absurd rfl hca | exact absurd rfl hcb | decide

/-- Signed difference vector `v p` relative to apex `a*` with `I_+ = {n - 1}` and
`I_- = {0, ..., n - 2}`. -/
def signedDiff {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Fin 3 → (Fin (n + 1) → ℝ))
    (a : Fin n → Fin 3) (p : NonApexIdx n a) : Fin (n + 1) → ℝ :=
  if p.1.1 = ⟨n - 1, by omega⟩ then x p.1.1 p.1.2 - x p.1.1 (a p.1.1)
  else x p.1.1 (a p.1.1) - x p.1.1 p.1.2

/-- Sign `±1` of index `p` relative to `I_+ = {n - 1}`. -/
def idxSign {n : ℕ} (hn : 2 ≤ n) {a : Fin n → Fin 3} (p : NonApexIdx n a) : ℝ :=
  if p.1.1 = ⟨n - 1, by omega⟩ then 1 else -1

lemma signedDiff_eq_smul {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Fin 3 → (Fin (n + 1) → ℝ))
    (a : Fin n → Fin 3) (p : NonApexIdx n a) :
    signedDiff hn x a p = idxSign hn p • (x p.1.1 p.1.2 - x p.1.1 (a p.1.1)) := by
  unfold signedDiff idxSign
  split_ifs
  · simp
  · ext r; simp

lemma idxSign_mul_self {n : ℕ} (hn : 2 ≤ n) {a : Fin n → Fin 3} (p : NonApexIdx n a) :
    idxSign hn p * idxSign hn p = 1 := by
  unfold idxSign; split_ifs <;> norm_num

lemma idxSign_ne_zero {n : ℕ} (hn : 2 ≤ n) {a : Fin n → Fin 3} (p : NonApexIdx n a) :
    idxSign hn p ≠ 0 := by
  unfold idxSign; split_ifs <;> norm_num

/-- Main bipartite parity handshaking theorem for `n ≥ 2`:
Given a generic grid `x`, an apex `a*` with an odd number of door rays, and a vector `d`
avoiding all `n`-column spans of `signedDiff hn x a*`, there exists a non-negative solution
`β : NonApexIdx n a* → ℝ` of `∑ p, β p • signedDiff hn x a* p = d` whose zero set either
contains an element with coordinate `n - 1` OR contains an element from every coordinate `< n - 1`. -/
lemma exists_winning_conic_repr {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → Fin 3 → (Fin (n + 1) → ℝ)} (hgen : IsGenericGrid x)
    (a : Fin n → Fin 3)
    (hodd_rays : Odd (Set.ncard {T : Fin (n - 2) → Fin 3 | IsDoorRay hn x a T}))
    (d : Fin (n + 1) → ℝ)
    (hd_gen : ∀ (f : Fin n → NonApexIdx n a), Function.Injective f →
      (Matrix.of (fun r (j : Fin (n + 1)) =>
        if h : j.1 < n then signedDiff hn x a (f ⟨j.1, h⟩) r else d r)).det ≠ 0) :
    ∃ β : NonApexIdx n a → ℝ,
      (∀ p, 0 ≤ β p) ∧
      (∑ p : NonApexIdx n a, β p • signedDiff hn x a p = d) ∧
      ((∃ p : NonApexIdx n a, p.1.1 = ⟨n - 1, by omega⟩ ∧ β p = 0) ∨
       (∀ k : Fin n, k ≠ ⟨n - 1, by omega⟩ → ∃ p : NonApexIdx n a, p.1.1 = k ∧ β p = 0)) := by
  classical
  let Idx := NonApexIdx n a
  let W := gridKernel x
  let k₀ : Fin n := ⟨n - 1, by omega⟩
  let k₁ : Fin n := ⟨n - 2, by omega⟩
  have h2n : Fintype.card Idx = 2 * n := card_nonApexIdx a
  have hW_dim : Module.finrank ℝ W = n - 1 := finrank_gridKernel (by omega) hgen
  -- Linear functionals g p : W →ₗ[ℝ] ℝ
  let g : Idx → (W →ₗ[ℝ] ℝ) := fun p =>
    { toFun := fun r => idxSign hn p * r.1 p.1.1 p.1.2
      map_add' := fun r₁ r₂ => by simp [mul_add]
      map_smul' := fun c r => by simp [smul_eq_mul]; ring }
  have hg_sum : ∀ r : W, ∑ p : Idx, g p r • signedDiff hn x a p = 0 := by
    intro r
    have h1 : ∑ p : Idx, g p r • signedDiff hn x a p =
        ∑ p : Idx, r.1 p.1.1 p.1.2 • (x p.1.1 p.1.2 - x p.1.1 (a p.1.1)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [signedDiff_eq_smul, smul_smul]
      change (idxSign hn p * r.1 p.1.1 p.1.2 * idxSign hn p) • _ = _
      have hm : idxSign hn p * r.1 p.1.1 p.1.2 * idxSign hn p = r.1 p.1.1 p.1.2 := by
        calc idxSign hn p * r.1 p.1.1 p.1.2 * idxSign hn p
            = (idxSign hn p * idxSign hn p) * r.1 p.1.1 p.1.2 := by ring
          _ = r.1 p.1.1 p.1.2 := by rw [idxSign_mul_self, one_mul]
      rw [hm]
    rw [h1, ← sum_grid_eq_apex_diff r.2.1 a, r.2.2]
  -- Particular solution α₀ : Idx → ℝ of ∑ p, α₀ p • signedDiff hn x a p = d
  have hex_α₀ : ∃ α₀ : Idx → ℝ, ∑ p : Idx, α₀ p • signedDiff hn x a p = d := by
    have hle : n + 1 ≤ Fintype.card Idx := by rw [h2n]; omega
    obtain ⟨S', _, hS'card⟩ := Finset.exists_superset_card_eq (s := (∅ : Finset Idx)) (by simp) hle
    let eqv : Fin (n + 1) ≃ S' := (Fintype.equivFinOfCardEq (by simp [hS'card])).symm
    let cols : Fin (n + 1) → Idx := fun j => (eqv j).1
    have hinj : Function.Injective cols := fun j₁ j₂ h => eqv.injective (Subtype.ext h)
    have hdet : (subDiffMatrix x a cols).det ≠ 0 := hgen a cols hinj
    let c : Fin (n + 1) → ℝ := (subDiffMatrix x a cols)⁻¹.mulVec d
    let α₀ : Idx → ℝ := fun p => if hp : p ∈ S' then idxSign hn p * c (eqv.symm ⟨p, hp⟩) else 0
    refine ⟨α₀, ?_⟩
    ext r
    have hmul : (subDiffMatrix x a cols).mulVec c = d := by
      dsimp [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    rw [← congrFun hmul r]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, subDiffMatrix]
    have hrew : ∑ p : Idx, α₀ p * signedDiff hn x a p r =
        ∑ p ∈ S'.attach, c (eqv.symm p) * (x p.1.1.1 p.1.1.2 r - x p.1.1.1 (a p.1.1.1) r) := by
      have h1 : ∑ p : Idx, α₀ p * signedDiff hn x a p r =
          ∑ p ∈ S', α₀ p * signedDiff hn x a p r :=
        (Finset.sum_subset (Finset.subset_univ S')
          (f := fun p : Idx => α₀ p * signedDiff hn x a p r)
          (fun p _ hp => by simp [α₀, hp])).symm
      rw [h1, ← Finset.sum_attach S']
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [signedDiff_eq_smul]
      simp only [α₀, p.2, dite_true, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      calc idxSign hn p.1 * c (eqv.symm p) * (idxSign hn p.1 * (x p.1.1.1 p.1.1.2 r - x p.1.1.1 (a p.1.1.1) r))
          = (idxSign hn p.1 * idxSign hn p.1) * (c (eqv.symm p) * (x p.1.1.1 p.1.1.2 r - x p.1.1.1 (a p.1.1.1) r)) := by ring
        _ = c (eqv.symm p) * (x p.1.1.1 p.1.1.2 r - x p.1.1.1 (a p.1.1.1) r) := by rw [idxSign_mul_self, one_mul]
    rw [hrew, ← Finset.univ_eq_attach]
    refine Fintype.sum_equiv eqv.symm _ _ fun p => ?_
    dsimp only [cols]
    simp only [Equiv.apply_symm_apply]
    ring
  obtain ⟨α₀, hα₀⟩ := hex_α₀
  let h : Idx → W → ℝ := fun p r => α₀ p + g p r
  have hh_sum : ∀ r : W, ∑ p : Idx, h p r • signedDiff hn x a p = d := by
    intro r
    simp only [h, add_smul, Finset.sum_add_distrib, hα₀, hg_sum, add_zero]
  -- Key Lemma A: for every B of card n - 1, evalB : W →ₗ[ℝ] (B → ℝ) is bijective!
  have hevalB_bij : ∀ B : Finset Idx, B.card = n - 1 →
      Function.Bijective (fun r : W => fun p : B => g p.1 r) := by
    intro B hB
    let L : W →ₗ[ℝ] (B → ℝ) :=
      { toFun := fun r p => g p.1 r
        map_add' := fun r₁ r₂ => by ext p; exact (g p.1).map_add r₁ r₂
        map_smul' := fun c r => by ext p; exact (g p.1).map_smul c r }
    have hker : LinearMap.ker L = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro r hr
      have hzero_B : ∀ p ∈ B, r.1 p.1.1 p.1.2 = 0 := by
        intro p hp
        have hgp : g p r = 0 := congrFun (LinearMap.mem_ker.mp hr) ⟨p, hp⟩
        change idxSign hn p * r.1 p.1.1 p.1.2 = 0 at hgp
        exact (mul_eq_zero.mp hgp).resolve_left (idxSign_ne_zero hn p)
      have hBc : Bᶜ.card ≤ n + 1 := by
        rw [Finset.card_compl, h2n, hB]; omega
      have hr0 := eq_zero_of_support_le hgen r.2 a Bᶜ hBc
        (fun p hp => hzero_B p (by simpa using hp))
      exact Subtype.ext hr0
    have hdim : Module.finrank ℝ W = Module.finrank ℝ (B → ℝ) := by
      rw [hW_dim, Module.finrank_pi, Fintype.card_coe, hB]
    have hsurj : LinearMap.range L = ⊤ :=
      (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hdim).mp hker
    exact ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hsurj⟩
  -- Key Lemma B: no r : W can have ≥ n zeros of h!
  have hnot_n_zeros : ∀ r : W, (Finset.univ.filter (fun p : Idx => h p r = 0)).card < n := by
    intro r
    by_contra hge
    push Not at hge
    obtain ⟨Z₀, hZ₀_sub, hZ₀_card⟩ := Finset.exists_subset_card_eq hge
    let Z₀c : Finset Idx := Z₀ᶜ
    have hZ₀c_card : Z₀c.card = n := by
      dsimp [Z₀c]; rw [Finset.card_compl, h2n, hZ₀_card]; omega
    let eqv : Fin n ≃ Z₀c := (Fintype.equivFinOfCardEq (by simp [hZ₀c_card])).symm
    let f : Fin n → Idx := fun j => (eqv j).1
    have hinj : Function.Injective f := fun j₁ j₂ h => eqv.injective (Subtype.ext h)
    have hdet : (Matrix.of (fun r' (j : Fin (n + 1)) =>
        if hj : j.1 < n then signedDiff hn x a (f ⟨j.1, hj⟩) r' else d r')).det ≠ 0 :=
      hd_gen f hinj
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of (fun r' (j : Fin (n + 1)) =>
      if hj : j.1 < n then signedDiff hn x a (f ⟨j.1, hj⟩) r' else d r')
    let w : Fin (n + 1) → ℝ := fun j =>
      if hj : j.1 < n then h (f ⟨j.1, hj⟩) r else -1
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hlast := congrFun hw0 ⟨n, Nat.lt_succ_self n⟩
      simp [w] at hlast
    have hMw : M.mulVec w = 0 := by
      ext r'
      simp only [Matrix.mulVec, dotProduct, M, w, Matrix.of_apply, Pi.zero_apply]
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ (Fin.last n).1 < n := by simp
      simp only [hlast, dite_false]
      have hsum_n : ∑ j : Fin n,
          (if hj : (j.castSucc).1 < n then signedDiff hn x a (f ⟨(j.castSucc).1, hj⟩) r' else d r') *
          (if hj : (j.castSucc).1 < n then h (f ⟨(j.castSucc).1, hj⟩) r else -1) =
          ∑ p ∈ Z₀c, h p r * signedDiff hn x a p r' := by
        have h1 : ∑ j : Fin n,
            (if hj : (j.castSucc).1 < n then signedDiff hn x a (f ⟨(j.castSucc).1, hj⟩) r' else d r') *
            (if hj : (j.castSucc).1 < n then h (f ⟨(j.castSucc).1, hj⟩) r else -1) =
            ∑ j : Fin n, h (f j) r * signedDiff hn x a (f j) r' := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Fin.val_castSucc, j.2, dite_true, Fin.eta]
          ring
        rw [h1, ← Finset.sum_attach Z₀c, ← Finset.univ_eq_attach]
        exact Fintype.sum_equiv eqv _ _ (fun _ => rfl)
      rw [hsum_n]
      have hd_eq : ∑ p ∈ Z₀c, h p r * signedDiff hn x a p r' = d r' := by
        have hfull : ∑ p : Idx, h p r * signedDiff hn x a p r' = d r' := by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hh_sum r) r'
        rw [← hfull]
        exact Finset.sum_subset (Finset.subset_univ Z₀c) fun p _ hp => by
          have hpZ : p ∈ Z₀ := by simpa [Z₀c] using hp
          have hp0 : h p r = 0 := (Finset.mem_filter.mp (hZ₀_sub hpZ)).2
          rw [hp0, zero_mul]
      rw [hd_eq]
      ring
    have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
    have hw0 : w = 0 := by
      calc w = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).mulVec w := (Matrix.one_mulVec w).symm
        _ = (M⁻¹ * M).mulVec w := by rw [hinv]
        _ = M⁻¹.mulVec (M.mulVec w) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hMw, Matrix.mulVec_zero]
    exact hw_ne hw0
  -- Define Verts and Doors
  let Verts : Finset (Finset Idx) := Finset.univ.filter fun B =>
    B.card = n - 1 ∧ ∃ r : W, (∀ p ∈ B, h p r = 0) ∧ (∀ q ∉ B, 0 < h q r)
  let doorSet (T : Fin (n - 2) → Fin 3) (hT : ∀ j : Fin (n - 2), T j ≠ a ⟨j.1, by omega⟩) :
      Finset Idx :=
    Finset.univ.image fun j : Fin (n - 2) => ⟨(⟨j.1, by omega⟩, T j), hT j⟩
  have hdoorSet_card : ∀ (T : Fin (n - 2) → Fin 3) (hT : ∀ j, T j ≠ a ⟨j.1, by omega⟩),
      (doorSet T hT).card = n - 2 := by
    intro T hT
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ heq => by
      have := congrArg (fun p : Idx => p.1.1.1) heq
      exact Fin.ext this), Finset.card_fin]
  -- Valid door tuples
  let ValidT : Finset (Fin (n - 2) → Fin 3) :=
    Finset.univ.filter fun T => ∀ j : Fin (n - 2), T j ≠ a ⟨j.1, by omega⟩
  -- Key Lemma C: For every T ∈ ValidT, Odd #{B ∈ Verts | doorSet T ⊆ B} ↔ IsDoorRay hn x a T!
  have hcol_parity : ∀ (T : Fin (n - 2) → Fin 3) (hT : ∀ j, T j ≠ a ⟨j.1, by omega⟩),
      Odd (Verts.filter (fun B => doorSet T hT ⊆ B)).card ↔ IsDoorRay hn x a T := by
    intro T hT
    let D : Finset Idx := doorSet T hT
    have hD_card : D.card = n - 2 := hdoorSet_card T hT
    -- Pick any q₀ ∉ D to extend D to size n - 1
    have hDc_card : Dᶜ.card = n + 2 := by rw [Finset.card_compl, h2n, hD_card]; omega
    obtain ⟨q₀, hq₀c⟩ := (Finset.card_pos.mp (by omega) : Dᶜ.Nonempty)
    have hDc_ne : Dᶜ.Nonempty := ⟨q₀, hq₀c⟩
    have hq₀ : q₀ ∉ D := Finset.mem_compl.mp hq₀c
    let B₀ : Finset Idx := insert q₀ D
    have hB₀_card : B₀.card = n - 1 := by rw [Finset.card_insert_of_notMem hq₀, hD_card]; omega
    obtain ⟨hinjB₀, hsurjB₀⟩ := hevalB_bij B₀ hB₀_card
    -- Base point r₀ ∈ W with h p r₀ = 0 for all p ∈ D (and g q₀ r₀ = 0)
    obtain ⟨r₀, hr₀_eq⟩ := hsurjB₀ (fun p => -α₀ p.1)
    have hr₀_D : ∀ p ∈ D, h p r₀ = 0 := fun p hp => by
      have := congrFun hr₀_eq ⟨p, Finset.mem_insert_of_mem hp⟩
      dsimp [h]; linarith
    -- Direction uD ∈ W with g p uD = 0 for all p ∈ D and g q₀ uD = 1
    obtain ⟨uD, huD_eq⟩ := hsurjB₀ (fun p => if p.1 = q₀ then 1 else 0)
    have huD_D : ∀ p ∈ D, g p uD = 0 := fun p hp => by
      have hne : p ≠ q₀ := fun heq => hq₀ (heq ▸ hp)
      have := congrFun huD_eq ⟨p, Finset.mem_insert_of_mem hp⟩
      simpa [hne] using this
    have huD_q0 : g q₀ uD = 1 := by
      have := congrFun huD_eq ⟨q₀, Finset.mem_insert_self _ _⟩
      simpa using this
    have huD_ne : uD ≠ 0 := fun h0 => by rw [h0, map_zero] at huD_q0; norm_num at huD_q0
    -- For every q ∉ D, g q uD ≠ 0!
    have huD_nz : ∀ q : Idx, q ∉ D → g q uD ≠ 0 := by
      intro q hq hgq0
      have hcard' : (insert q D).card = n - 1 := by rw [Finset.card_insert_of_notMem hq, hD_card]; omega
      have hinj' := (hevalB_bij (insert q D) hcard').1
      have h0 : uD = 0 := hinj' (by
        ext ⟨p, hp⟩
        rcases Finset.mem_insert.mp hp with rfl | hpD
        · simp [hgq0]
        · simp [huD_D p hpD])
      exact huD_ne h0
    -- Any r ∈ W with ∀ p ∈ D, h p r = 0 equals r₀ + t • uD for t = g q₀ (r - r₀)!
    have hline : ∀ r : W, (∀ p ∈ D, h p r = 0) → ∃ t : ℝ, r = r₀ + t • uD := by
      intro r hrD
      let t : ℝ := g q₀ (r - r₀)
      refine ⟨t, ?_⟩
      have hdiff0 : r - (r₀ + t • uD) = 0 := hinjB₀ (by
        ext ⟨p, hp⟩
        simp only [map_sub, map_add, map_smul, smul_eq_mul, map_zero]
        rcases Finset.mem_insert.mp hp with rfl | hpD
        · simp [t, huD_q0]
        · have h1 := hrD p hpD
          have h2 := hr₀_D p hpD
          have h3 := huD_D p hpD
          dsimp [h] at h1 h2
          rw [h3, mul_zero, add_zero]
          linarith)
      exact sub_eq_zero.mp hdiff0
    -- Crossing time tq q = - h q r₀ / g q uD for q ∉ D
    let tq : Idx → ℝ := fun q => -h q r₀ / g q uD
    have hh_line : ∀ (q : Idx), q ∉ D → ∀ t : ℝ,
        h q (r₀ + t • uD) = g q uD * (t - tq q) := by
      intro q hq t
      have hnz := huD_nz q hq
      simp only [h, map_add, map_smul, smul_eq_mul, tq]
      field_simp [hnz]
      ring
    -- Crossing times are pairwise distinct on Dᶜ
    have htq_inj : ∀ q₁ ∈ Dᶜ, ∀ q₂ ∈ Dᶜ, tq q₁ = tq q₂ → q₁ = q₂ := by
      intro q₁ hq₁ q₂ hq₂ heq
      by_contra hne
      have hq₁' : q₁ ∉ D := Finset.mem_compl.mp hq₁
      have hq₂' : q₂ ∉ D := Finset.mem_compl.mp hq₂
      let r1 : W := r₀ + tq q₁ • uD
      let Z : Finset Idx := insert q₁ (insert q₂ D)
      have hZ_sub : Z ⊆ Finset.univ.filter (fun p : Idx => h p r1 = 0) := by
        intro p hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp hp with hpq1 | hp'
        · rw [hpq1, hh_line q₁ hq₁']; ring
        · rcases Finset.mem_insert.mp hp' with hpq2 | hpD
          · rw [hpq2, hh_line q₂ hq₂', heq]; ring
          · simp only [h, r1, map_add, map_smul, smul_eq_mul, huD_D p hpD, mul_zero, add_zero]
            exact hr₀_D p hpD
      have hZ_card : Z.card = n := by
        have hq1_not : q₁ ∉ insert q₂ D := fun hmem => by
          rcases Finset.mem_insert.mp hmem with h12 | hD
          · exact hne h12
          · exact hq₁' hD
        rw [Finset.card_insert_of_notMem hq1_not, Finset.card_insert_of_notMem hq₂', hD_card]
        omega
      have hlt := hnot_n_zeros r1
      have hle := Finset.card_le_card hZ_sub
      omega
    -- Partition Dᶜ into Spos and Sneg
    let Spos : Finset Idx := Dᶜ.filter fun q => 0 < g q uD
    let Sneg : Finset Idx := Dᶜ.filter fun q => g q uD < 0
    have hmem_Spos_or_Sneg : ∀ q ∈ Dᶜ, q ∈ Spos ∨ q ∈ Sneg := by
      intro q hq
      rcases lt_or_gt_of_ne (huD_nz q (Finset.mem_compl.mp hq)) with hlt | hgt
      · right; exact Finset.mem_filter.mpr ⟨hq, hlt⟩
      · left; exact Finset.mem_filter.mpr ⟨hq, hgt⟩
    -- Exact characterization of B ∈ Verts with D ⊆ B: B = insert q D for q ∈ GoodQ
    let GoodQ : Finset Idx := Dᶜ.filter fun q =>
      (∀ q' ∈ Spos, tq q' ≤ tq q) ∧ (∀ q' ∈ Sneg, tq q ≤ tq q')
    have hcard_eq_GoodQ : (Verts.filter (fun B => D ⊆ B)).card = GoodQ.card := by
      symm
      refine Finset.card_bij (fun q _ => insert q D) ?_ ?_ ?_
      · intro q hq
        obtain ⟨hqc, hpos, hneg⟩ := Finset.mem_filter.mp hq
        have hqD : q ∉ D := Finset.mem_compl.mp hqc
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          Finset.subset_insert q D⟩
        · rw [Finset.card_insert_of_notMem hqD, hD_card]; omega
        · refine ⟨r₀ + tq q • uD, ?_, ?_⟩
          · intro p hp
            rcases Finset.mem_insert.mp hp with hpq | hpD
            · rw [hpq, hh_line q hqD]; ring
            · simp only [h, map_add, map_smul, smul_eq_mul, huD_D p hpD, mul_zero, add_zero]
              exact hr₀_D p hpD
          · intro q' hq'
            have hq'ne : q' ≠ q := fun heq => hq' (heq ▸ Finset.mem_insert_self q D)
            have hq'D : q' ∉ D := fun hpD => hq' (Finset.mem_insert_of_mem hpD)
            have hq'c : q' ∈ Dᶜ := Finset.mem_compl.mpr hq'D
            have htne : tq q' ≠ tq q := fun heq => hq'ne (htq_inj q' hq'c q hqc heq)
            rw [hh_line q' hq'D]
            rcases hmem_Spos_or_Sneg q' hq'c with hsp | hsn
            · have hgpos : 0 < g q' uD := (Finset.mem_filter.mp hsp).2
              have hle : tq q' ≤ tq q := hpos q' hsp
              have hlt : tq q' < tq q := lt_of_le_of_ne hle htne
              exact mul_pos hgpos (sub_pos.mpr hlt)
            · have hgneg : g q' uD < 0 := (Finset.mem_filter.mp hsn).2
              have hle : tq q ≤ tq q' := hneg q' hsn
              have hlt : tq q < tq q' := lt_of_le_of_ne hle htne.symm
              exact mul_pos_of_neg_of_neg hgneg (sub_neg.mpr hlt)
      · intro q₁ hq₁ q₂ hq₂ heq
        have hq₁D : q₁ ∉ D := Finset.mem_compl.mp (Finset.mem_filter.mp hq₁).1
        have hmem : q₁ ∈ insert q₂ D := heq ▸ Finset.mem_insert_self q₁ D
        rcases Finset.mem_insert.mp hmem with rfl | hD
        · rfl
        · exact absurd hD hq₁D
      · intro B hB
        obtain ⟨hBV, hDsub⟩ := Finset.mem_filter.mp hB
        obtain ⟨_, hBcard, r, hr0, hrpos⟩ := Finset.mem_filter.mp hBV
        have hsdiff_card : (B \ D).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card hDsub; omega
        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hsdiff_card
        have hq_sdiff : q ∈ B \ D := hq_eq ▸ Finset.mem_singleton_self q
        obtain ⟨hqB, hqD⟩ := Finset.mem_sdiff.mp hq_sdiff
        have hBins : insert q D = B := by
          ext p
          by_cases hpD : p ∈ D
          · simp [hpD, hDsub hpD]
          · constructor
            · intro hp
              rcases Finset.mem_insert.mp hp with rfl | hpD'
              · exact hqB
              · exact absurd hpD' hpD
            · intro hpB
              have hp_sd : p ∈ B \ D := Finset.mem_sdiff.mpr ⟨hpB, hpD⟩
              rw [hq_eq, Finset.mem_singleton] at hp_sd
              exact hp_sd ▸ Finset.mem_insert_self q D
        obtain ⟨t, rfl⟩ := hline r (fun p hp => hr0 p (hDsub hp))
        have ht_eq : t = tq q := by
          have h0 : h q (r₀ + t • uD) = 0 := hr0 q hqB
          rw [hh_line q hqD] at h0
          have hsub0 : t - tq q = 0 := (mul_eq_zero.mp h0).resolve_left (huD_nz q hqD)
          linarith
        subst ht_eq
        refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hqD, ?_, ?_⟩, hBins⟩
        · intro q' hq'
          by_cases heq : q' = q
          · rw [heq]
          · have hq'D : q' ∉ D := Finset.mem_compl.mp (Finset.mem_filter.mp hq').1
            have hq'B : q' ∉ B := by
              rw [← hBins]; intro hmem
              rcases Finset.mem_insert.mp hmem with rfl | hD
              · exact heq rfl
              · exact hq'D hD
            have hpos' : 0 < h q' (r₀ + tq q • uD) := hrpos q' hq'B
            rw [hh_line q' hq'D] at hpos'
            have hgpos : 0 < g q' uD := (Finset.mem_filter.mp hq').2
            have hsub : 0 < tq q - tq q' := pos_of_mul_pos_right hpos' (le_of_lt hgpos)
            linarith
        · intro q' hq'
          by_cases heq : q' = q
          · rw [heq]
          · have hq'D : q' ∉ D := Finset.mem_compl.mp (Finset.mem_filter.mp hq').1
            have hq'B : q' ∉ B := by
              rw [← hBins]; intro hmem
              rcases Finset.mem_insert.mp hmem with rfl | hD
              · exact heq rfl
              · exact hq'D hD
            have hpos' : 0 < h q' (r₀ + tq q • uD) := hrpos q' hq'B
            rw [hh_line q' hq'D] at hpos'
            have hgneg : g q' uD < 0 := (Finset.mem_filter.mp hq').2
            have hsub : tq q - tq q' < 0 := by
              by_contra hge
              push Not at hge
              have : g q' uD * (tq q - tq q') ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hgneg) hge
              linarith
            linarith
    -- Parity of GoodQ.card: Odd GoodQ.card ↔ Spos = ∅ ∨ Sneg = ∅
    have hGoodQ_odd : Odd GoodQ.card ↔ Spos = ∅ ∨ Sneg = ∅ := by
      by_cases hSp : Spos = ∅
      · have hSn_eq : Sneg = Dᶜ := by
          ext q
          constructor
          · intro hq; exact (Finset.mem_filter.mp hq).1
          · intro hq
            rcases hmem_Spos_or_Sneg q hq with h1 | h2
            · simp [hSp] at h1
            · exact h2
        obtain ⟨q_min, hq_min_mem, hq_min_le⟩ := Finset.exists_min_image Dᶜ tq hDc_ne
        have hGoodQ_eq : GoodQ = {q_min} := by
          ext q
          simp only [GoodQ, Finset.mem_filter, Finset.mem_singleton, hSp, Finset.notMem_empty,
            IsEmpty.forall_iff, implies_true, true_and, hSn_eq]
          constructor
          · rintro ⟨hqc, hle⟩
            have heq : tq q = tq q_min := le_antisymm (hle q_min hq_min_mem) (hq_min_le q hqc)
            exact htq_inj q hqc q_min hq_min_mem heq
          · rintro rfl
            exact ⟨hq_min_mem, hq_min_le⟩
        rw [hGoodQ_eq, Finset.card_singleton]
        exact ⟨fun _ => Or.inl hSp, fun _ => odd_one⟩
      · by_cases hSn : Sneg = ∅
        · have hSp_eq : Spos = Dᶜ := by
            ext q
            constructor
            · intro hq; exact (Finset.mem_filter.mp hq).1
            · intro hq
              rcases hmem_Spos_or_Sneg q hq with h1 | h2
              · exact h1
              · simp [hSn] at h2
          obtain ⟨q_max, hq_max_mem, hq_max_ge⟩ := Finset.exists_max_image Dᶜ tq hDc_ne
          have hGoodQ_eq : GoodQ = {q_max} := by
            ext q
            simp only [GoodQ, Finset.mem_filter, Finset.mem_singleton, hSn, Finset.notMem_empty,
              IsEmpty.forall_iff, implies_true, and_true, hSp_eq]
            constructor
            · rintro ⟨hqc, hge⟩
              have heq : tq q = tq q_max := le_antisymm (hq_max_ge q hqc) (hge q_max hq_max_mem)
              exact htq_inj q hqc q_max hq_max_mem heq
            · rintro rfl
              exact ⟨hq_max_mem, hq_max_ge⟩
          rw [hGoodQ_eq, Finset.card_singleton]
          exact ⟨fun _ => Or.inr hSn, fun _ => odd_one⟩
        · have hSp_ne : Spos.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSp
          have hSn_ne : Sneg.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSn
          obtain ⟨q_p, hqp_mem, hqp_max⟩ := Finset.exists_max_image Spos tq hSp_ne
          obtain ⟨q_n, hqn_mem, hqn_min⟩ := Finset.exists_min_image Sneg tq hSn_ne
          have hqp_c : q_p ∈ Dᶜ := (Finset.mem_filter.mp hqp_mem).1
          have hqn_c : q_n ∈ Dᶜ := (Finset.mem_filter.mp hqn_mem).1
          have hqp_ne_qn : q_p ≠ q_n := by
            intro heq
            have h1 : 0 < g q_p uD := (Finset.mem_filter.mp hqp_mem).2
            have h2 : g q_p uD < 0 := heq ▸ (Finset.mem_filter.mp hqn_mem).2
            linarith
          have htne : tq q_p ≠ tq q_n := fun heq => hqp_ne_qn (htq_inj q_p hqp_c q_n hqn_c heq)
          have hnot_odd : ¬ Odd GoodQ.card := by
            rcases lt_or_gt_of_ne htne with hlt | hgt
            · have hGoodQ_eq : GoodQ = {q_p, q_n} := by
                ext q
                simp only [GoodQ, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hqc, hpos, hneg⟩
                  rcases hmem_Spos_or_Sneg q hqc with hsp | hsn
                  · left
                    have heq : tq q = tq q_p := le_antisymm (hqp_max q hsp) (hpos q_p hqp_mem)
                    exact htq_inj q hqc q_p hqp_c heq
                  · right
                    have heq : tq q = tq q_n := le_antisymm (hneg q_n hqn_mem) (hqn_min q hsn)
                    exact htq_inj q hqc q_n hqn_c heq
                · rintro (rfl | rfl)
                  · exact ⟨hqp_c, hqp_max, fun q' hq' => le_trans (le_of_lt hlt) (hqn_min q' hq')⟩
                  · exact ⟨hqn_c, fun q' hq' => le_trans (hqp_max q' hq') (le_of_lt hlt), hqn_min⟩
              rw [hGoodQ_eq, Finset.card_pair hqp_ne_qn]
              decide
            · have hGoodQ_eq : GoodQ = ∅ := by
                ext q
                simp only [GoodQ, Finset.mem_filter, Finset.notMem_empty, iff_false]
                rintro ⟨_, hpos, hneg⟩
                have h1 := hpos q_p hqp_mem
                have h2 := hneg q_n hqn_mem
                linarith
              rw [hGoodQ_eq, Finset.card_empty]
              decide
          exact ⟨fun hodd => absurd hodd hnot_odd,
            fun hor => hor.elim (fun h => absurd h hSp) (fun h => absurd h hSn)⟩
    -- Connect Spos = ∅ ∨ Sneg = ∅ to IsDoorRay hn x a T
    have hS_iff_door : (Spos = ∅ ∨ Sneg = ∅) ↔ IsDoorRay hn x a T := by
      constructor
      · intro hor
        refine ⟨hT, ?_⟩
        rcases hor with hSp | hSn
        · refine ⟨(-uD).1, (-uD).2, ?_, ?_, ?_⟩
          · intro h0
            apply huD_ne
            apply Subtype.ext
            have : -(uD.1) = 0 := h0
            exact neg_eq_zero.mp this
          · intro j
            let p : Idx := ⟨(⟨j.1, by omega⟩, T j), hT j⟩
            have hpD : p ∈ D := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
            have hg0 : g p uD = 0 := huD_D p hpD
            have hu0 : uD.1 ⟨j.1, by omega⟩ (T j) = 0 :=
              (mul_eq_zero.mp hg0).resolve_left (idxSign_ne_zero hn p)
            change -uD.1 ⟨j.1, by omega⟩ (T j) = 0
            linarith
          · intro k b hb
            let p : Idx := ⟨(k, b), hb⟩
            have hgle : g p uD ≤ 0 := by
              by_cases hpD : p ∈ D
              · rw [huD_D p hpD]
              · by_contra hgt
                push Not at hgt
                have hmem : p ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hpD, hgt⟩
                simp [hSp] at hmem
            change idxSign hn p * uD.1 k b ≤ 0 at hgle
            change if k = k₀ then 0 ≤ -uD.1 k b else -uD.1 k b ≤ 0
            unfold idxSign at hgle
            dsimp only [p, k₀] at hgle ⊢
            split_ifs with hk
            · simp only [hk, ite_true, one_mul] at hgle; rw [hk]; linarith
            · simp only [hk, ite_false, neg_mul, one_mul] at hgle; linarith
        · refine ⟨uD.1, uD.2, fun h0 => huD_ne (Subtype.ext h0), ?_, ?_⟩
          · intro j
            let p : Idx := ⟨(⟨j.1, by omega⟩, T j), hT j⟩
            have hpD : p ∈ D := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
            have hg0 : g p uD = 0 := huD_D p hpD
            exact (mul_eq_zero.mp hg0).resolve_left (idxSign_ne_zero hn p)
          · intro k b hb
            let p : Idx := ⟨(k, b), hb⟩
            have hgge : 0 ≤ g p uD := by
              by_cases hpD : p ∈ D
              · rw [huD_D p hpD]
              · by_contra hlt
                push Not at hlt
                have hmem : p ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hpD, hlt⟩
                simp [hSn] at hmem
            change 0 ≤ idxSign hn p * uD.1 k b at hgge
            unfold idxSign at hgge
            dsimp only [p] at hgge
            split_ifs with hk
            · simp only [hk, ite_true, one_mul] at hgge; rw [hk]; exact hgge
            · simp only [hk, ite_false, neg_mul, one_mul] at hgge; linarith
      · rintro ⟨_, v, hv_mem, hv_ne, hv_T, hv_sign⟩
        let w : W := ⟨v, hv_mem⟩
        have hw_ne : w ≠ 0 := fun h0 => hv_ne (congrArg Subtype.val h0)
        have hw_D : ∀ p ∈ D, g p w = 0 := by
          intro p hp
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
          change idxSign hn _ * v ⟨j.1, by omega⟩ (T j) = 0
          rw [hv_T j, mul_zero]
        let c : ℝ := g q₀ w
        have hw_eq : w = c • uD := by
          have hdiff : w - c • uD = 0 := hinjB₀ (by
            ext ⟨p, hp⟩
            simp only [map_sub, map_smul, smul_eq_mul, map_zero]
            rcases Finset.mem_insert.mp hp with rfl | hpD
            · simp [c, huD_q0]
            · rw [hw_D p hpD, huD_D p hpD]; ring)
          exact sub_eq_zero.mp hdiff
        have hc_ne : c ≠ 0 := by
          intro hc0
          apply hw_ne
          rw [hw_eq, hc0, zero_smul]
        have hgw_nn : ∀ p : Idx, 0 ≤ g p w := by
          intro p
          have hs := hv_sign p.1.1 p.1.2 p.2
          change 0 ≤ idxSign hn p * v p.1.1 p.1.2
          unfold idxSign
          split_ifs with hk
          · simp only [hk, ite_true] at hs; rw [hk]; linarith
          · simp only [hk, ite_false] at hs; linarith
        rcases lt_or_gt_of_ne hc_ne with hcn | hcp
        · left
          ext q
          simp only [Spos, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
          intro _
          have hnn := hgw_nn q
          rw [hw_eq, map_smul, smul_eq_mul] at hnn
          by_contra hgt
          push Not at hgt
          have : c * g q uD < 0 := mul_neg_of_neg_of_pos hcn hgt
          linarith
        · right
          ext q
          simp only [Sneg, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
          intro _
          have hnn := hgw_nn q
          rw [hw_eq, map_smul, smul_eq_mul] at hnn
          by_contra hlt
          push Not at hlt
          have : c * g q uD < 0 := mul_neg_of_pos_of_neg hcp hlt
          linarith
    rw [hcard_eq_GoodQ, hGoodQ_odd, hS_iff_door]
  -- Double counting over (B ∈ Verts, t ∈ ValidT.attach)
  let doorOf (t : ValidT) : Finset Idx := doorSet t.1 (Finset.mem_filter.mp t.2).2
  have hdouble :
      ∑ B ∈ Verts, (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card =
      ∑ t ∈ ValidT.attach, (Verts.filter (fun B => doorOf t ⊆ B)).card := by
    calc ∑ B ∈ Verts, (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card
        = ∑ B ∈ Verts, ∑ t ∈ ValidT.attach, if doorOf t ⊆ B then 1 else 0 := by
            refine Finset.sum_congr rfl fun B _ => by simp [Finset.card_filter]
      _ = ∑ t ∈ ValidT.attach, ∑ B ∈ Verts, if doorOf t ⊆ B then 1 else 0 := Finset.sum_comm
      _ = ∑ t ∈ ValidT.attach, (Verts.filter (fun B => doorOf t ⊆ B)).card := by
            refine Finset.sum_congr rfl fun t _ => by simp [Finset.card_filter]
  have hrhs_odd : Odd (∑ t ∈ ValidT.attach, (Verts.filter (fun B => doorOf t ⊆ B)).card) := by
    rw [Nat.odd_iff]
    have hmod_eq :
        (∑ t ∈ ValidT.attach, (Verts.filter (fun B => doorOf t ⊆ B)).card) % 2 =
        (∑ t ∈ ValidT.attach, if IsDoorRay hn x a t.1 then 1 else 0) % 2 := by
      rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have hpar := hcol_parity t.1 (Finset.mem_filter.mp t.2).2
      by_cases hd : IsDoorRay hn x a t.1
      · have hodd := hpar.mpr hd
        dsimp only [doorOf]
        rw [if_pos hd, Nat.odd_iff.mp hodd]
      · have hnot : ¬ Odd (Verts.filter (fun B => doorOf t ⊆ B)).card := fun ho => hd (hpar.mp ho)
        have h0 : (Verts.filter (fun B => doorOf t ⊆ B)).card % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one (Verts.filter (fun B => doorOf t ⊆ B)).card with h0 | h1
          · exact h0
          · exact absurd (Nat.odd_iff.mpr h1) hnot
        rw [if_neg hd, h0]
    rw [hmod_eq]
    have hcount : (∑ t ∈ ValidT.attach, if IsDoorRay hn x a t.1 then 1 else 0) =
        Set.ncard {T : Fin (n - 2) → Fin 3 | IsDoorRay hn x a T} := by
      have h1 : (∑ t ∈ ValidT.attach, if IsDoorRay hn x a t.1 then 1 else 0) =
          (ValidT.attach.filter (fun t => IsDoorRay hn x a t.1)).card :=
        (Finset.card_filter _ _).symm
      have h2 : (ValidT.attach.filter (fun t => IsDoorRay hn x a t.1)).card =
          (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card := by
        refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
        · intro t ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
        · intro t₁ _ t₂ _ heq; exact Subtype.ext heq
        · intro T hT
          have hdoor : IsDoorRay hn x a T := (Finset.mem_filter.mp hT).2
          have hTv : T ∈ ValidT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdoor.1⟩
          exact ⟨⟨T, hTv⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hdoor⟩, rfl⟩
      have h3 : Set.ncard {T : Fin (n - 2) → Fin 3 | IsDoorRay hn x a T} =
          (Finset.univ.filter (fun T : Fin (n - 2) → Fin 3 => IsDoorRay hn x a T)).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext T; simp
      rw [h1, h2, h3]
    rw [hcount]
    exact Nat.odd_iff.mp hodd_rays
  have hlhs_odd : Odd (∑ B ∈ Verts, (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card) :=
    hdouble ▸ hrhs_odd
  -- Therefore some B ∈ Verts has odd door degree!
  have hex_oddB : ∃ B ∈ Verts, Odd (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card := by
    by_contra hall
    push Not at hall
    have heven : Even (∑ B ∈ Verts, (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card) := by
      rw [Nat.even_iff, Finset.sum_nat_mod]
      have h0 : ∀ B ∈ Verts, (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card % 2 = 0 := by
        intro B hB
        rcases Nat.mod_two_eq_zero_or_one (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card with h0 | h1
        · exact h0
        · exact absurd (Nat.odd_iff.mpr h1) (hall B hB)
      rw [Finset.sum_eq_zero h0]; norm_num
    exact (Nat.not_even_iff_odd.mpr hlhs_odd) heven
  obtain ⟨B, hBV, hoddB⟩ := hex_oddB
  obtain ⟨_, hBcard, r, hr0, hrpos⟩ := Finset.mem_filter.mp hBV
  -- Define β p = h p r ≥ 0
  refine ⟨fun p => h p r, ?_, hh_sum r, ?_⟩
  · intro p
    dsimp only
    by_cases hpB : p ∈ B
    · rw [hr0 p hpB]
    · exact le_of_lt (hrpos p hpB)
  · -- Row parity: B must either hit k₀ or hit every k ≠ k₀!
    by_contra hneither
    push Not at hneither
    obtain ⟨hno_k0, k_miss, hk_ne, hno_kmiss⟩ := hneither
    have hB_no_k0 : ∀ p ∈ B, p.1.1 ≠ k₀ := fun p hp hk => hno_k0 p hk (hr0 p hp)
    have hB_no_km : ∀ p ∈ B, p.1.1 ≠ k_miss := fun p hp hk => hno_kmiss p hk (hr0 p hp)
    by_cases hlt : k_miss.1 < n - 2
    · -- Missing coordinate < n - 2 → door degree is 0 (even)!
      have hempty : ValidT.attach.filter (fun t => doorOf t ⊆ B) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hsub
        let j : Fin (n - 2) := ⟨k_miss.1, hlt⟩
        let p : Idx := ⟨(⟨j.1, by omega⟩, t.1 j), (Finset.mem_filter.mp t.2).2 j⟩
        have hp_door : p ∈ doorOf t := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        have hpB : p ∈ B := hsub hp_door
        exact hB_no_km p hpB (Fin.ext rfl)
      rw [hempty, Finset.card_empty] at hoddB
      exact (by decide : ¬ Odd 0) hoddB
    · -- Missing coordinate must be k₁ = n - 2!
      have hkm_eq : k_miss = k₁ := by
        apply Fin.ext
        have h1 : k_miss.1 < n := k_miss.2
        have h2 : k_miss.1 ≠ n - 1 := fun heq => hk_ne (Fin.ext heq)
        show k_miss.1 = n - 2
        omega
      have hB_lt : ∀ p ∈ B, p.1.1.1 < n - 2 := by
        intro p hp
        have h1 : p.1.1.1 < n := p.1.1.2
        have h2 : p.1.1.1 ≠ n - 1 := fun heq => hB_no_k0 p hp (Fin.ext heq)
        have h3 : p.1.1.1 ≠ n - 2 := fun heq => hB_no_km p hp (hkm_eq ▸ Fin.ext heq)
        omega
      -- Fiber of B at each j : Fin (n - 2)
      let fib : Fin (n - 2) → Finset (Fin 3) := fun j =>
        (B.filter (fun p => p.1.1 = ⟨j.1, by omega⟩)).image (fun p => p.1.2)
      have hfib_card : ∀ j : Fin (n - 2),
          (fib j).card = (B.filter (fun p => p.1.1 = ⟨j.1, by omega⟩)).card := by
        intro j
        refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Subtype.ext (Prod.ext (h1.trans h2.symm) heq)
      have hsum_fib : ∑ j : Fin (n - 2), (fib j).card = n - 1 := by
        have h1 : ∑ j : Fin (n - 2), (fib j).card =
            ∑ j : Fin (n - 2), (B.filter (fun p => p.1.1 = ⟨j.1, by omega⟩)).card :=
          Finset.sum_congr rfl fun j _ => hfib_card j
        have h2 : B.card = ∑ j : Fin (n - 2), (B.filter (fun p => p.1.1 = ⟨j.1, by omega⟩)).card := by
          have ha : B.card = ∑ p ∈ B, ∑ j : Fin (n - 2), if p.1.1 = ⟨j.1, by omega⟩ then 1 else 0 := by
            rw [Finset.card_eq_sum_ones]
            refine Finset.sum_congr rfl fun p hp => ?_
            symm
            rw [Finset.sum_eq_single (⟨p.1.1.1, hB_lt p hp⟩ : Fin (n - 2))]
            · simp
            · intro j _ hj
              have hne : p.1.1 ≠ ⟨j.1, by omega⟩ := fun heq => hj (Fin.ext (congrArg Fin.val heq).symm)
              simp [hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [ha, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.card_filter]
        rw [h1, ← h2, hBcard]
      -- By pigeonhole, some j₂ has (fib j₂).card = 2!
      have hex_two : ∃ j₂ : Fin (n - 2), (fib j₂).card = 2 := by
        have hge2 : ∃ j₂ : Fin (n - 2), 2 ≤ (fib j₂).card := by
          by_contra hall
          push Not at hall
          have hle1 : ∀ j : Fin (n - 2), (fib j).card ≤ 1 := fun j => Nat.lt_succ_iff.mp (hall j)
          have hsum_le : ∑ j : Fin (n - 2), (fib j).card ≤ ∑ _j : Fin (n - 2), (1 : ℕ) :=
            Finset.sum_le_sum fun j _ => hle1 j
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum_le
          omega
        obtain ⟨j₂, hj₂⟩ := hge2
        have hle2 : (fib j₂).card ≤ 2 := by
          have hsub : fib j₂ ⊆ Finset.univ.erase (a ⟨j₂.1, by omega⟩) := by
            intro b hb
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
            have hpk := (Finset.mem_filter.mp hp).2
            exact Finset.mem_erase.mpr ⟨hpk ▸ p.2, Finset.mem_univ _⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
          omega
        exact ⟨j₂, le_antisymm hle2 hj₂⟩
      -- Bijection between ValidT.attach.filter (doorOf · ⊆ B) and Fintype.piFinset fib
      have hcard_prod : (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card =
          ∏ j : Fin (n - 2), (fib j).card := by
        rw [← Fintype.card_piFinset]
        refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
        · intro t ht
          have hsub : doorOf t ⊆ B := (Finset.mem_filter.mp ht).2
          refine Fintype.mem_piFinset.mpr fun j => ?_
          let p : Idx := ⟨(⟨j.1, by omega⟩, t.1 j), (Finset.mem_filter.mp t.2).2 j⟩
          have hpB : p ∈ B := hsub (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
          exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpB, rfl⟩, rfl⟩
        · intro t₁ _ t₂ _ heq; exact Subtype.ext heq
        · intro T hT
          have hTfib := Fintype.mem_piFinset.mp hT
          have hTvalid : T ∈ ValidT := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
            obtain ⟨p, hp, hpb⟩ := Finset.mem_image.mp (hTfib j)
            have hpk := (Finset.mem_filter.mp hp).2
            rw [← hpb, ← hpk]
            exact p.2
          refine ⟨⟨T, hTvalid⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
          intro p hp
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨p', hp', hpb'⟩ := Finset.mem_image.mp (hTfib j)
          obtain ⟨hp'B, hp'k⟩ := Finset.mem_filter.mp hp'
          have hpeq : (⟨(⟨j.1, by omega⟩, T j), (Finset.mem_filter.mp hTvalid).2 j⟩ : Idx) = p' :=
            Subtype.ext (Prod.ext hp'k.symm hpb'.symm)
          exact hpeq ▸ hp'B
      obtain ⟨j₂, hj₂⟩ := hex_two
      have hdvd : 2 ∣ (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card := by
        have h1 : (fib j₂).card ∣ ∏ j : Fin (n - 2), (fib j).card :=
          Finset.dvd_prod_of_mem (fun j => (fib j).card) (Finset.mem_univ j₂)
        rw [hj₂, ← hcard_prod] at h1
        exact h1
      have heven : Even (ValidT.attach.filter (fun t => doorOf t ⊆ B)).card := even_iff_two_dvd.mpr hdvd
      exact (Nat.not_even_iff_odd.mpr hoddB) heven

end VCDimConvexLib
