/-
Copyright 2026 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0

Adapted 2026-12-04 to split the original proof at its section boundaries.
Proof bodies are unchanged. See NOTICE.
-/

module

public import WisemanVCDim.Section04

@[expose] public section

namespace VCDimConvexLib

/- ### Section 5: Constant bound `VC_n(C) ≤ 2` for every convex set in `ℝ^{n+1}` (`n ≥ 2`) -/

/-- Every convex set in `ℝ^{n+1}` for `n ≥ 2` has additive `VC_n` dimension at most `2`. -/
lemma hasAddVCNDimAtMost_two_of_convex_rn_add_one {n : ℕ} (hn : 2 ≤ n)
    {C : Set (Fin (n + 1) → ℝ)} (hC : Convex ℝ C) :
    HasAddVCNDimAtMost C n 2 := by
  classical
  intro x₀ y₀ hxy₀
  have hxy₀' : ∀ i s, y₀ s + gridPt x₀ i ∈ C ↔ i ∈ s := hxy₀
  -- Step 1: Perturb x₀ to a generic grid x preserving convex shattering
  obtain ⟨ε₁, hε₁, hopen₁⟩ := exists_strict_separator_of_shatters hC hxy₀'
  obtain ⟨x, hx_close, hgen⟩ := exists_generic_grid_close x₀ hε₁
  obtain ⟨C₁, hC₁, hxy₁⟩ := hopen₁ x y₀ hx_close (fun s r => by simp [hε₁])
  -- Step 2: Find an apex a* with an odd number of door rays
  obtain ⟨a, hodd_rays⟩ := exists_odd_door_rays_apex hn hC₁ hxy₁ hgen
  -- Step 3: Define the two special subsets Spos and Sneg
  let k₀ : Fin n := ⟨n - 1, by omega⟩
  let Epos : Set (Fin n → Fin 3) := {i | i k₀ ≠ a k₀ ∧ ∀ k, k ≠ k₀ → i k = a k}
  let Eneg : Set (Fin n → Fin 3) := {i | i k₀ = a k₀ ∧ ∀ k, k ≠ k₀ → i k ≠ a k}
  let Spos : Set (Fin n → Fin 3) := Eposᶜ
  let Sneg : Set (Fin n → Fin 3) := Enegᶜ
  have hS_ne : Sneg ≠ Spos := by
    intro heq
    let i₀ : Fin n → Fin 3 := Function.update a k₀ (otherFin3 (a k₀)).1
    have hi_in_Epos : i₀ ∈ Epos := by
      refine ⟨?_, fun k hk => by simp [i₀, hk]⟩
      simp [i₀, (otherFin3 (a k₀)).2]
    have hi_not_Eneg : i₀ ∉ Eneg := fun h => (otherFin3 (a k₀)).2 (by simpa [i₀] using h.1)
    have hmem : i₀ ∈ Sneg := hi_not_Eneg
    rw [heq] at hmem
    exact hmem hi_in_Epos
  -- Step 4: Perturb ONLY y₀ Sneg so d = y Sneg - y Spos avoids all n-column spans of signedDiff
  obtain ⟨ε₂, hε₂, hopen₂⟩ := exists_strict_separator_of_shatters hC₁ hxy₁
  have hspan : ∀ f : Fin n → NonApexIdx n a, Function.Injective f →
      ∃ w : Fin (n + 1) → ℝ,
        (Matrix.of (fun r (j : Fin (n + 1)) =>
          if h : j.1 < n then signedDiff hn x a (f ⟨j.1, h⟩) r else w r)).det ≠ 0 := by
    intro f hf
    have hcard_im : (Finset.univ.image f).card < Fintype.card (NonApexIdx n a) := by
      rw [card_nonApexIdx]
      calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := Finset.card_fin n
        _ < 2 * n := by omega
    have hcompl_ne : (Finset.univ.image f)ᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have h1 : (Finset.univ.image f)ᶜ.card = 0 := by rw [hemp, Finset.card_empty]
      rw [Finset.card_compl] at h1
      omega
    obtain ⟨p_ex, hp_ex⟩ := hcompl_ne
    have hp_not : p_ex ∉ Finset.univ.image f := Finset.mem_compl.mp hp_ex
    refine ⟨signedDiff hn x a p_ex, ?_⟩
    let cols : Fin (n + 1) → NonApexIdx n a := fun j =>
      if hj : j.1 < n then f ⟨j.1, hj⟩ else p_ex
    have hinj : Function.Injective cols := by
      intro j₁ j₂ heq
      by_cases h1 : j₁.1 < n <;> by_cases h2 : j₂.1 < n
      · simp only [cols, h1, h2, dite_true] at heq
        have := hf heq
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) this)
      · simp only [cols, h1, h2, dite_true, dite_false] at heq
        exact absurd (Finset.mem_image.mpr ⟨⟨j₁.1, h1⟩, Finset.mem_univ _, heq⟩) hp_not
      · simp only [cols, h1, h2, dite_true, dite_false] at heq
        exact absurd (Finset.mem_image.mpr ⟨⟨j₂.1, h2⟩, Finset.mem_univ _, heq.symm⟩) hp_not
      · exact Fin.ext (by omega)
    have hmat_eq :
        Matrix.of (fun r (j : Fin (n + 1)) =>
          if h : j.1 < n then signedDiff hn x a (f ⟨j.1, h⟩) r else signedDiff hn x a p_ex r) =
        subDiffMatrix x a cols * Matrix.diagonal (fun j => idxSign hn (cols j)) := by
      ext r j
      simp only [Matrix.of_apply, Matrix.mul_diagonal, subDiffMatrix]
      by_cases hj : j.1 < n
      · simp only [hj, dite_true, cols]
        rw [signedDiff_eq_smul]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      · simp only [hj, dite_false, cols]
        rw [signedDiff_eq_smul]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
    rw [hmat_eq, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (hgen a cols hinj) ?_
    exact Finset.prod_ne_zero_iff.mpr fun j _ => idxSign_ne_zero hn (cols j)
  obtain ⟨u, hu_close, hd_gen⟩ :=
    exists_vec_avoiding_n_spans (signedDiff hn x a) hspan (y₀ Spos) (y₀ Sneg) hε₂
  let y : Set (Fin n → Fin 3) → (Fin (n + 1) → ℝ) := fun s => if s = Sneg then u else y₀ s
  have hy_close : ∀ s r, |y s r - y₀ s r| < ε₂ := by
    intro s r
    by_cases hs : s = Sneg
    · simpa [y, hs] using hu_close r
    · simp [y, hs, hε₂]
  obtain ⟨C₂, hC₂, hxy₂⟩ := hopen₂ x y (fun k b r => by simp [hε₂]) hy_close
  have hd_eq : y Sneg - y Spos = u - y₀ Spos := by
    simp [y, hS_ne.symm]
  -- Step 5: Apply bipartite parity handshaking to obtain winning conic representation β
  obtain ⟨β, hβ_nn, hβ_sum, hwin⟩ :=
    exists_winning_conic_repr hn hgen a hodd_rays (y Sneg - y Spos) (hd_eq ▸ hd_gen)
  -- Helper: gridPt difference under single-coordinate update
  have hgrid_upd : ∀ (i : Fin n → Fin 3) (k : Fin n) (b : Fin 3),
      gridPt x (Function.update i k b) - gridPt x i = x k b - x k (i k) := by
    intro i k b
    unfold gridPt
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      simp [Function.update_of_ne hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  -- Step 6: Primal convex-combination contradiction in BOTH winning cases!
  let M : ℝ := ∑ p : NonApexIdx n a, β p
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun p _ => hβ_nn p
  have h1M_pos : 0 < 1 + M := by linarith
  let w : Option (NonApexIdx n a) → ℝ := fun o =>
    match o with
    | none => 1 / (1 + M)
    | some p => β p / (1 + M)
  have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option (NonApexIdx n a))), 0 ≤ w o := by
    intro o _
    cases o with
    | none => exact div_nonneg zero_le_one (le_of_lt h1M_pos)
    | some p => exact div_nonneg (hβ_nn p) (le_of_lt h1M_pos)
  have hw_sum : ∑ o ∈ (Finset.univ : Finset (Option (NonApexIdx n a))), w o = 1 := by
    rw [Fintype.sum_option]
    simp only [w, ← Finset.sum_div]
    change 1 / (1 + M) + M / (1 + M) = 1
    field_simp [ne_of_gt h1M_pos]
  rcases hwin with ⟨p₀, hp₀_k, hp₀_zero⟩ | hall_neg
  · -- Case 1: β p₀ = 0 at k₀ = n - 1 → y Spos + gridPt x q₁ ∈ C₂ (contradiction!)
    let b₀ : Fin 3 := p₀.1.2
    have hb₀_ne : b₀ ≠ a k₀ := by
      dsimp [b₀, k₀]; rw [← hp₀_k]; exact p₀.2
    let b₁ : Fin 3 := thirdFin3 (a k₀) b₀
    have hb₁_ne_a : b₁ ≠ a k₀ := thirdFin3_ne_left hb₀_ne.symm
    let q₁ : Fin n → Fin 3 := Function.update a k₀ b₁
    have hq₁_not_Spos : q₁ ∉ Spos := by
      intro hmem
      exact hmem ⟨by simpa [q₁] using hb₁_ne_a, fun k hk => by simp [q₁, hk]⟩
    have hq₁_in_Sneg : q₁ ∈ Sneg := fun h => hb₁_ne_a (by simpa [q₁] using h.1)
    let pts : Option (NonApexIdx n a) → (Fin (n + 1) → ℝ) := fun o =>
      match o with
      | none => y Sneg + gridPt x q₁
      | some p =>
          if p.1.1 = k₀ then y Spos + gridPt x a
          else y Spos + gridPt x (Function.update q₁ p.1.1 p.1.2)
    have hpts_mem : ∀ o ∈ (Finset.univ : Finset (Option (NonApexIdx n a))), pts o ∈ C₂ := by
      intro o _
      cases o with
      | none => exact (hxy₂ q₁ Sneg).mpr hq₁_in_Sneg
      | some p =>
        dsimp [pts]
        split_ifs with hpk
        · exact (hxy₂ a Spos).mpr (fun h => h.1 rfl)
        · refine (hxy₂ _ Spos).mpr (fun h => ?_)
          have h1 := h.2 p.1.1 hpk
          simp only [Function.update_self] at h1
          exact p.2 h1
    have hcomb_eq : ∑ o ∈ (Finset.univ : Finset (Option (NonApexIdx n a))), w o • pts o =
        y Spos + gridPt x q₁ := by
      rw [Fintype.sum_option]
      have hterm : ∀ p : NonApexIdx n a,
          β p • pts (some p) = β p • (y Spos + gridPt x q₁) - β p • signedDiff hn x a p := by
        intro p
        dsimp [pts]
        split_ifs with hpk
        · by_cases hpb : p.1.2 = b₀
          · have hpeq : p = p₀ := Subtype.ext (Prod.ext (hpk.trans hp₀_k.symm) hpb)
            rw [hpeq, hp₀_zero]; simp
          · have hpb1 : p.1.2 = b₁ := fin3_eq_of_ne_ne hb₀_ne.symm (hpk ▸ p.2) hpb
            have hdiff : gridPt x q₁ - gridPt x a = signedDiff hn x a p := by
              rw [hgrid_upd a k₀ b₁]
              unfold signedDiff
              dsimp only [k₀] at hpk ⊢
              simp only [hpk, ite_true, hpb1]
            rw [← hdiff]; module
        · have hdiff : gridPt x q₁ - gridPt x (Function.update q₁ p.1.1 p.1.2) =
              signedDiff hn x a p := by
            have h1 := hgrid_upd q₁ p.1.1 p.1.2
            have hq1_p : q₁ p.1.1 = a p.1.1 := Function.update_of_ne hpk _ _
            unfold signedDiff
            dsimp only [k₀] at hpk
            simp only [hpk, ite_false]
            ext r
            have h1r := congrFun h1 r
            simp only [Pi.sub_apply, hq1_p] at h1r ⊢
            linarith
          rw [← hdiff]; module
      have hscaled : (1 + M) • (w none • pts none + ∑ p : NonApexIdx n a, w (some p) • pts (some p)) =
          (1 + M) • (y Spos + gridPt x q₁) := by
        rw [smul_add, Finset.smul_sum]
        have hnone : (1 + M) • (w none • pts none) = y Sneg + gridPt x q₁ := by
          rw [smul_smul]; dsimp [w, pts]
          have h1 : (1 + M) * (1 / (1 + M)) = 1 := by field_simp [ne_of_gt h1M_pos]
          rw [h1, one_smul]
        have hsome : ∑ p : NonApexIdx n a, (1 + M) • (w (some p) • pts (some p)) =
            ∑ p : NonApexIdx n a, (β p • (y Spos + gridPt x q₁) - β p • signedDiff hn x a p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [smul_smul]; dsimp [w]
          have h1 : (1 + M) * (β p / (1 + M)) = β p := by field_simp [ne_of_gt h1M_pos]
          rw [h1, hterm p]
        rw [hnone, hsome, Finset.sum_sub_distrib, ← Finset.sum_smul, hβ_sum]
        change (y Sneg + gridPt x q₁) + (M • (y Spos + gridPt x q₁) - (y Sneg - y Spos)) =
          (1 + M) • (y Spos + gridPt x q₁)
        module
      exact smul_right_injective _ (ne_of_gt h1M_pos) hscaled
    have hmemC₂ : y Spos + gridPt x q₁ ∈ C₂ := by
      rw [← hcomb_eq]
      exact hC₂.sum_mem hw_nn hw_sum hpts_mem
    exact hq₁_not_Spos ((hxy₂ q₁ Spos).mp hmemC₂)
  · -- Case 2: For every k ≠ k₀, ∃ p with p.1.1 = k and β p = 0 → y Sneg + gridPt x qneg ∈ C₂!
    let b_zero : ∀ k : Fin n, k ≠ k₀ → NonApexIdx n a := fun k hk => Classical.choose (hall_neg k hk)
    have hb_zero_k : ∀ k hk, (b_zero k hk).1.1 = k := fun k hk => (Classical.choose_spec (hall_neg k hk)).1
    have hb_zero_val : ∀ k hk, β (b_zero k hk) = 0 := fun k hk => (Classical.choose_spec (hall_neg k hk)).2
    let qneg : Fin n → Fin 3 := fun k =>
      if hk : k = k₀ then a k₀ else thirdFin3 (a k) (b_zero k hk).1.2
    have hqneg_ne_a : ∀ k, k ≠ k₀ → qneg k ≠ a k := by
      intro k hk
      simp only [qneg, hk, dite_false]
      have hne : (b_zero k hk).1.2 ≠ a k := by
        have h2 := (b_zero k hk).2; rwa [hb_zero_k k hk] at h2
      exact thirdFin3_ne_left hne.symm
    have hqneg_not_Sneg : qneg ∉ Sneg := by
      intro hmem
      exact hmem ⟨by simp [qneg], hqneg_ne_a⟩
    have hqneg_in_Spos : qneg ∈ Spos := fun h => h.1 (by simp [qneg])
    let pts : Option (NonApexIdx n a) → (Fin (n + 1) → ℝ) := fun o =>
      match o with
      | none => y Spos + gridPt x qneg
      | some p =>
          if p.1.1 = k₀ then y Sneg + gridPt x (Function.update qneg k₀ p.1.2)
          else y Sneg + gridPt x (Function.update qneg p.1.1 (a p.1.1))
    have hpts_mem : ∀ o ∈ (Finset.univ : Finset (Option (NonApexIdx n a))), pts o ∈ C₂ := by
      intro o _
      cases o with
      | none => exact (hxy₂ qneg Spos).mpr hqneg_in_Spos
      | some p =>
        dsimp [pts]
        split_ifs with hpk
        · refine (hxy₂ _ Sneg).mpr (fun h => ?_)
          have h1 := h.1
          simp only [Function.update_self] at h1
          exact (hpk ▸ p.2) h1
        · refine (hxy₂ _ Sneg).mpr (fun h => ?_)
          have h1 := h.2 p.1.1 hpk
          simp only [Function.update_self] at h1
          exact h1 rfl
    have hcomb_eq : ∑ o ∈ (Finset.univ : Finset (Option (NonApexIdx n a))), w o • pts o =
        y Sneg + gridPt x qneg := by
      rw [Fintype.sum_option]
      have hterm : ∀ p : NonApexIdx n a,
          β p • pts (some p) = β p • (y Sneg + gridPt x qneg) + β p • signedDiff hn x a p := by
        intro p
        dsimp [pts]
        split_ifs with hpk
        · have hdiff : gridPt x (Function.update qneg k₀ p.1.2) - gridPt x qneg =
              signedDiff hn x a p := by
            rw [hgrid_upd qneg k₀ p.1.2]
            have hqk : qneg k₀ = a k₀ := by simp [qneg]
            unfold signedDiff
            dsimp only [k₀] at hpk hqk ⊢
            simp only [hpk, ite_true, hqk]
          rw [← hdiff]; module
        · by_cases hpb : p.1.2 = (b_zero p.1.1 hpk).1.2
          · have hpeq : p = b_zero p.1.1 hpk :=
              Subtype.ext (Prod.ext (hb_zero_k p.1.1 hpk).symm hpb)
            rw [hpeq, hb_zero_val p.1.1 hpk]; simp
          · have hne_bz : (b_zero p.1.1 hpk).1.2 ≠ a p.1.1 := by
              have h2 := (b_zero p.1.1 hpk).2; rwa [hb_zero_k p.1.1 hpk] at h2
            have hpb_eq : p.1.2 = qneg p.1.1 := by
              simp only [qneg, hpk, dite_false]
              exact fin3_eq_of_ne_ne hne_bz.symm p.2 hpb
            have hdiff : gridPt x (Function.update qneg p.1.1 (a p.1.1)) - gridPt x qneg =
                signedDiff hn x a p := by
              rw [hgrid_upd qneg p.1.1 (a p.1.1)]
              unfold signedDiff
              dsimp only [k₀] at hpk
              simp only [hpk, ite_false, hpb_eq]
            rw [← hdiff]; module
      have hscaled : (1 + M) • (w none • pts none + ∑ p : NonApexIdx n a, w (some p) • pts (some p)) =
          (1 + M) • (y Sneg + gridPt x qneg) := by
        rw [smul_add, Finset.smul_sum]
        have hnone : (1 + M) • (w none • pts none) = y Spos + gridPt x qneg := by
          rw [smul_smul]; dsimp [w, pts]
          have h1 : (1 + M) * (1 / (1 + M)) = 1 := by field_simp [ne_of_gt h1M_pos]
          rw [h1, one_smul]
        have hsome : ∑ p : NonApexIdx n a, (1 + M) • (w (some p) • pts (some p)) =
            ∑ p : NonApexIdx n a, (β p • (y Sneg + gridPt x qneg) + β p • signedDiff hn x a p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [smul_smul]; dsimp [w]
          have h1 : (1 + M) * (β p / (1 + M)) = β p := by field_simp [ne_of_gt h1M_pos]
          rw [h1, hterm p]
        rw [hnone, hsome, Finset.sum_add_distrib, ← Finset.sum_smul, hβ_sum]
        change (y Spos + gridPt x qneg) + (M • (y Sneg + gridPt x qneg) + (y Sneg - y Spos)) =
          (1 + M) • (y Sneg + gridPt x qneg)
        module
      exact smul_right_injective _ (ne_of_gt h1M_pos) hscaled
    have hmemC₂ : y Sneg + gridPt x qneg ∈ C₂ := by
      rw [← hcomb_eq]
      exact hC₂.sum_mem hw_nn hw_sum hpts_mem
    exact hqneg_not_Sneg ((hxy₂ qneg Sneg).mp hmemC₂)

end VCDimConvexLib
