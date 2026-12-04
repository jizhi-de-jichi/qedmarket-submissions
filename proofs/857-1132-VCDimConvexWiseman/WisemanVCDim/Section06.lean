/-
Copyright 2026 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0

Adapted 2026-12-04 to split the original proof at its section boundaries.
Proof bodies are unchanged. See NOTICE.
-/

module

public import WisemanVCDim.Section05

@[expose] public section

namespace VCDimConvexLib

/- ### Section 6: Classical `n = 1` bound `VC(C) ≤ 3` for every convex set in `ℝ²` -/

/-- Helper for `n = 1`: once `y {b, b'} - y {a, a'} = c₁ • (x a - q) + c₂ • (x b - q)` with
`c₁, c₂ ≥ 0` and `q` on both open segments `(x a, x a')` and `(x b, x b')`, convex shattering
fails by a 2-way dichotomy on `c₁ (1 - t_a) ≤ c₂ t_a`. -/
lemma convex_quad_contradiction {C : Set (Fin 2 → ℝ)} (hC : Convex ℝ C)
    {x : Fin 4 → (Fin 2 → ℝ)} {y : Set (Fin 4) → (Fin 2 → ℝ)}
    (hxy : ∀ i s, y s + x i ∈ C ↔ i ∈ s)
    {a a' b b' : Fin 4} (hba : b ≠ a) (hba' : b ≠ a') (ha'b : a' ≠ b) (ha'b' : a' ≠ b')
    {ta tb c₁ c₂ : ℝ} (hta0 : 0 < ta) (hta1 : ta < 1) (htb0 : 0 < tb) (htb1 : tb < 1)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {q : Fin 2 → ℝ}
    (hqa : q = ta • x a + (1 - ta) • x a')
    (hqb : q = tb • x b + (1 - tb) • x b')
    (hd : y ({b, b'} : Set (Fin 4)) - y ({a, a'} : Set (Fin 4)) =
      c₁ • (x a - q) + c₂ • (x b - q)) : False := by
  let Sp : Set (Fin 4) := {a, a'}
  let Sm : Set (Fin 4) := {b, b'}
  have hmem_a : y Sp + x a ∈ C := (hxy a Sp).mpr (Or.inl rfl)
  have hmem_a' : y Sp + x a' ∈ C := (hxy a' Sp).mpr (Or.inr rfl)
  have hmem_b : y Sm + x b ∈ C := (hxy b Sm).mpr (Or.inl rfl)
  have hmem_b' : y Sm + x b' ∈ C := (hxy b' Sm).mpr (Or.inr rfl)
  rcases le_total (c₁ * (1 - ta)) (c₂ * ta) with hle | hge
  · -- Branch 1: y Sp + x b ∈ C!
    have h1c_pos : 0 < 1 + c₂ := by linarith
    let w₀ : ℝ := 1 / (1 + c₂)
    let w₁ : ℝ := (c₂ * ta - c₁ * (1 - ta)) / (1 + c₂)
    let w₂ : ℝ := ((c₂ + c₁) * (1 - ta)) / (1 + c₂)
    have hw₀ : 0 ≤ w₀ := div_nonneg zero_le_one (le_of_lt h1c_pos)
    have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) (le_of_lt h1c_pos)
    have hw₂ : 0 ≤ w₂ := div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt h1c_pos)
    have hsum1 : w₀ + w₁ + w₂ = 1 := by
      dsimp [w₀, w₁, w₂]; field_simp [ne_of_gt h1c_pos]; ring
    have hpt_eq : w₀ • (y Sm + x b) + w₁ • (y Sp + x a) + w₂ • (y Sp + x a') = y Sp + x b := by
      have hsc : (1 + c₂) • (w₀ • (y Sm + x b) + w₁ • (y Sp + x a) + w₂ • (y Sp + x a')) =
          (1 + c₂) • (y Sp + x b) := by
        have h0 : (1 + c₂) * w₀ = 1 := by dsimp [w₀]; field_simp [ne_of_gt h1c_pos]
        have h1 : (1 + c₂) * w₁ = c₂ * ta - c₁ * (1 - ta) := by dsimp [w₁]; field_simp [ne_of_gt h1c_pos]
        have h2 : (1 + c₂) * w₂ = (c₂ + c₁) * (1 - ta) := by dsimp [w₂]; field_simp [ne_of_gt h1c_pos]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, h0, h1, h2]
        have hySm : y Sm = y Sp + c₁ • (x a - q) + c₂ • (x b - q) := by
          ext r
          have hdr := congrFun hd r
          simp only [Sm, Sp, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdr ⊢
          linarith
        rw [hySm, hqa]
        module
      exact smul_right_injective _ (ne_of_gt h1c_pos) hsc
    have hmem : y Sp + x b ∈ C := by
      rw [← hpt_eq]
      let f : Fin 3 → (Fin 2 → ℝ) := ![y Sm + x b, y Sp + x a, y Sp + x a']
      let wf : Fin 3 → ℝ := ![w₀, w₁, w₂]
      have hsum_f : ∑ i ∈ (Finset.univ : Finset (Fin 3)), wf i • f i =
          w₀ • (y Sm + x b) + w₁ • (y Sp + x a) + w₂ • (y Sp + x a') := by
        simp [Fin.sum_univ_three, wf, f, add_assoc]
      rw [← hsum_f]
      refine hC.sum_mem (fun i _ => ?_) (by simp [Fin.sum_univ_three, wf, hsum1])
        (fun i _ => ?_)
      · fin_cases i <;> simpa [wf]
      · fin_cases i <;> simpa [f]
    have hb_in : b ∈ Sp := (hxy b Sp).mp hmem
    rcases hb_in with rfl | rfl
    · exact hba rfl
    · exact hba' rfl
  · -- Branch 2: y Sm + x a' ∈ C!
    let k : ℝ := c₁ * (1 - ta) / ta
    have hk_nn : 0 ≤ k := div_nonneg (mul_nonneg hc₁ (by linarith)) (le_of_lt hta0)
    have hc₂_le_k : c₂ ≤ k := by
      dsimp [k]; rw [le_div_iff₀ hta0]; linarith
    have h1k_pos : 0 < 1 + k := by linarith
    let w₀ : ℝ := 1 / (1 + k)
    let w₁ : ℝ := ((k - c₂) * tb + c₂) / (1 + k)
    let w₂ : ℝ := ((k - c₂) * (1 - tb)) / (1 + k)
    have hw₀ : 0 ≤ w₀ := div_nonneg zero_le_one (le_of_lt h1k_pos)
    have hw₁ : 0 ≤ w₁ := div_nonneg (add_nonneg (mul_nonneg (by linarith) (le_of_lt htb0)) hc₂) (le_of_lt h1k_pos)
    have hw₂ : 0 ≤ w₂ := div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt h1k_pos)
    have hsum1 : w₀ + w₁ + w₂ = 1 := by
      dsimp [w₀, w₁, w₂]; field_simp [ne_of_gt h1k_pos]; ring
    have hpt_eq : w₀ • (y Sp + x a') + w₁ • (y Sm + x b) + w₂ • (y Sm + x b') = y Sm + x a' := by
      have hsc : (1 + k) • (w₀ • (y Sp + x a') + w₁ • (y Sm + x b) + w₂ • (y Sm + x b')) =
          (1 + k) • (y Sm + x a') := by
        have h0 : (1 + k) * w₀ = 1 := by dsimp [w₀]; field_simp [ne_of_gt h1k_pos]
        have h1 : (1 + k) * w₁ = (k - c₂) * tb + c₂ := by dsimp [w₁]; field_simp [ne_of_gt h1k_pos]
        have h2 : (1 + k) * w₂ = (k - c₂) * (1 - tb) := by dsimp [w₂]; field_simp [ne_of_gt h1k_pos]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, h0, h1, h2]
        have hrel : c₁ • (x a - q) = (-k) • (x a' - q) := by
          have h1' : ta • (x a - q) = (-(1 - ta)) • (x a' - q) := by
            rw [hqa]; module
          have h2' : x a - q = (-(1 - ta) / ta) • (x a' - q) := by
            apply smul_right_injective _ (ne_of_gt hta0)
            dsimp only
            rw [h1', smul_smul]
            have : ta * (-(1 - ta) / ta) = -(1 - ta) := by field_simp [ne_of_gt hta0]
            rw [this]
          rw [h2', smul_smul]
          congr 1; dsimp [k]; ring
        have hySp : y Sp = y Sm + k • (x a' - q) - c₂ • (x b - q) := by
          have hd' : y Sm - y Sp = (-k) • (x a' - q) + c₂ • (x b - q) := by
            simpa [Sm, Sp, hrel] using hd
          ext r
          have hdr := congrFun hd' r
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdr ⊢
          linarith
        rw [hySp, hqb]
        module
      exact smul_right_injective _ (ne_of_gt h1k_pos) hsc
    have hmem : y Sm + x a' ∈ C := by
      rw [← hpt_eq]
      let f : Fin 3 → (Fin 2 → ℝ) := ![y Sp + x a', y Sm + x b, y Sm + x b']
      let wf : Fin 3 → ℝ := ![w₀, w₁, w₂]
      have hsum_f : ∑ i ∈ (Finset.univ : Finset (Fin 3)), wf i • f i =
          w₀ • (y Sp + x a') + w₁ • (y Sm + x b) + w₂ • (y Sm + x b') := by
        simp [Fin.sum_univ_three, wf, f, add_assoc]
      rw [← hsum_f]
      refine hC.sum_mem (fun i _ => ?_) (by simp [Fin.sum_univ_three, wf, hsum1])
        (fun i _ => ?_)
      · fin_cases i <;> simpa [wf]
      · fin_cases i <;> simpa [f]
    have ha'_in : a' ∈ Sm := (hxy a' Sm).mp hmem
    rcases ha'_in with rfl | rfl
    · exact ha'b rfl
    · exact ha'b' rfl

/-- Every convex set in `ℝ²` (`Fin 2 → ℝ`) has additive VC dimension at most `3`. -/
lemma hasAddVCDimAtMost_three_of_convex_fin2 {C : Set (Fin 2 → ℝ)} (hC : Convex ℝ C) :
    HasAddVCDimAtMost C 3 := by
  classical
  intro x y hxy
  -- Step 1: Non-trivial affine (Radon) dependence α : Fin 4 → ℝ
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun α => ![∑ i, α i * x i 0, ∑ i, α i * x i 1, ∑ i, α i]
      map_add' := fun α β => by
        ext r; fin_cases r <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c α => by
        ext r; fin_cases r <;> simp [mul_assoc, Finset.mul_sum] }
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp at hle
  obtain ⟨α, hα_mem, hα_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hα_sum : ∑ i : Fin 4, α i = 0 := by
    have := congrFun (LinearMap.mem_ker.mp hα_mem) 2
    simpa [L] using this
  have hα_x : ∑ i : Fin 4, α i • x i = 0 := by
    ext r
    fin_cases r
    · have := congrFun (LinearMap.mem_ker.mp hα_mem) 0
      simpa [L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    · have := congrFun (LinearMap.mem_ker.mp hα_mem) 1
      simpa [L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  -- Helper: no single index i₀ can have strict sign opposite to all other indices
  have hno_singleton : ∀ (β : Fin 4 → ℝ),
      (∑ i, β i = 0) → (∑ i, β i • x i = 0) →
      ∀ i₀ : Fin 4, 0 < β i₀ → (∀ j : Fin 4, j ≠ i₀ → β j ≤ 0) → False := by
    intro β hβs hβx i₀ hpos hrest
    let S : Finset (Fin 4) := Finset.univ.erase i₀
    let w : Fin 4 → ℝ := fun j => (-β j) / β i₀
    have hw_nn : ∀ j ∈ S, 0 ≤ w j := fun j hj =>
      div_nonneg (by linarith [hrest j (Finset.ne_of_mem_erase hj)]) (le_of_lt hpos)
    have hw_sum : ∑ j ∈ S, w j = 1 := by
      rw [← Finset.sum_div]
      have h1 : ∑ j ∈ S, -β j = β i₀ := by
        have hadd := Finset.add_sum_erase Finset.univ β (Finset.mem_univ i₀)
        rw [hβs] at hadd
        rw [Finset.sum_neg_distrib]
        linarith
      rw [h1, div_self (ne_of_gt hpos)]
    have hcomb : ∑ j ∈ S, w j • (y ({i₀}ᶜ) + x j) = y ({i₀}ᶜ) + x i₀ := by
      have h1 : ∑ j ∈ S, w j • (y ({i₀}ᶜ) + x j) =
          (∑ j ∈ S, w j) • y ({i₀}ᶜ) + ∑ j ∈ S, w j • x j := by
        simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
      rw [h1, hw_sum, one_smul]
      congr 1
      apply smul_right_injective _ (ne_of_gt hpos)
      dsimp only
      rw [Finset.smul_sum]
      have h2 : ∑ j ∈ S, β i₀ • (w j • x j) = ∑ j ∈ S, (-β j) • x j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]; dsimp [w]
        rw [mul_div_cancel₀ _ (ne_of_gt hpos)]
      rw [h2]
      have hadd := Finset.add_sum_erase Finset.univ (fun j => β j • x j) (Finset.mem_univ i₀)
      rw [hβx] at hadd
      have h3 : ∑ j ∈ S, (-β j) • x j = - ∑ j ∈ S, β j • x j := by
        simp [neg_smul, Finset.sum_neg_distrib]
      rw [h3]
      exact (eq_neg_of_add_eq_zero_left hadd).symm
    have hmem : y ({i₀}ᶜ) + x i₀ ∈ C := by
      rw [← hcomb]
      exact hC.sum_mem hw_nn hw_sum (fun j hj => (hxy j ({i₀}ᶜ)).mpr (Finset.ne_of_mem_erase hj))
    exact ((hxy i₀ ({i₀}ᶜ)).mp hmem) rfl
  -- Step 2: P and N both have card 2
  let P : Finset (Fin 4) := Finset.univ.filter (fun i => 0 < α i)
  let N : Finset (Fin 4) := Finset.univ.filter (fun i => α i < 0)
  have hP_ne : P.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle : ∀ i : Fin 4, α i ≤ 0 := fun i => by
      by_contra hgt; push Not at hgt
      have : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      simp [hemp] at this
    have hall0 : ∀ i : Fin 4, α i = 0 := fun i => by
      have hge : 0 ≤ -α i := by linarith [hle i]
      have hsum_neg : ∑ j : Fin 4, (-α j) = 0 := by rw [Finset.sum_neg_distrib, hα_sum, neg_zero]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by linarith [hle j])).mp hsum_neg i (Finset.mem_univ i)
      linarith
    exact hα_ne (funext hall0)
  have hN_ne : N.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hge : ∀ i : Fin 4, 0 ≤ α i := fun i => by
      by_contra hlt; push Not at hlt
      have : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      simp [hemp] at this
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hge j)).mp hα_sum
    exact hα_ne (funext fun i => hall0 i (Finset.mem_univ i))
  have hP_ge2 : 2 ≤ P.card := by
    have hpos : 1 ≤ P.card := Finset.card_pos.mpr hP_ne
    by_contra hlt
    have h1 : P.card = 1 := by omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    have hi₀_mem : i₀ ∈ P := hi₀ ▸ Finset.mem_singleton_self i₀
    have hi₀P : 0 < α i₀ := by simpa [P] using hi₀_mem
    have hrest : ∀ j : Fin 4, j ≠ i₀ → α j ≤ 0 := by
      intro j hj
      by_contra hgt; push Not at hgt
      have : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      rw [hi₀, Finset.mem_singleton] at this
      exact hj this
    exact hno_singleton α hα_sum hα_x i₀ hi₀P hrest
  have hN_ge2 : 2 ≤ N.card := by
    have hpos : 1 ≤ N.card := Finset.card_pos.mpr hN_ne
    by_contra hlt
    have h1 : N.card = 1 := by omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    have hi₀_mem : i₀ ∈ N := hi₀ ▸ Finset.mem_singleton_self i₀
    have hi₀N : α i₀ < 0 := by simpa [N] using hi₀_mem
    have hrest : ∀ j : Fin 4, j ≠ i₀ → (-α) j ≤ 0 := by
      intro j hj
      by_contra hgt; push Not at hgt
      simp only [Pi.neg_apply] at hgt
      have : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
      rw [hi₀, Finset.mem_singleton] at this
      exact hj this
    exact hno_singleton (-α) (by simp [Finset.sum_neg_distrib, hα_sum])
      (by simp [neg_smul, Finset.sum_neg_distrib, hα_x]) i₀
      (by simp only [Pi.neg_apply]; linarith) hrest
  have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun i _ h1 h2 => by linarith
  have hPN_le : P.card + N.card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
  have hP_card : P.card = 2 := by omega
  have hN_card : N.card = 2 := by omega
  obtain ⟨i₀, i₂, hi₀₂, hP_eq⟩ := Finset.card_eq_two.mp hP_card
  obtain ⟨i₁, i₃, hi₁₃, hN_eq⟩ := Finset.card_eq_two.mp hN_card
  have hα₀ : 0 < α i₀ := by simpa [P] using (hP_eq ▸ Finset.mem_insert_self i₀ {i₂} : i₀ ∈ P)
  have hα₂ : 0 < α i₂ := by simpa [P] using (hP_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂) : i₂ ∈ P)
  have hα₁ : α i₁ < 0 := by simpa [N] using (hN_eq ▸ Finset.mem_insert_self i₁ {i₃} : i₁ ∈ N)
  have hα₃ : α i₃ < 0 := by simpa [N] using (hN_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₃) : i₃ ∈ N)
  have h01 : i₀ ≠ i₁ := fun h => by linarith [h ▸ hα₀]
  have h03 : i₀ ≠ i₃ := fun h => by linarith [h ▸ hα₀]
  have h21 : i₂ ≠ i₁ := fun h => by linarith [h ▸ hα₂]
  have h23 : i₂ ≠ i₃ := fun h => by linarith [h ▸ hα₂]
  have hPN_univ : P ∪ N = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_union_of_disjoint hdisj, hP_card, hN_card, Fintype.card_fin])
  have hsum4 : ∀ {M : Type} [AddCommMonoid M] (f : Fin 4 → M),
      ∑ i : Fin 4, f i = f i₀ + f i₂ + (f i₁ + f i₃) := by
    intro M _ f
    rw [← hPN_univ, Finset.sum_union hdisj, hP_eq, hN_eq, Finset.sum_pair hi₀₂, Finset.sum_pair hi₁₃]
  -- Step 3: Crossing point q = t • x i₀ + (1 - t) • x i₂ = u • x i₁ + (1 - u) • x i₃
  let S : ℝ := α i₀ + α i₂
  have hS_pos : 0 < S := by linarith
  have hS_neg : (-α i₁) + (-α i₃) = S := by
    have h4 := hsum4 α
    rw [hα_sum] at h4
    dsimp [S]; linarith
  let t : ℝ := α i₀ / S
  let u : ℝ := (-α i₁) / S
  have ht0 : 0 < t := div_pos hα₀ hS_pos
  have ht1 : t < 1 := by dsimp [t, S]; rw [div_lt_one hS_pos]; linarith
  have hu0 : 0 < u := div_pos (by linarith) hS_pos
  have hu1 : u < 1 := by dsimp [u]; rw [div_lt_one hS_pos]; linarith
  let q : Fin 2 → ℝ := t • x i₀ + (1 - t) • x i₂
  have hq_eq : q = u • x i₁ + (1 - u) • x i₃ := by
    apply smul_right_injective _ (ne_of_gt hS_pos)
    dsimp only
    have h1t : S * (1 - t) = α i₂ := by dsimp [t, S]; field_simp [ne_of_gt hS_pos]; ring
    have h1u : S * (1 - u) = -α i₃ := by dsimp [u]; field_simp [ne_of_gt hS_pos]; linarith
    have ht' : S * t = α i₀ := by dsimp [t]; field_simp [ne_of_gt hS_pos]
    have hu' : S * u = -α i₁ := by dsimp [u]; field_simp [ne_of_gt hS_pos]
    dsimp [q]
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, ht', h1t, hu', h1u]
    have h4 := hsum4 (fun i => α i • x i)
    rw [hα_x] at h4
    ext r
    have h4r := congrFun h4 r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h4r ⊢
    linarith
  -- Step 4: v₀ = x i₀ - q and v₁ = x i₁ - q are linearly independent in ℝ²!
  let v₀ : Fin 2 → ℝ := x i₀ - q
  let v₁ : Fin 2 → ℝ := x i₁ - q
  -- Helper: a point x j cannot be a convex combination of two other points x k₁, x k₂
  have hno_seg : ∀ (j k₁ k₂ : Fin 4), j ≠ k₁ → j ≠ k₂ →
      ∀ (a₁ a₂ : ℝ), 0 ≤ a₁ → 0 ≤ a₂ → a₁ + a₂ = 1 →
      x j = a₁ • x k₁ + a₂ • x k₂ → False := by
    intro j k₁ k₂ hj1 hj2 a₁ a₂ ha₁ ha₂ hsum hxj
    let s : Set (Fin 4) := {k₁, k₂}
    have hmem : y s + x j ∈ C := by
      have heq : a₁ • (y s + x k₁) + a₂ • (y s + x k₂) = y s + x j := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hsum, one_smul, ← hxj]
      rw [← heq]
      exact hC ((hxy k₁ s).mpr (Or.inl rfl)) ((hxy k₂ s).mpr (Or.inr rfl)) ha₁ ha₂ hsum
    rcases (hxy j s).mp hmem with rfl | rfl
    · exact hj1 rfl
    · exact hj2 rfl
  have hv₀_ne : v₀ ≠ 0 := by
    intro hv0
    have hxi0 : x i₀ = u • x i₁ + (1 - u) • x i₃ := by
      rw [← hq_eq]; exact sub_eq_zero.mp hv0
    exact hno_seg i₀ i₁ i₃ h01 h03 u (1 - u) (le_of_lt hu0) (by linarith) (by ring) hxi0
  have hv₁_ne : v₁ ≠ 0 := by
    intro hv1
    have hxi1 : x i₁ = t • x i₀ + (1 - t) • x i₂ := by
      change x i₁ = q; exact sub_eq_zero.mp hv1
    exact hno_seg i₁ i₀ i₂ h01.symm h21.symm t (1 - t) (le_of_lt ht0) (by linarith) (by ring) hxi1
  have hli : LinearIndependent ℝ ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 • v₀ + c 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra hc1_ne
      let r : ℝ := -c 0 / c 1
      have hv1_eq : v₁ = r • v₀ := by
        apply smul_right_injective _ hc1_ne
        dsimp only
        rw [smul_smul]; dsimp [r]
        have : c 1 * (-c 0 / c 1) = -c 0 := by field_simp [hc1_ne]
        rw [this, neg_smul]
        exact eq_neg_of_add_eq_zero_right h0
      rcases lt_trichotomy r 0 with hr_neg | hr0 | hr_pos
      · -- r < 0 → x i₃ - q = (-u / (1 - u) * r) • (x i₀ - q) with positive scalar!
        let r' : ℝ := (-u / (1 - u)) * r
        have hr'_pos : 0 < r' := by
          dsimp [r']
          have h1 : -u / (1 - u) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
          exact mul_pos_of_neg_of_neg h1 hr_neg
        have hxi3_sub : x i₃ - q = r' • v₀ := by
          have h1 : (1 - u) • (x i₃ - q) = (-u) • v₁ := by
            dsimp [v₁]; rw [hq_eq]; module
          have h2 : x i₃ - q = (-u / (1 - u)) • v₁ := by
            apply smul_right_injective _ (by linarith : (1 - u) ≠ 0)
            dsimp only
            rw [h1, smul_smul]
            have : (1 - u) * (-u / (1 - u)) = -u := by field_simp [show (1 - u) ≠ 0 by linarith]
            rw [this]
          rw [h2, hv1_eq, smul_smul]
        rcases le_or_gt r' 1 with hle1 | hgt1
        · have hxi3 : x i₃ = ((1 - r') * t + r') • x i₀ + ((1 - r') * (1 - t)) • x i₂ := by
            have h1 : x i₃ = (1 - r') • q + r' • x i₀ := by
              have := eq_add_of_sub_eq hxi3_sub; dsimp [v₀] at this; rw [this]; module
            rw [h1]; dsimp [q]; module
          exact hno_seg i₃ i₀ i₂ h03.symm h23.symm _ _
            (by nlinarith) (by nlinarith) (by ring) hxi3
        · have hxi0 : x i₀ = ((1 - 1 / r') * (1 - u) + 1 / r') • x i₃ + ((1 - 1 / r') * u) • x i₁ := by
            have h1 : x i₀ - q = (1 / r') • (x i₃ - q) := by
              rw [hxi3_sub, smul_smul, one_div_mul_cancel (ne_of_gt hr'_pos), one_smul]
            have h2 : x i₀ = (1 - 1 / r') • q + (1 / r') • x i₃ := by
              have := eq_add_of_sub_eq h1; rw [this]; module
            rw [h2, hq_eq]; module
          have hinv_le : 1 / r' ≤ 1 := by rw [div_le_one hr'_pos]; linarith
          exact hno_seg i₀ i₃ i₁ h03 h01 _ _
            (by nlinarith [div_pos one_pos hr'_pos]) (by nlinarith) (by ring) hxi0
      · exact hv₁_ne (by simpa [hr0] using hv1_eq)
      · rcases le_or_gt r 1 with hle1 | hgt1
        · have hxi1 : x i₁ = ((1 - r) * t + r) • x i₀ + ((1 - r) * (1 - t)) • x i₂ := by
            have h1 : x i₁ = (1 - r) • q + r • x i₀ := by
              have := eq_add_of_sub_eq hv1_eq; dsimp [v₀] at this; rw [this]; module
            rw [h1]; dsimp [q]; module
          exact hno_seg i₁ i₀ i₂ h01.symm h21.symm _ _
            (by nlinarith) (by nlinarith) (by ring) hxi1
        · have hxi0 : x i₀ = ((1 - 1 / r) * u + 1 / r) • x i₁ + ((1 - 1 / r) * (1 - u)) • x i₃ := by
            have h1 : x i₀ - q = (1 / r) • (x i₁ - q) := by
              change v₀ = (1 / r) • v₁
              rw [hv1_eq, smul_smul, one_div_mul_cancel (ne_of_gt hr_pos), one_smul]
            have h2 : x i₀ = (1 - 1 / r) • q + (1 / r) • x i₁ := by
              have := eq_add_of_sub_eq h1; rw [this]; module
            rw [h2, hq_eq]; module
          have hinv_le : 1 / r ≤ 1 := by rw [div_le_one hr_pos]; linarith
          exact hno_seg i₀ i₁ i₃ h01 h03 _ _
            (by nlinarith [div_pos one_pos hr_pos]) (by nlinarith) (by ring) hxi0
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero] at h0
      exact (smul_eq_zero.mp h0).resolve_right hv₀_ne
    intro j; fin_cases j <;> assumption
  -- Step 5: Decompose d = y {i₁, i₃} - y {i₀, i₂} in basis {v₀, v₁}
  let L2 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun c => c 0 • v₀ + c 1 • v₁
      map_add' := fun c₁ c₂ => by simp only [Pi.add_apply]; module
      map_smul' := fun r c => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  have hL2_ker : LinearMap.ker L2 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    have h0 : ∑ i : Fin 2, c i • ![v₀, v₁] i = 0 := by
      simpa [Fin.sum_univ_two, L2] using LinearMap.mem_ker.mp hc
    exact funext (Fintype.linearIndependent_iff.mp hli c h0)
  have hL2_surj : Function.Surjective L2 := LinearMap.range_eq_top.mp
    ((LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank rfl).mp hL2_ker)
  obtain ⟨c, hc_eq⟩ := hL2_surj (y ({i₁, i₃} : Set (Fin 4)) - y ({i₀, i₂} : Set (Fin 4)))
  have hd_comb : y ({i₁, i₃} : Set (Fin 4)) - y ({i₀, i₂} : Set (Fin 4)) =
      c 0 • (x i₀ - q) + c 1 • (x i₁ - q) := hc_eq.symm
  -- Step 6: Flip signs of c 0 and c 1 by swapping (i₀ ↔ i₂) / (i₁ ↔ i₃) if negative
  have hflip0 : x i₀ - q = (-(1 - t) / t) • (x i₂ - q) := by
    apply smul_right_injective _ (ne_of_gt ht0)
    dsimp only
    have h1 : t • (x i₀ - q) = (-(1 - t)) • (x i₂ - q) := by dsimp [q]; module
    rw [h1, smul_smul]
    have : t * (-(1 - t) / t) = -(1 - t) := by field_simp [ne_of_gt ht0]
    rw [this]
  have hflip1 : x i₁ - q = (-(1 - u) / u) • (x i₃ - q) := by
    apply smul_right_injective _ (ne_of_gt hu0)
    dsimp only
    have h1 : u • (x i₁ - q) = (-(1 - u)) • (x i₃ - q) := by rw [hq_eq]; module
    rw [h1, smul_smul]
    have : u * (-(1 - u) / u) = -(1 - u) := by field_simp [ne_of_gt hu0]
    rw [this]
  have hpair_comm0 : ({i₂, i₀} : Set (Fin 4)) = {i₀, i₂} := Set.pair_comm i₂ i₀
  have hpair_comm1 : ({i₃, i₁} : Set (Fin 4)) = {i₁, i₃} := Set.pair_comm i₃ i₁
  rcases le_or_gt 0 (c 0) with hc0 | hc0 <;> rcases le_or_gt 0 (c 1) with hc1 | hc1
  · exact convex_quad_contradiction hC hxy h01.symm h21.symm h21 h23
      ht0 ht1 hu0 hu1 hc0 hc1 rfl hq_eq hd_comb
  · have hd' : y ({i₃, i₁} : Set (Fin 4)) - y ({i₀, i₂} : Set (Fin 4)) =
        c 0 • (x i₀ - q) + ((-c 1) * (1 - u) / u) • (x i₃ - q) := by
      rw [hpair_comm1, hd_comb, hflip1, smul_smul]
      congr 2; ring
    have hq' : q = (1 - u) • x i₃ + (1 - (1 - u)) • x i₁ := by rw [hq_eq]; module
    exact convex_quad_contradiction hC hxy h03.symm h23.symm h23 h21
      ht0 ht1 (by linarith) (by linarith) hc0
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hu0))
      rfl hq' hd'
  · have hd' : y ({i₁, i₃} : Set (Fin 4)) - y ({i₂, i₀} : Set (Fin 4)) =
        ((-c 0) * (1 - t) / t) • (x i₂ - q) + c 1 • (x i₁ - q) := by
      rw [hpair_comm0, hd_comb, hflip0, smul_smul]
      congr 2; ring
    have hq' : q = (1 - t) • x i₂ + (1 - (1 - t)) • x i₀ := by dsimp [q]; module
    exact convex_quad_contradiction hC hxy h21.symm h01.symm h01 h03
      (by linarith) (by linarith) hu0 hu1
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt ht0))
      hc1 hq' hq_eq hd'
  · have hd' : y ({i₃, i₁} : Set (Fin 4)) - y ({i₂, i₀} : Set (Fin 4)) =
        ((-c 0) * (1 - t) / t) • (x i₂ - q) + ((-c 1) * (1 - u) / u) • (x i₃ - q) := by
      rw [hpair_comm0, hpair_comm1, hd_comb, hflip0, hflip1, smul_smul, smul_smul]
      congr 1 <;> (congr 1; ring)
    have hq0' : q = (1 - t) • x i₂ + (1 - (1 - t)) • x i₀ := by dsimp [q]; module
    have hq1' : q = (1 - u) • x i₃ + (1 - (1 - u)) • x i₁ := by rw [hq_eq]; module
    exact convex_quad_contradiction hC hxy h23.symm h03.symm h03 h01
      (by linarith) (by linarith) (by linarith) (by linarith)
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt ht0))
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hu0))
      hq0' hq1' hd'

end VCDimConvexLib
