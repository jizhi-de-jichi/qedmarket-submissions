/-
Copyright (c) 2026 Yohann Bearzi. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.

Adapted to use the pinned theorem and predicate namespace. See NOTICE.
-/
module

public import Kourovka135c.MainCone

/-!
# Simplicity, the linear orders, and pro-orderability
-/

@[expose] public section

open scoped commutatorElement
open Filter Topology Set

namespace K135c

theorem comm_mul_comm {a A b B : E} (h2 : Commute a B) (h3 : Commute b A)
    (h5 : Commute A B) : ⁅a * A, b * B⁆ = ⁅a, b⁆ := by
  simp only [commutatorElement_def, mul_inv_rev]
  -- a A b B A⁻¹ a⁻¹ B⁻¹ b⁻¹
  calc a * A * (b * B) * (A⁻¹ * a⁻¹) * (B⁻¹ * b⁻¹)
      = a * (A * b) * B * A⁻¹ * (a⁻¹ * B⁻¹) * b⁻¹ := by simp only [mul_assoc]
    _ = a * (b * A) * B * A⁻¹ * (B⁻¹ * a⁻¹) * b⁻¹ := by
        rw [h3.eq, (h2.inv_left.inv_right).eq]
    _ = a * b * (A * B) * A⁻¹ * B⁻¹ * a⁻¹ * b⁻¹ := by simp only [mul_assoc]
    _ = a * b * (B * A) * A⁻¹ * B⁻¹ * a⁻¹ * b⁻¹ := by rw [h5.eq]
    _ = a * b * a⁻¹ * b⁻¹ := by simp [mul_assoc]

/-- Higman's trick: a subgroup normalised by `G` and containing a nontrivial element contains `G` -/
theorem higman {N : Subgroup E} (hN : ∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) {n : E} (hn : n ∈ N)
    (hnG : n ∈ G) (hn1 : n ≠ 1) : G ≤ N := by
  -- a moved point, moved up after possibly inverting n
  obtain ⟨n, hn, hnG, x0, hx0⟩ : ∃ n ∈ N, n ∈ G ∧ ∃ x0, x0 < n x0 := by
    obtain ⟨x, hx⟩ := exists_moved hn1
    rcases lt_or_gt_of_ne hx with h | h
    · refine ⟨n⁻¹, N.inv_mem hn, G.inv_mem hnG, x, ?_⟩
      have := n⁻¹.strictMono h
      rwa [RelIso.inv_apply_self] at this
    · exact ⟨n, hn, hnG, x, h⟩
  set x1 := (x0 + n x0) / 2 with hx1
  have h01 : x0 < x1 := by rw [hx1]; linarith
  have h1n : x1 < n x0 := by rw [hx1]; linarith
  -- commutators of elements supported in [x0,x1]
  have step : ∀ a ∈ Γ x0 x1, ∀ b ∈ Γ x0 x1, ⁅a, b⁆ ∈ N := by
    intro a ha b hb
    obtain ⟨M, hM1, hM0, hM⟩ := exists_bound (G_le hnG) (max |x0| |x1|)
    have hx0M : -M ≤ x0 := by
      have : |x0| ≤ M := (le_max_left _ _).trans hM1
      linarith [neg_abs_le x0]
    have hx1M : x1 ≤ M := by
      have : |x1| ≤ M := (le_max_right _ _).trans hM1
      linarith [le_abs_self x1]
    have hnx1 : n x1 ≤ M := by
      calc n x1 ≤ n M := n.monotone hx1M
        _ = M := hM.2.right
    obtain ⟨s, hs, es⟩ := push (a := -M - 1) (c := -M) (d := M + 1) (b := M + 2) (by linarith)
      (by linarith) (by linarith) (by linarith)
    have hsM : M + 1 < s M := by rw [← es]; exact s.strictMono (by linarith)
    obtain ⟨s', hs', es'⟩ := push (a := -M - 1) (c := -M) (d := s M + 1) (b := s M + 2)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have haM : Supp a (-M) M := ha.2.mono hx0M hx1M
    have hbM : Supp b (-M) M := hb.2.mono hx0M hx1M
    obtain ⟨A, hA⟩ : ∃ A, A = s * a⁻¹ * s⁻¹ := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = s' * b⁻¹ * s'⁻¹ := ⟨_, rfl⟩
    have sA : Supp A (M + 1) (s M) := by
      have := haM.inv.conj s; rwa [es, ← hA] at this
    have sB : Supp B (s M + 1) (s' M) := by
      have := hbM.inv.conj s'; rwa [es', ← hB] at this
    have ea : ⁅a, s⁆ = a * A := by rw [hA]; simp [commutatorElement_def, mul_assoc]
    have eb : ⁅b, s'⁆ = b * B := by rw [hB]; simp [commutatorElement_def, mul_assoc]
    have aG : a * A ∈ G := by
      rw [← ea]; exact Subgroup.commutator_mem_commutator (Γ_le _ _ ha) (Γ_le _ _ hs)
    have bG : b * B ∈ G := by
      rw [← eb]; exact Subgroup.commutator_mem_commutator (Γ_le _ _ hb) (Γ_le _ _ hs')
    -- [a A, n] = a a'
    obtain ⟨a', ha'⟩ : ∃ a', a' = n * a⁻¹ * n⁻¹ := ⟨_, rfl⟩
    have sa' : Supp a' (n x0) (n x1) := by
      have := ha.2.inv.conj n; rwa [← ha'] at this
    have cAn : Commute n A := commute_of_supp hM.2 sA (by linarith)
    have e1 : ⁅a * A, n⁆ = a * a' := by
      calc ⁅a * A, n⁆ = a * (A * n) * A⁻¹ * a⁻¹ * n⁻¹ := by
            simp only [commutatorElement_def, mul_inv_rev, mul_assoc]
        _ = a * (n * A) * A⁻¹ * a⁻¹ * n⁻¹ := by rw [cAn.eq]
        _ = a * a' := by rw [ha']; simp [mul_assoc]
    have c2 : Commute a B := commute_of_supp haM sB (by linarith)
    have c3 : Commute b a' := commute_of_supp hb.2 sa' h1n.le
    have c5 : Commute a' B := commute_of_supp sa' sB (by linarith)
    have e2 : ⁅⁅a * A, n⁆, b * B⁆ = ⁅a, b⁆ := by rw [e1]; exact comm_mul_comm c2 c3 c5
    have i1 : ⁅a * A, n⁆ ∈ N := by
      rw [commutatorElement_def]
      exact N.mul_mem (hN _ aG _ hn) (N.inv_mem hn)
    rw [← e2, commutatorElement_def]
    have : ⁅a * A, n⁆ * (b * B) * ⁅a * A, n⁆⁻¹ * (b * B)⁻¹
        = ⁅a * A, n⁆ * ((b * B) * ⁅a * A, n⁆⁻¹ * (b * B)⁻¹) := by simp only [mul_assoc]
    rw [this]
    exact N.mul_mem i1 (hN _ bG _ (N.inv_mem i1))
  -- all commutators
  rw [G, Subgroup.commutator_le]
  intro a ha b hb
  obtain ⟨M1, -, -, hM1⟩ := exists_bound ha 0
  obtain ⟨M, hM1M, hM0, hM⟩ := exists_bound hb M1
  have haM : Supp a (-M) M := hM1.2.mono (by linarith) hM1M
  obtain ⟨σ0, hσ0, e1, e2⟩ := interp2 (a := -M) (b := M) (a' := x0) (b' := x1) (by linarith) h01
  obtain ⟨σ, hσ, e⟩ := lift hσ0 M
  have ca : σ * a * σ⁻¹ = σ0 * a * σ0⁻¹ := conj_congr (by linarith) haM e
  have cb : σ * b * σ⁻¹ = σ0 * b * σ0⁻¹ := conj_congr (by linarith) hM.2 e
  have ma : σ0 * a * σ0⁻¹ ∈ Γ x0 x1 := by
    refine ⟨(hσ0.1.mul ha.1).mul hσ0.1.inv, ?_⟩
    have := haM.conj σ0
    rwa [e1, e2] at this
  have mb : σ0 * b * σ0⁻¹ ∈ Γ x0 x1 := by
    refine ⟨(hσ0.1.mul hb.1).mul hσ0.1.inv, ?_⟩
    have := hM.2.conj σ0
    rwa [e1, e2] at this
  have h1 := step _ ma _ mb
  rw [← ca, ← cb] at h1
  have h2 := hN _ (G.inv_mem hσ) _ h1
  have h3 : σ⁻¹ * ⁅σ * a * σ⁻¹, σ * b * σ⁻¹⁆ * σ⁻¹⁻¹ = ⁅a, b⁆ := by
    simp [commutatorElement_def, mul_assoc]
  rwa [h3] at h2

theorem G_nontrivial : ∃ x ∈ G, x ≠ 1 := by
  obtain ⟨a, ha, ea⟩ := push (a := 0) (c := 1) (d := 2) (b := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨b, hb, eb⟩ := push (a := 1) (c := 2) (d := 3) (b := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator (Γ_le _ _ ha) (Γ_le _ _ hb), ?_⟩
  intro h
  rw [commutatorElement_eq_one_iff_mul_comm] at h
  have h1 : (a * b) 1 = (b * a) 1 := by rw [h]
  rw [RelIso.mul_apply, RelIso.mul_apply, hb.2 1 (Or.inl le_rfl), ea, eb] at h1
  norm_num at h1

instance : IsSimpleGroup G where
  exists_pair_ne := by
    obtain ⟨x, hx, h⟩ := G_nontrivial
    exact ⟨⟨x, hx⟩, 1, fun e => h (congrArg Subtype.val e)⟩
  eq_bot_or_eq_top_of_normal := by
    intro N hN
    by_cases hbot : N = ⊥
    · exact Or.inl hbot
    right
    obtain ⟨m, hm⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
    obtain ⟨n, hn, hn1⟩ : ∃ n : G, n ∈ N ∧ n ≠ 1 := ⟨m.1, m.2, fun h => hm (Subtype.ext h)⟩
    have h1 : G ≤ N.map G.subtype := by
      refine higman (N := N.map G.subtype) ?_ (Subgroup.mem_map_of_mem _ hn) n.2 ?_
      · rintro g hg _ ⟨x, hx, rfl⟩
        exact ⟨⟨g, hg⟩ * x * ⟨g, hg⟩⁻¹, hN.conj_mem x hx ⟨g, hg⟩, rfl⟩
      · intro h
        exact hn1 (Subtype.ext h)
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    obtain ⟨y, hy, e⟩ := h1 hx
    have : y = ⟨x, hx⟩ := Subtype.ext e
    rwa [← this]

/-! ### the statement -/

open Kourovka.Kourovka1_35c

/-- a conjugation invariant cone with the trichotomy property gives a bi-invariant linear order -/
theorem linear_of_cone {H : Type*} [Group H] (C : H → Prop) (hmul : ∀ x y, C x → C y → C (x * y))
    (hconj : ∀ g x, C x → C (g * x * g⁻¹)) (hnot : ∀ x, C x → ¬ C x⁻¹)
    (hor : ∀ x, x ≠ 1 → C x ∨ C x⁻¹) :
    ∃ s : H → H → Prop, IsLinearOrder H s ∧ IsBiInvariant H s ∧
      ∀ x y, s x y ↔ (x = y ∨ C (x⁻¹ * y)) := by
  refine ⟨fun x y => x = y ∨ C (x⁻¹ * y), ?_, ?_, fun x y => Iff.rfl⟩
  · exact
      { refl := fun a => Or.inl rfl
        trans := by
          rintro a b c (rfl | h1) (rfl | h2)
          · exact Or.inl rfl
          · exact Or.inr h2
          · exact Or.inr h1
          · right
            have := hmul _ _ h1 h2
            have e : a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c := by group
            rwa [e] at this
        antisymm := by
          rintro a b (h1 | h1) (h2 | h2)
          · exact h1
          · exact h1
          · exact h2.symm
          · exfalso
            have e : (a⁻¹ * b)⁻¹ = b⁻¹ * a := by group
            exact hnot _ h1 (e ▸ h2)
        total := by
          intro a b
          by_cases h : a = b
          · exact Or.inl (Or.inl h)
          · have hne : a⁻¹ * b ≠ 1 := fun e => h (inv_mul_eq_one.mp e)
            rcases hor _ hne with h1 | h1
            · exact Or.inl (Or.inr h1)
            · have e : (a⁻¹ * b)⁻¹ = b⁻¹ * a := by group
              rw [e] at h1
              exact Or.inr (Or.inr h1) }
  · constructor
    · rintro g a b (rfl | h)
      · exact Or.inl rfl
      · right
        have e : (g * a)⁻¹ * (g * b) = a⁻¹ * b := by group
        rwa [e]
    · rintro g a b (rfl | h)
      · exact Or.inl rfl
      · right
        have := hconj g⁻¹ _ h
        have e : g⁻¹ * (a⁻¹ * b) * g⁻¹⁻¹ = (a * g)⁻¹ * (b * g) := by group
        rwa [e] at this

theorem G_proOrderable : ProOrderable G := by
  intro r hr hinv
  have hrefl : ∀ a, r a a := hr.refl
  have htrans : ∀ a b c, r a b → r b c → r a c := hr.trans
  have hanti : ∀ a b, r a b → r b a → a = b := hr.antisymm
  set Q : Set E := {q | ∃ h : q ∈ G, r 1 ⟨q, h⟩ ∧ q ≠ 1} with hQ
  have hGQ : ∀ q ∈ Q, q ∈ G := fun q ⟨h, _⟩ => h
  have h1 : (1 : E) ∉ Q := fun ⟨_, _, h⟩ => h rfl
  have hmul : ∀ x ∈ Q, ∀ y ∈ Q, x * y ∈ Q := by
    rintro x ⟨hx, rx, nx⟩ y ⟨hy, ry, ny⟩
    have e1 : r ⟨x, hx⟩ (⟨x, hx⟩ * ⟨y, hy⟩) := by
      have := hinv.1 ⟨x, hx⟩ _ _ ry
      rwa [mul_one] at this
    refine ⟨G.mul_mem hx hy, htrans _ _ _ rx e1, ?_⟩
    intro h
    have e2 : (⟨x, hx⟩ : G) * ⟨y, hy⟩ = 1 := Subtype.ext h
    rw [e2] at e1
    have := hanti _ _ rx e1
    exact nx (congrArg Subtype.val this).symm
  have hconj : ∀ g ∈ G, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q := by
    rintro g hg x ⟨hx, rx, nx⟩
    refine ⟨G.mul_mem (G.mul_mem hg hx) (G.inv_mem hg), ?_, ?_⟩
    · have e1 := hinv.2 (⟨g, hg⟩⁻¹) _ _ (hinv.1 ⟨g, hg⟩ _ _ rx)
      have e2 : (⟨g, hg⟩ : G) * 1 * ⟨g, hg⟩⁻¹ = 1 := by group
      rw [e2] at e1
      exact e1
    · intro h
      apply nx
      have : x = g⁻¹ * (g * x * g⁻¹) * g := by group
      rw [this, h]; group
  -- reduce to a cone containing Q
  have reduce : ∀ C : E → Prop, (∀ x y, C x → C y → C (x * y)) → (∀ g x, C x → C (g * x * g⁻¹)) →
      (∀ x, C x → ¬ C x⁻¹) → (∀ x ∈ G, x ≠ 1 → C x ∨ C x⁻¹) → (∀ q ∈ Q, C q) →
      ∃ s : G → G → Prop, IsLinearOrder G s ∧ IsBiInvariant G s ∧ ∀ x y, r x y → s x y := by
    intro C c1 c2 c3 c4 c5
    obtain ⟨s, hs, hs', hs''⟩ := linear_of_cone (H := G) (fun x => C x.1) (fun x y => c1 _ _)
      (fun g x => c2 _ _) (fun x => c3 _) (fun x hx => c4 _ x.2 fun h => hx (Subtype.ext h))
    refine ⟨s, hs, hs', fun x y hxy => ?_⟩
    rw [hs'']
    by_cases h : x = y
    · exact Or.inl h
    · right
      refine c5 _ ⟨(x⁻¹ * y).2, ?_, ?_⟩
      · have := hinv.1 x⁻¹ _ _ hxy
        rwa [inv_mul_cancel] at this
      · intro e
        have : x⁻¹ * y = 1 := Subtype.ext e
        exact h (inv_mul_eq_one.mp this)
  rcases main_cone hGQ h1 hmul hconj with h | h | h | h
  · exact reduce posL (fun _ _ => posL.mul) (fun g _ hx => hx.conj g) (fun _ => posL.not_inv)
      (fun x hx hn => posL_or (G_le hx) hn) h
  · refine reduce (fun x => posL x⁻¹) ?_ ?_ ?_ ?_ h
    · intro x y hx hy
      rw [mul_inv_rev]; exact hy.mul hx
    · intro g x hx
      have := hx.conj g
      have e : (g * x * g⁻¹)⁻¹ = g * x⁻¹ * g⁻¹ := by group
      rwa [e]
    · intro x hx; exact hx.not_inv
    · intro x hx hn
      have := (posL_or (G_le hx) hn).symm
      rwa [inv_inv]
  · exact reduce posR (fun _ _ => posR.mul) (fun g _ hx => hx.conj g) (fun _ => posR.not_inv)
      (fun x hx hn => posR_or (G_le hx) hn) h
  · refine reduce (fun x => posR x⁻¹) ?_ ?_ ?_ ?_ h
    · intro x y hx hy
      rw [mul_inv_rev]; exact hy.mul hx
    · intro g x hx
      have := hx.conj g
      have e : (g * x * g⁻¹)⁻¹ = g * x⁻¹ * g⁻¹ := by group
      rwa [e]
    · intro x hx; exact hx.not_inv
    · intro x hx hn
      have := (posR_or (G_le hx) hn).symm
      rwa [inv_inv]

end K135c
