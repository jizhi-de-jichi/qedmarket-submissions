/-
Copyright (c) 2026 Yohann Bearzi. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
-/
module

public import Kourovka135c.Localize

/-!
# Signs at the two ends of the support
-/

@[expose] public section

open scoped commutatorElement
open Filter Topology Set

namespace K135c

def posL (f : E) : Prop := ∃ a, (∀ x, x ≤ a → f x = x) ∧ ∀ᶠ t in 𝓝[>] a, t < f t
def posR (f : E) : Prop := ∃ b, (∀ x, b ≤ x → f x = x) ∧ ∀ᶠ t in 𝓝[<] b, t < f t

theorem inv_fix {f : E} {x : ℝ} (h : f x = x) : f⁻¹ x = x := by
  calc f⁻¹ x = f⁻¹ (f x) := by rw [h]
    _ = x := by simp

theorem fix_of_inv {f : E} {x : ℝ} (h : f⁻¹ x = x) : f x = x := by
  calc f x = f (f⁻¹ x) := by rw [h]
    _ = x := by simp

theorem evGt {a b : ℝ} (h : a < b) : ∀ᶠ t in 𝓝[>] a, t < b := nhdsWithin_le_nhds (Iio_mem_nhds h)
theorem evLt {a b : ℝ} (h : a < b) : ∀ᶠ t in 𝓝[<] b, a < t := nhdsWithin_le_nhds (Ioi_mem_nhds h)

theorem posL.mul {f g : E} (hf : posL f) (hg : posL g) : posL (f * g) := by
  obtain ⟨a, ha, ha'⟩ := hf
  obtain ⟨b, hb, hb'⟩ := hg
  rcases lt_trichotomy a b with h | h | h
  · refine ⟨a, fun x hx => ?_, ?_⟩
    · rw [RelIso.mul_apply, hb x (hx.trans h.le), ha x hx]
    · filter_upwards [ha', evGt h] with t h1 h2
      rw [RelIso.mul_apply, hb t h2.le]; exact h1
  · subst h
    refine ⟨a, fun x hx => ?_, ?_⟩
    · rw [RelIso.mul_apply, hb x hx, ha x hx]
    · filter_upwards [ha', hb'] with t h1 h2
      rw [RelIso.mul_apply]
      exact h1.trans (f.strictMono h2)
  · refine ⟨b, fun x hx => ?_, ?_⟩
    · rw [RelIso.mul_apply, hb x hx, ha x (hx.trans h.le)]
    · have h3 := tendstoR g b
      rw [hb b le_rfl] at h3
      filter_upwards [hb', h3.eventually (evGt h)] with t h1 h2
      rw [RelIso.mul_apply, ha _ h2.le]; exact h1

theorem posR.mul {f g : E} (hf : posR f) (hg : posR g) : posR (f * g) := by
  obtain ⟨a, ha, ha'⟩ := hf
  obtain ⟨b, hb, hb'⟩ := hg
  rcases lt_trichotomy a b with h | h | h
  · refine ⟨b, fun x hx => ?_, ?_⟩
    · rw [RelIso.mul_apply, hb x hx, ha x (h.le.trans hx)]
    · have h3 := tendstoL g b
      rw [hb b le_rfl] at h3
      filter_upwards [hb', h3.eventually (evLt h)] with t h1 h2
      rw [RelIso.mul_apply, ha _ h2.le]; exact h1
  · subst h
    refine ⟨a, fun x hx => ?_, ?_⟩
    · rw [RelIso.mul_apply, hb x hx, ha x hx]
    · filter_upwards [ha', hb'] with t h1 h2
      rw [RelIso.mul_apply]
      exact h1.trans (f.strictMono h2)
  · refine ⟨a, fun x hx => ?_, ?_⟩
    · rw [RelIso.mul_apply, hb x (h.le.trans hx), ha x hx]
    · filter_upwards [ha', evLt h] with t h1 h2
      rw [RelIso.mul_apply, hb t h2.le]; exact h1

theorem posL.conj {f : E} (hf : posL f) (g : E) : posL (g * f * g⁻¹) := by
  obtain ⟨a, ha, ha'⟩ := hf
  refine ⟨g a, fun x hx => ?_, ?_⟩
  · have : g⁻¹ x ≤ a := by simpa using g⁻¹.monotone hx
    simp only [RelIso.mul_apply]
    rw [ha _ this]; simp
  · have h := tendstoR g⁻¹ (g a)
    rw [RelIso.inv_apply_self] at h
    filter_upwards [h.eventually ha'] with t ht
    have := g.strictMono ht
    simpa [RelIso.mul_apply] using this

theorem posR.conj {f : E} (hf : posR f) (g : E) : posR (g * f * g⁻¹) := by
  obtain ⟨a, ha, ha'⟩ := hf
  refine ⟨g a, fun x hx => ?_, ?_⟩
  · have : a ≤ g⁻¹ x := by simpa using g⁻¹.monotone hx
    simp only [RelIso.mul_apply]
    rw [ha _ this]; simp
  · have h := tendstoL g⁻¹ (g a)
    rw [RelIso.inv_apply_self] at h
    filter_upwards [h.eventually ha'] with t ht
    have := g.strictMono ht
    simpa [RelIso.mul_apply] using this

theorem posL.not_inv {f : E} (hf : posL f) : ¬ posL f⁻¹ := by
  rintro ⟨b, hb, hb'⟩
  obtain ⟨a, ha, ha'⟩ := hf
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨t, h1, h2⟩ := (ha'.and (evGt h)).exists
    have := fix_of_inv (hb t h2.le)
    linarith
  · subst h
    obtain ⟨t, h1, h2⟩ := (ha'.and hb').exists
    have := f.strictMono h2
    rw [RelIso.apply_inv_self] at this
    linarith
  · obtain ⟨t, h1, h2⟩ := (hb'.and (evGt h)).exists
    have := inv_fix (ha t h2.le)
    linarith

theorem posR.not_inv {f : E} (hf : posR f) : ¬ posR f⁻¹ := by
  rintro ⟨b, hb, hb'⟩
  obtain ⟨a, ha, ha'⟩ := hf
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨t, h1, h2⟩ := (hb'.and (evLt h)).exists
    have := inv_fix (ha t h2.le)
    linarith
  · subst h
    obtain ⟨t, h1, h2⟩ := (ha'.and hb').exists
    have := f.strictMono h2
    rw [RelIso.apply_inv_self] at this
    linarith
  · obtain ⟨t, h1, h2⟩ := (ha'.and (evLt h)).exists
    have := fix_of_inv (hb t h2.le)
    linarith

theorem exists_moved {f : E} (hf : f ≠ 1) : ∃ x, f x ≠ x := by
  by_contra h
  push Not at h
  exact hf (RelIso.ext h)

theorem posL_or {f : E} (hf : f ∈ G0) (h1 : f ≠ 1) : posL f ∨ posL f⁻¹ := by
  obtain ⟨hPL, p, q, hs⟩ := hf
  set S := {x | f x ≠ x} with hS
  have hne : S.Nonempty := exists_moved h1
  have hbdd : BddBelow S := ⟨p, fun x hx => by
    by_contra h
    exact hx (hs x (Or.inl (not_le.mp h).le))⟩
  set a := sInf S with ha
  have hlt : ∀ x, x < a → f x = x := fun x hx => by
    by_contra h
    exact absurd (csInf_le hbdd h) (not_le.mpr hx)
  have hfa : f a = a := by
    apply le_antisymm
    · by_contra h
      push Not at h
      -- f⁻¹ a < a, but then f (f⁻¹ a) = f⁻¹ a
      have h2 : f⁻¹ a < a := by
        have := f⁻¹.strictMono h
        rwa [RelIso.inv_apply_self] at this
      have h3 := hlt _ h2
      rw [RelIso.apply_inv_self] at h3
      exact absurd h3 h2.ne'
    · by_contra h
      push Not at h
      have h2 := hlt _ h
      exact absurd (f.injective h2) h.ne
  have hle : ∀ x, x ≤ a → f x = x := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · exact hlt x h
    · rw [h, hfa]
  obtain ⟨⟨k, hk⟩, -⟩ := hPL a
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · right
    refine ⟨a, fun x hx => inv_fix (hle x hx), ?_⟩
    filter_upwards [hk, self_mem_nhdsWithin] with t ht hat
    have hat' : a < t := hat
    have h2 : (2 : ℝ) ^ k < 1 := zpow_lt_one_of_neg₀ (by norm_num) hk0
    have h3 : f t < t := by
      rw [ht, hfa]
      nlinarith
    have := f⁻¹.strictMono h3
    rwa [RelIso.inv_apply_self] at this
  · exfalso
    rw [hk0] at hk
    have h2 : ∀ᶠ t in 𝓝[>] a, f t = t := by
      filter_upwards [hk] with t ht
      rw [ht, hfa]; simp
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp h2
    have hau : a < u := hu
    have : u ≤ a := by
      apply le_csInf hne
      intro x hx
      by_contra hxu
      push Not at hxu
      rcases le_or_gt x a with h | h
      · exact hx (hle x h)
      · exact hx (hsub ⟨h, hxu⟩)
    linarith
  · left
    refine ⟨a, hle, ?_⟩
    filter_upwards [hk, self_mem_nhdsWithin] with t ht hat
    have hat' : a < t := hat
    have h2 : 1 < (2 : ℝ) ^ k := one_lt_zpow₀ (by norm_num) hk0
    rw [ht, hfa]
    nlinarith

theorem posR_or {f : E} (hf : f ∈ G0) (h1 : f ≠ 1) : posR f ∨ posR f⁻¹ := by
  obtain ⟨hPL, p, q, hs⟩ := hf
  set S := {x | f x ≠ x} with hS
  have hne : S.Nonempty := exists_moved h1
  have hbdd : BddAbove S := ⟨q, fun x hx => by
    by_contra h
    exact hx (hs x (Or.inr (not_le.mp h).le))⟩
  set a := sSup S with ha
  have hlt : ∀ x, a < x → f x = x := fun x hx => by
    by_contra h
    exact absurd (le_csSup hbdd h) (not_le.mpr hx)
  have hfa : f a = a := by
    apply le_antisymm
    · by_contra h
      push Not at h
      have h2 := hlt _ h
      exact absurd (f.injective h2) h.ne'
    · by_contra h
      push Not at h
      have h2 : a < f⁻¹ a := by
        have := f⁻¹.strictMono h
        rwa [RelIso.inv_apply_self] at this
      have h3 := hlt _ h2
      rw [RelIso.apply_inv_self] at h3
      exact absurd h3 h2.ne
  have hle : ∀ x, a ≤ x → f x = x := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · exact hlt x h
    · rw [← h, hfa]
  obtain ⟨-, ⟨k, hk⟩⟩ := hPL a
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · left
    refine ⟨a, hle, ?_⟩
    filter_upwards [hk, self_mem_nhdsWithin] with t ht hat
    have hat' : t < a := hat
    have h2 : (2 : ℝ) ^ k < 1 := zpow_lt_one_of_neg₀ (by norm_num) hk0
    rw [ht, hfa]
    nlinarith
  · exfalso
    rw [hk0] at hk
    have h2 : ∀ᶠ t in 𝓝[<] a, f t = t := by
      filter_upwards [hk] with t ht
      rw [ht, hfa]; simp
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp h2
    have hau : u < a := hu
    have : a ≤ u := by
      apply csSup_le hne
      intro x hx
      by_contra hxu
      push Not at hxu
      rcases le_or_gt a x with h | h
      · exact hx (hle x h)
      · exact hx (hsub ⟨hxu, h⟩)
    linarith
  · right
    refine ⟨a, fun x hx => inv_fix (hle x hx), ?_⟩
    filter_upwards [hk, self_mem_nhdsWithin] with t ht hat
    have hat' : t < a := hat
    have h2 : 1 < (2 : ℝ) ^ k := one_lt_zpow₀ (by norm_num) hk0
    have h3 : f t < t := by
      rw [ht, hfa]
      nlinarith
    have := f⁻¹.strictMono h3
    rwa [RelIso.inv_apply_self] at this

end K135c
