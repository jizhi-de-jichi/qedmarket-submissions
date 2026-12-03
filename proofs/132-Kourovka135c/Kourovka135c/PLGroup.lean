/-
Copyright (c) 2026 Yohann Bearzi. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
-/
module

public import Kourovka135c.KeyLemma

/-!
# Supports, one-sided slopes, and the group `G0`
-/

@[expose] public section

open scoped commutatorElement
open Filter Topology Set

namespace K135c

abbrev E := ℝ ≃o ℝ

/-- `f` is supported in `[a,b]`. -/
def Supp (f : E) (a b : ℝ) : Prop := ∀ x, x ≤ a ∨ b ≤ x → f x = x

theorem Supp.one (a b : ℝ) : Supp 1 a b := fun _ _ => rfl

theorem Supp.mul {f g : E} {a b : ℝ} (hf : Supp f a b) (hg : Supp g a b) : Supp (f * g) a b := by
  intro x hx
  rw [RelIso.mul_apply, hg x hx, hf x hx]

theorem Supp.inv {f : E} {a b : ℝ} (hf : Supp f a b) : Supp f⁻¹ a b := by
  intro x hx
  have h := hf x hx
  calc f⁻¹ x = f⁻¹ (f x) := by rw [h]
    _ = x := by simp

theorem Supp.mono {f : E} {a b a' b' : ℝ} (hf : Supp f a b) (ha : a' ≤ a) (hb : b ≤ b') :
    Supp f a' b' := by
  intro x hx
  rcases hx with h | h
  · exact hf x (Or.inl (h.trans ha))
  · exact hf x (Or.inr (hb.trans h))

theorem Supp.left {f : E} {a b : ℝ} (hf : Supp f a b) : f a = a := hf a (Or.inl le_rfl)
theorem Supp.right {f : E} {a b : ℝ} (hf : Supp f a b) : f b = b := hf b (Or.inr le_rfl)

theorem Supp.conj {f : E} {a b : ℝ} (hf : Supp f a b) (g : E) :
    Supp (g * f * g⁻¹) (g a) (g b) := by
  intro x hx
  have h1 : g⁻¹ x ≤ a ∨ b ≤ g⁻¹ x := by
    rcases hx with h | h
    · left
      have := g⁻¹.monotone h
      simpa using this
    · right
      have := g⁻¹.monotone h
      simpa using this
  simp only [RelIso.mul_apply]
  rw [hf _ h1]
  simp

/-- elements with disjoint supports commute -/
theorem commute_of_supp {f g : E} {a b c d : ℝ} (hf : Supp f a b) (hg : Supp g c d) (h : b ≤ c) :
    Commute f g := by
  apply RelIso.ext
  intro x
  simp only [RelIso.mul_apply]
  rcases le_total x b with hx | hx
  · have h1 : g x = x := hg x (Or.inl (hx.trans h))
    have h2 : f x ≤ c := by
      calc f x ≤ f b := f.monotone hx
        _ = b := hf.right
        _ ≤ c := h
    rw [h1, hg _ (Or.inl h2)]
  · have h1 : f x = x := hf x (Or.inr hx)
    rw [h1]
    rcases le_total x c with hc | hc
    · rw [hg x (Or.inl hc), h1]
    · have h2 : b ≤ g x := by
        calc b ≤ c := h
          _ = g c := hg.left.symm
          _ ≤ g x := g.monotone hc
      rw [hf _ (Or.inr h2)]

/-- if `g'` agrees with `g` on a support interval of `q` then they conjugate `q` in the same way -/
theorem conj_congr {q g g' : E} {c d : ℝ} (hcd : c ≤ d) (hq : Supp q c d)
    (h : ∀ x, c ≤ x → x ≤ d → g' x = g x) : g' * q * g'⁻¹ = g * q * g⁻¹ := by
  obtain ⟨w, hwdef⟩ : ∃ w : E, w = g⁻¹ * g' := ⟨_, rfl⟩
  have hw : ∀ x, c ≤ x → x ≤ d → w x = x := by
    intro x h1 h2
    rw [hwdef, RelIso.mul_apply, h x h1 h2]; simp
  have hc : Commute w q := by
    apply RelIso.ext
    intro x
    rw [RelIso.mul_apply, RelIso.mul_apply]
    rcases lt_or_ge x c with h1 | h1
    · rw [hq x (Or.inl h1.le)]
      have h2 : w x ≤ c := by
        calc w x ≤ w c := w.monotone h1.le
          _ = c := hw c le_rfl hcd
      rw [hq _ (Or.inl h2)]
    · rcases lt_or_ge d x with h2 | h2
      · rw [hq x (Or.inr h2.le)]
        have h3 : d ≤ w x := by
          calc d = w d := (hw d hcd le_rfl).symm
            _ ≤ w x := w.monotone h2.le
        rw [hq _ (Or.inr h3)]
      · have h3 : c ≤ q x := by
          calc c = q c := hq.left.symm
            _ ≤ q x := q.monotone h1
        have h4 : q x ≤ d := by
          calc q x ≤ q d := q.monotone h2
            _ = d := hq.right
        rw [hw _ h3 h4, hw x h1 h2]
  have hg' : g' = g * w := by rw [hwdef]; simp
  rw [hg']
  calc g * w * q * (g * w)⁻¹ = g * (w * q) * w⁻¹ * g⁻¹ := by group
    _ = g * (q * w) * w⁻¹ * g⁻¹ := by rw [hc.eq]
    _ = g * q * g⁻¹ := by group

/-! ### one-sided slopes -/

def slopeR (f : E) (x : ℝ) (k : ℤ) : Prop := ∀ᶠ t in 𝓝[>] x, f t = f x + (2 : ℝ) ^ k * (t - x)
def slopeL (f : E) (x : ℝ) (k : ℤ) : Prop := ∀ᶠ t in 𝓝[<] x, f t = f x + (2 : ℝ) ^ k * (t - x)

theorem tendstoR (g : E) (x : ℝ) : Tendsto g (𝓝[>] x) (𝓝[>] (g x)) :=
  g.continuous.continuousWithinAt.tendsto_nhdsWithin fun _ ht => g.strictMono ht

theorem tendstoL (g : E) (x : ℝ) : Tendsto g (𝓝[<] x) (𝓝[<] (g x)) :=
  g.continuous.continuousWithinAt.tendsto_nhdsWithin fun _ ht => g.strictMono ht

theorem slopeR.mul {f g : E} {x : ℝ} {j k : ℤ} (hg : slopeR g x j) (hf : slopeR f (g x) k) :
    slopeR (f * g) x (k + j) := by
  filter_upwards [hg, (tendstoR g x).eventually hf] with t h1 h2
  rw [RelIso.mul_apply, RelIso.mul_apply, h2, h1, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

theorem slopeL.mul {f g : E} {x : ℝ} {j k : ℤ} (hg : slopeL g x j) (hf : slopeL f (g x) k) :
    slopeL (f * g) x (k + j) := by
  filter_upwards [hg, (tendstoL g x).eventually hf] with t h1 h2
  rw [RelIso.mul_apply, RelIso.mul_apply, h2, h1, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

theorem slopeR.inv {f : E} {x : ℝ} {k : ℤ} (hf : slopeR f x k) : slopeR f⁻¹ (f x) (-k) := by
  have h := tendstoR f⁻¹ (f x)
  rw [RelIso.inv_apply_self] at h
  filter_upwards [h.eventually hf] with t ht
  rw [RelIso.apply_inv_self] at ht
  have h3 : t - f x = (2 : ℝ) ^ k * (f⁻¹ t - x) := by linarith
  have : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [RelIso.inv_apply_self, h3, zpow_neg, ← mul_assoc, inv_mul_cancel₀ this]
  ring

theorem slopeL.inv {f : E} {x : ℝ} {k : ℤ} (hf : slopeL f x k) : slopeL f⁻¹ (f x) (-k) := by
  have h := tendstoL f⁻¹ (f x)
  rw [RelIso.inv_apply_self] at h
  filter_upwards [h.eventually hf] with t ht
  rw [RelIso.apply_inv_self] at ht
  have h3 : t - f x = (2 : ℝ) ^ k * (f⁻¹ t - x) := by linarith
  have : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [RelIso.inv_apply_self, h3, zpow_neg, ← mul_assoc, inv_mul_cancel₀ this]
  ring

theorem slopeR.one (x : ℝ) : slopeR 1 x 0 := by
  filter_upwards with t
  simp
theorem slopeL.one (x : ℝ) : slopeL 1 x 0 := by
  filter_upwards with t
  simp

/-- locally piecewise linear with slopes powers of two -/
def PL (f : E) : Prop := ∀ x, (∃ k, slopeR f x k) ∧ (∃ k, slopeL f x k)

theorem PL.mul {f g : E} (hf : PL f) (hg : PL g) : PL (f * g) := by
  intro x
  obtain ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ := hg x
  obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := hf (g x)
  exact ⟨⟨_, hj.mul hk⟩, ⟨_, hj'.mul hk'⟩⟩

theorem PL.inv {f : E} (hf : PL f) : PL f⁻¹ := by
  intro x
  obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := hf (f⁻¹ x)
  have h1 := hk.inv
  have h2 := hk'.inv
  rw [RelIso.apply_inv_self] at h1 h2
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

theorem PL.one : PL 1 := fun x => ⟨⟨0, slopeR.one x⟩, ⟨0, slopeL.one x⟩⟩

/-- the elements of `PL` supported in `[a,b]` -/
def Γ (a b : ℝ) : Subgroup E where
  carrier := {f | PL f ∧ Supp f a b}
  mul_mem' := fun hf hg => ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩
  one_mem' := ⟨PL.one, Supp.one a b⟩
  inv_mem' := fun hf => ⟨hf.1.inv, hf.2.inv⟩

theorem mem_Γ {f : E} {a b : ℝ} : f ∈ Γ a b ↔ PL f ∧ Supp f a b := Iff.rfl

/-- the compactly supported elements of `PL` -/
def G0 : Subgroup E where
  carrier := {f | PL f ∧ ∃ a b, Supp f a b}
  mul_mem' := by
    rintro f g ⟨hf, a, b, hab⟩ ⟨hg, c, d, hcd⟩
    exact ⟨hf.mul hg, min a c, max b d,
      (hab.mono (min_le_left _ _) (le_max_left _ _)).mul
        (hcd.mono (min_le_right _ _) (le_max_right _ _))⟩
  one_mem' := ⟨PL.one, 0, 0, Supp.one 0 0⟩
  inv_mem' := by
    rintro f ⟨hf, a, b, hab⟩
    exact ⟨hf.inv, a, b, hab.inv⟩

theorem mem_G0 {f : E} : f ∈ G0 ↔ PL f ∧ ∃ a b, Supp f a b := Iff.rfl

theorem Γ_le (a b : ℝ) : Γ a b ≤ G0 := fun _ hf => ⟨hf.1, a, b, hf.2⟩

theorem exists_bound {f : E} (hf : f ∈ G0) (M0 : ℝ) : ∃ M, M0 ≤ M ∧ 0 < M ∧ f ∈ Γ (-M) M := by
  obtain ⟨h, a, b, hab⟩ := hf
  refine ⟨max (max |a| |b|) (max M0 1), (le_max_left _ _).trans (le_max_right _ _),
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _)), h, hab.mono ?_ ?_⟩
  · have : |a| ≤ max (max |a| |b|) (max M0 1) := (le_max_left _ _).trans (le_max_left _ _)
    linarith [neg_abs_le a]
  · have : |b| ≤ max (max |a| |b|) (max M0 1) := (le_max_right _ _).trans (le_max_left _ _)
    linarith [le_abs_self b]

end K135c
