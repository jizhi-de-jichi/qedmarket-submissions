/-
Copyright (c) 2026 Yohann Bearzi. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
-/
module

public import Kourovka135c.PLGroup

/-!
# Kinks, pushes, interpolation, localisation, and the group `G`
-/

@[expose] public section

open scoped commutatorElement
open Filter Topology Set

namespace K135c

/-! ### kinks and pushes -/

noncomputable def kinkFun (p : ℝ) (k : ℤ) (x : ℝ) : ℝ := if x ≤ p then x else p + (2 : ℝ) ^ k * (x - p)

theorem kinkFun_strictMono (p : ℝ) (k : ℤ) : StrictMono (kinkFun p k) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  intro x y hxy
  unfold kinkFun
  split_ifs with h1 h3 h3
  · exact hxy
  · push Not at h3
    have : 0 < (2 : ℝ) ^ k * (y - p) := mul_pos h2 (by linarith)
    linarith
  · push Not at h1
    linarith
  · have : (2 : ℝ) ^ k * (x - p) < (2 : ℝ) ^ k * (y - p) := by
      apply mul_lt_mul_of_pos_left _ h2
      linarith
    linarith

theorem kinkFun_rightInverse (p : ℝ) (k : ℤ) :
    Function.RightInverse (kinkFun p (-k)) (kinkFun p k) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  intro x
  unfold kinkFun
  by_cases h : x ≤ p
  · simp [h]
  · have h' : p < x := not_le.mp h
    have h3 : ¬ (p + (2 : ℝ) ^ (-k) * (x - p) ≤ p) := by
      have : 0 < (2 : ℝ) ^ (-k) * (x - p) := mul_pos (by positivity) (by linarith)
      push Not
      linarith
    rw [ite_eq_right h, ite_eq_right h3, zpow_neg]
    have : (2 : ℝ) ^ k ≠ 0 := h2.ne'
    calc p + (2 : ℝ) ^ k * (p + ((2 : ℝ) ^ k)⁻¹ * (x - p) - p)
        = p + ((2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹) * (x - p) := by ring
      _ = x := by rw [mul_inv_cancel₀ this]; ring

/-- identity up to `p`, slope `2^k` after `p` -/
noncomputable def kink (p : ℝ) (k : ℤ) : E :=
  (kinkFun_strictMono p k).orderIsoOfRightInverse (kinkFun p k) (kinkFun p (-k))
    (kinkFun_rightInverse p k)

theorem kink_le {p x : ℝ} (k : ℤ) (h : x ≤ p) : kink p k x = x := by
  change kinkFun p k x = x
  simp [kinkFun, h]

theorem kink_ge {p x : ℝ} (k : ℤ) (h : p ≤ x) : kink p k x = p + (2 : ℝ) ^ k * (x - p) := by
  change kinkFun p k x = _
  unfold kinkFun
  split_ifs with h1
  · have : x = p := le_antisymm h1 h
    rw [this]; ring
  · rfl

theorem kink_PL (p : ℝ) (k : ℤ) : PL (kink p k) := by
  intro x
  constructor
  · rcases lt_or_ge x p with h | h
    · refine ⟨0, ?_⟩
      have : ∀ᶠ t in 𝓝[>] x, t < p := nhdsWithin_le_nhds (Iio_mem_nhds h)
      filter_upwards [this] with t ht
      rw [kink_le k ht.le, kink_le k h.le]; simp
    · refine ⟨k, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [kink_ge k h, kink_ge k (h.trans (le_of_lt ht))]; ring
  · rcases le_or_gt x p with h | h
    · refine ⟨0, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [kink_le k h, kink_le k ((le_of_lt ht).trans h)]; simp
    · refine ⟨k, ?_⟩
      have : ∀ᶠ t in 𝓝[<] x, p < t := nhdsWithin_le_nhds (Ioi_mem_nhds h)
      filter_upwards [this] with t ht
      rw [kink_ge k h.le, kink_ge k ht.le]; ring

theorem push_lt {a c d b : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b) :
    ∃ g ∈ Γ a b, g c = d := by
  -- choose n with (d - c)/(2^n - 1) ≤ min (c - a) (b - d)
  set m := min (c - a) (b - d) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 + (d - c) / m) (by norm_num : (1 : ℝ) < 2)
  have hs : 0 < d - c := by linarith
  have hq : 0 < (d - c) / m := div_pos hs hm0
  set P : ℝ := (2 : ℝ) ^ n with hP
  have hP1 : 0 < P - 1 := by linarith
  set u := (d - c) / (P - 1) with hu
  have hu0 : 0 < u := div_pos hs hP1
  have hum : u ≤ m := by
    rw [hu, div_le_iff₀ hP1]
    have : (d - c) / m < P - 1 := by linarith
    rw [div_lt_iff₀ hm0] at this
    linarith
  have hu1 : u ≤ c - a := hum.trans (min_le_left _ _)
  have hu2 : u ≤ b - d := hum.trans (min_le_right _ _)
  have huP : P * u = u + (d - c) := by
    have : u * (P - 1) = d - c := by rw [hu]; field_simp
    linarith
  have hPz : (2 : ℝ) ^ (n : ℤ) = P := by rw [hP, zpow_natCast]
  have hPz' : (2 : ℝ) ^ (-(n : ℤ)) = P⁻¹ := by rw [zpow_neg, hPz]
  have hP0 : P ≠ 0 := by positivity
  have hPpos : 0 < P := by positivity
  set K1 := kink a (n : ℤ) with hK1
  set K2 := kink (a + u + (d - c)) (-(n : ℤ)) with hK2
  set K3 := kink d (-(n : ℤ)) with hK3
  set K4 := kink (d + u) (n : ℤ) with hK4
  -- K2 K1 is translation by d - c to the right of a + u
  have h21 : ∀ x, a + u ≤ x → K2 (K1 x) = x + (d - c) := by
    intro x hx
    have e1 : K1 x = a + P * (x - a) := by rw [hK1, kink_ge _ (by linarith), hPz]
    have e2 : a + u + (d - c) ≤ a + P * (x - a) := by
      have : P * u ≤ P * (x - a) := mul_le_mul_of_nonneg_left (by linarith) hPpos.le
      linarith
    rw [e1, hK2, kink_ge _ e2, hPz']
    have : P⁻¹ * (a + P * (x - a) - (a + u + (d - c))) = x - a - u := by
      have h1 : a + P * (x - a) - (a + u + (d - c)) = P * (x - a - u) := by
        have := huP
        nlinarith
      rw [h1, ← mul_assoc, inv_mul_cancel₀ hP0, one_mul]
    rw [this]; ring
  refine ⟨K4 * K3 * K2 * K1, ⟨?_, ?_⟩, ?_⟩
  · exact (((kink_PL _ _).mul (kink_PL _ _)).mul (kink_PL _ _)).mul (kink_PL _ _)
  · intro x hx
    simp only [RelIso.mul_apply]
    rcases hx with hx | hx
    · have k1 : K1 x = x := kink_le _ hx
      have k2 : K2 x = x := kink_le _ (by linarith)
      have k3 : K3 x = x := kink_le _ (by linarith)
      have k4 : K4 x = x := kink_le _ (by linarith)
      rw [k1, k2, k3, k4]
    · rw [h21 x (by linarith)]
      have e3 : K3 (x + (d - c)) = d + P⁻¹ * (x - c) := by
        rw [hK3, kink_ge _ (by linarith), hPz']; ring
      have e4 : d + u ≤ d + P⁻¹ * (x - c) := by
        have h1 : P * u ≤ x - c := by linarith
        have h2 : P⁻¹ * (P * u) ≤ P⁻¹ * (x - c) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hPpos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hP0, one_mul] at h2
        linarith
      rw [e3, hK4, kink_ge _ e4, hPz]
      have : P * (d + P⁻¹ * (x - c) - (d + u)) = (P * P⁻¹) * (x - c) - P * u := by ring
      rw [this, mul_inv_cancel₀ hP0, huP]; ring
  · simp only [RelIso.mul_apply]
    rw [h21 c (by linarith)]
    have : c + (d - c) = d := by ring
    rw [this, hK3, kink_le _ le_rfl, hK4, kink_le _ (by linarith)]

theorem push {a c d b : ℝ} (hac : a < c) (hcb : c < b) (had : a < d) (hdb : d < b) :
    ∃ g ∈ Γ a b, g c = d := by
  rcases lt_trichotomy c d with h | h | h
  · exact push_lt hac h hdb
  · exact ⟨1, (Γ a b).one_mem, by rw [h]; rfl⟩
  · obtain ⟨g, hg, e⟩ := push_lt had h hcb
    refine ⟨g⁻¹, (Γ a b).inv_mem hg, ?_⟩
    rw [← e]; simp

/-- move four points to standard far away positions -/
theorem far4 {a b c d R : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hR : d ≤ R) :
    ∃ g ∈ G0, g a = R + 1 ∧ g b = R + 2 ∧ g c = R + 3 ∧ g d = R + 4 := by
  obtain ⟨g4, h4, e4⟩ := push (a := c) (c := d) (d := R + 4) (b := R + 5) hcd (by linarith)
    (by linarith) (by linarith)
  obtain ⟨g3, h3, e3⟩ := push (a := b) (c := c) (d := R + 3) (b := R + 4) hbc (by linarith)
    (by linarith) (by linarith)
  obtain ⟨g2, h2, e2⟩ := push (a := a) (c := b) (d := R + 2) (b := R + 3) hab (by linarith)
    (by linarith) (by linarith)
  obtain ⟨g1, h1, e1⟩ := push (a := a - 1) (c := a) (d := R + 1) (b := R + 2) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have l4 := h4.2
  have l3 := h3.2
  have l2 := h2.2
  have l1 := h1.2
  refine ⟨g1 * g2 * g3 * g4, G0.mul_mem (G0.mul_mem (G0.mul_mem (Γ_le _ _ h1) (Γ_le _ _ h2))
    (Γ_le _ _ h3)) (Γ_le _ _ h4), ?_, ?_, ?_, ?_⟩
  · simp only [RelIso.mul_apply]
    rw [l4 a (Or.inl (by linarith)), l3 a (Or.inl (by linarith)), l2 a (Or.inl (by linarith)), e1]
  · simp only [RelIso.mul_apply]
    rw [l4 b (Or.inl (by linarith)), l3 b (Or.inl (by linarith)), e2, l1 _ (Or.inr (by linarith))]
  · simp only [RelIso.mul_apply]
    rw [l4 c (Or.inl (by linarith)), e3, l2 _ (Or.inr (by linarith)), l1 _ (Or.inr (by linarith))]
  · simp only [RelIso.mul_apply]
    rw [e4, l3 _ (Or.inr (by linarith)), l2 _ (Or.inr (by linarith)), l1 _ (Or.inr (by linarith))]

/-- four-point interpolation -/
theorem interp4 {a b c d a' b' c' d' : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hab' : a' < b') (hbc' : b' < c') (hcd' : c' < d') :
    ∃ g ∈ G0, g a = a' ∧ g b = b' ∧ g c = c' ∧ g d = d' := by
  obtain ⟨g, hg, e1, e2, e3, e4⟩ := far4 hab hbc hcd (le_max_left d d')
  obtain ⟨h, hh, f1, f2, f3, f4⟩ := far4 hab' hbc' hcd' (le_max_right d d')
  refine ⟨h⁻¹ * g, G0.mul_mem (G0.inv_mem hh) hg, ?_, ?_, ?_, ?_⟩
  · rw [RelIso.mul_apply, e1, ← f1]; simp
  · rw [RelIso.mul_apply, e2, ← f2]; simp
  · rw [RelIso.mul_apply, e3, ← f3]; simp
  · rw [RelIso.mul_apply, e4, ← f4]; simp

theorem interp2 {a b a' b' : ℝ} (hab : a < b) (hab' : a' < b') :
    ∃ g ∈ G0, g a = a' ∧ g b = b' := by
  obtain ⟨g, hg, e1, e2, -, -⟩ := interp4 (a := a) (b := b) (c := b + 1) (d := b + 2)
    (a' := a') (b' := b') (c' := b' + 1) (d' := b' + 2) hab (by linarith) (by linarith) hab'
    (by linarith) (by linarith)
  exact ⟨g, hg, e1, e2⟩

/-- the group of the theorem, as a subgroup of `E` -/
def G : Subgroup E := ⁅G0, G0⁆

theorem G_le : G ≤ G0 := by
  rw [G, Subgroup.commutator_le]
  intro g hg h hh
  exact G0.mul_mem (G0.mul_mem (G0.mul_mem hg hh) (G0.inv_mem hg)) (G0.inv_mem hh)

/-- every element of `G0` agrees on a given interval with an element of `G` -/
theorem lift {g : E} (hg : g ∈ G0) (M : ℝ) :
    ∃ g' ∈ G, ∀ x, -M ≤ x → x ≤ M → g' x = g x := by
  obtain ⟨M', hM, hM0, hgM⟩ := exists_bound hg M
  obtain ⟨s, hs, e⟩ := push (a := -M' - 1) (c := -M') (d := M' + 1) (b := M' + 2) (by linarith)
    (by linarith) (by linarith) (by linarith)
  refine ⟨⁅g, s⁆, Subgroup.commutator_mem_commutator hg (Γ_le _ _ hs), ?_⟩
  intro x h1 h2
  have h3 : Supp (s * g⁻¹ * s⁻¹) (s (-M')) (s M') := hgM.2.inv.conj s
  have h4 : (s * g⁻¹ * s⁻¹) x = x := h3 x (Or.inl (by rw [e]; linarith))
  have : ⁅g, s⁆ = g * (s * g⁻¹ * s⁻¹) := by simp [commutatorElement_def, mul_assoc]
  rw [this, RelIso.mul_apply, h4]

end K135c
