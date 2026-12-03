/-
Copyright (c) 2026 Yohann Bearzi. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
-/
module

public import Kourovka135c.Signs

/-!
# Bumps
-/

@[expose] public section

open scoped commutatorElement
open Filter Topology Set

namespace K135c

/-- `f` is the identity off `(a,b)` and moves every point of `(a,b)` up -/
def IsBump (f : E) (a b : ℝ) : Prop := a < b ∧ Supp f a b ∧ ∀ t, a < t → t < b → t < f t

theorem bump_of_pos {x : E} (hL : posL x) (hR : posR x) :
    ∃ g ∈ G0, ∃ a b, IsBump (x * (g * x * g⁻¹)) a b := by
  obtain ⟨α, hα, hα'⟩ := hL
  obtain ⟨β, hβ, hβ'⟩ := hR
  have hαβ : α < β := by
    by_contra h
    push Not at h
    obtain ⟨t, h1, h2⟩ := (hα'.and self_mem_nhdsWithin).exists
    have h2' : α < t := h2
    have := hβ t (h.trans h2'.le)
    linarith
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hα'
  obtain ⟨v, hv, hv'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hβ'
  have hu : α < u := hu
  have hv : v < β := hv
  have hsupp : Supp x α β := fun t ht => ht.elim (hα t) (hβ t)
  set δ := min (min (u - α) (β - v)) (β - α) / 3 with hδ
  have hm : 0 < min (min (u - α) (β - v)) (β - α) :=
    lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : 3 * δ ≤ u - α := by
    have : min (min (u - α) (β - v)) (β - α) ≤ u - α := (min_le_left _ _).trans (min_le_left _ _)
    rw [hδ]; linarith
  have hδ2 : 3 * δ ≤ β - v := by
    have : min (min (u - α) (β - v)) (β - α) ≤ β - v := (min_le_left _ _).trans (min_le_right _ _)
    rw [hδ]; linarith
  have hδ3 : 3 * δ ≤ β - α := by
    have : min (min (u - α) (β - v)) (β - α) ≤ β - α := min_le_right _ _
    rw [hδ]; linarith
  have up1 : ∀ t, α < t → t ≤ α + δ → t < x t := fun t h1 h2 => hu' ⟨h1, by linarith⟩
  have up2 : ∀ t, β - δ ≤ t → t < β → t < x t := fun t h1 h2 => hv' ⟨by linarith, h2⟩
  set q0 := α + δ / 2 with hq0
  set p := x⁻¹ q0 with hp
  have hxp : x p = q0 := by rw [hp]; simp
  have hαp : α < p := by
    have h1 : x⁻¹ α < x⁻¹ q0 := x⁻¹.strictMono (by rw [hq0]; linarith)
    rwa [inv_fix (hα α le_rfl)] at h1
  have hpq : p < q0 := by
    have h1 : q0 < x q0 := up1 q0 (by rw [hq0]; linarith) (by rw [hq0]; linarith)
    have h2 := x⁻¹.strictMono h1
    rwa [RelIso.inv_apply_self] at h2
  set q2 := β - δ / 2 with hq2
  set β2 := x q2 with hβ2
  have hq2β2 : q2 < β2 := up2 q2 (by rw [hq2]; linarith) (by rw [hq2]; linarith)
  have hβ2β : β2 < β := by
    have : x q2 < x β := x.strictMono (by rw [hq2]; linarith)
    rwa [hβ β le_rfl] at this
  obtain ⟨g, hg, e1, e2, e3, e4⟩ := interp4 (a := α) (b := p) (c := q0) (d := β)
    (a' := α + δ / 3) (b' := α + δ / 2) (c' := q2) (d' := β2) hαp hpq
    (by rw [hq0]; linarith) (by linarith) (by rw [hq2]; linarith) hq2β2
  refine ⟨g, hg, α, β, hαβ, ?_, ?_⟩
  · have h1 : Supp (g * x * g⁻¹) (α + δ / 3) β2 := by
      have := hsupp.conj g
      rwa [e1, e4] at this
    exact hsupp.mul (h1.mono (by linarith) hβ2β.le)
  · obtain ⟨x2, hx2⟩ : ∃ x2, x2 = g * x * g⁻¹ := ⟨_, rfl⟩
    have h1 : Supp x2 (α + δ / 3) β2 := by
      have := hsupp.conj g
      rw [e1, e4] at this
      rwa [hx2]
    have h2 : x2 (α + δ / 2) = q2 := by
      rw [hx2, RelIso.mul_apply, RelIso.mul_apply, ← e2, RelIso.inv_apply_self, hxp, e3]
    rw [← hx2]
    intro t ht1 ht2
    rw [RelIso.mul_apply]
    rcases le_or_gt t (α + δ / 2) with h | h
    · have h3 : t ≤ x2 t := by
        rcases le_or_gt t (α + δ / 3) with h4 | h4
        · rw [h1 t (Or.inl h4)]
        · have h5 : α < g⁻¹ t := by
            have := g⁻¹.strictMono h4
            rwa [← e1, RelIso.inv_apply_self] at this
          have h6 : g⁻¹ t ≤ p := by
            have := g⁻¹.monotone h
            rwa [← e2, RelIso.inv_apply_self] at this
          have h7 := up1 _ h5 (by rw [hq0] at hpq; linarith)
          have h8 := g.strictMono h7
          rw [RelIso.apply_inv_self] at h8
          rw [hx2, RelIso.mul_apply, RelIso.mul_apply]
          exact h8.le
      calc t < x t := up1 t ht1 (by linarith)
        _ ≤ x (x2 t) := x.monotone h3
    · rcases lt_or_ge t β2 with h4 | h4
      · have h5 : q2 ≤ x2 t := by rw [← h2]; exact x2.monotone h.le
        calc t < β2 := h4
          _ = x q2 := hβ2
          _ ≤ x (x2 t) := x.monotone h5
      · rw [h1 t (Or.inr h4)]
        exact up2 t (by rw [hq2] at hq2β2; linarith) ht2

namespace IsBump

theorem conj {f : E} {a b : ℝ} (hf : IsBump f a b) (g : E) : IsBump (g * f * g⁻¹) (g a) (g b) := by
  refine ⟨g.strictMono hf.1, hf.2.1.conj g, ?_⟩
  intro t h1 h2
  have h3 : a < g⁻¹ t := by
    have := g⁻¹.strictMono h1
    rwa [RelIso.inv_apply_self] at this
  have h4 : g⁻¹ t < b := by
    have := g⁻¹.strictMono h2
    rwa [RelIso.inv_apply_self] at this
  have h5 := g.strictMono (hf.2.2 _ h3 h4)
  rw [RelIso.apply_inv_self] at h5
  simpa [RelIso.mul_apply] using h5

theorem le {f : E} {a b : ℝ} (hf : IsBump f a b) (t : ℝ) : t ≤ f t := by
  rcases le_or_gt t a with h | h
  · rw [hf.2.1 t (Or.inl h)]
  · rcases lt_or_ge t b with h' | h'
    · exact (hf.2.2 t h h').le
    · rw [hf.2.1 t (Or.inr h')]

theorem mul {f g : E} {a b c d : ℝ} (hf : IsBump f a c) (hg : IsBump g d b) (h1 : a < d)
    (h2 : d < c) (h3 : c < b) : IsBump (f * g) a b := by
  refine ⟨by linarith, (hf.2.1.mono le_rfl h3.le).mul (hg.2.1.mono h1.le le_rfl), ?_⟩
  intro t ht1 ht2
  rw [RelIso.mul_apply]
  rcases le_or_gt t d with h | h
  · rw [hg.2.1 t (Or.inl h)]
    exact hf.2.2 t ht1 (by linarith)
  · exact (hg.2.2 t h ht2).trans_le (hf.le _)

theorem pow {f : E} {a b : ℝ} (hf : IsBump f a b) (n : ℕ) : IsBump (f ^ (n + 1)) a b := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    refine ⟨hf.1, ?_, ?_⟩
    · rw [pow_succ']; exact hf.2.1.mul ih.2.1
    · intro t h1 h2
      rw [pow_succ', RelIso.mul_apply]
      exact (ih.2.2 t h1 h2).trans_le (hf.le _)

theorem exists_slopeR {f : E} {a b : ℝ} (hf : IsBump f a b) (hG : f ∈ G0) :
    ∃ k : ℕ, 0 < k ∧ slopeR f a (k : ℤ) := by
  obtain ⟨⟨k, hk⟩, -⟩ := hG.1 a
  have hfa : f a = a := hf.2.1.left
  have hk0 : 0 < k := by
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((hk.and (evGt hf.1)).and self_mem_nhdsWithin).exists
    have h3 : a < t := h3
    have h4 := hf.2.2 t h3 h2
    rw [h1, hfa] at h4
    by_contra hneg
    push Not at hneg
    have : (2 : ℝ) ^ k ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hneg
    nlinarith
  refine ⟨k.toNat, by omega, ?_⟩
  rwa [Int.toNat_of_nonneg hk0.le]

theorem exists_slopeL {f : E} {a b : ℝ} (hf : IsBump f a b) (hG : f ∈ G0) :
    ∃ k : ℕ, 0 < k ∧ slopeL f b (-(k : ℤ)) := by
  obtain ⟨-, ⟨k, hk⟩⟩ := hG.1 b
  have hfb : f b = b := hf.2.1.right
  have hk0 : k < 0 := by
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((hk.and (evLt hf.1)).and self_mem_nhdsWithin).exists
    have h3 : t < b := h3
    have h4 := hf.2.2 t h2 h3
    rw [h1, hfb] at h4
    by_contra hneg
    push Not at hneg
    have : 1 ≤ (2 : ℝ) ^ k := one_le_zpow₀ (by norm_num) hneg
    nlinarith
  refine ⟨(-k).toNat, by omega, ?_⟩
  rwa [Int.toNat_of_nonneg (by omega), neg_neg]

/-- iterating a bump displaces every compact subinterval -/
theorem displace {f : E} {a b c d : ℝ} (hf : IsBump f a b) (hc : a < c) (hd : d < b) :
    ∃ N : ℕ, 0 < N ∧ d < (f ^ N) c := by
  by_contra h
  push Not at h
  set u : ℕ → ℝ := fun n => (f ^ (n + 1)) c with hu
  have hsucc : ∀ n, u (n + 1) = f (u n) := fun n => by
    simp only [hu]; rw [pow_succ', RelIso.mul_apply]
  have hmono : Monotone u := monotone_nat_of_le_succ fun n => by rw [hsucc]; exact hf.le _
  have hbdd : BddAbove (range u) := ⟨d, by
    rintro _ ⟨n, rfl⟩
    exact h (n + 1) (Nat.succ_pos n)⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ n, u n with hL
  have h1 : Tendsto (fun n => u (n + 1)) atTop (𝓝 L) := hlim.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => u (n + 1)) atTop (𝓝 (f L)) := by
    simp only [hsucc]
    exact (f.continuous.tendsto L).comp hlim
  have h3 : f L = L := tendsto_nhds_unique h2 h1
  have h4 : c ≤ L := by
    have h5 : u 0 ≤ L := le_ciSup hbdd 0
    have h6 : c ≤ u 0 := by simp only [hu, zero_add, pow_one]; exact hf.le c
    linarith
  have h5 : L ≤ d := ciSup_le fun n => h (n + 1) (Nat.succ_pos n)
  have := hf.2.2 L (by linarith) (by linarith)
  linarith

end IsBump

/-! ### slopes of conjugates and powers -/

theorem slopeR_conj {f g : E} {a : ℝ} {k : ℤ} (hk : slopeR f a k) (hfa : f a = a) (hg : g ∈ G0) :
    slopeR (g * f * g⁻¹) (g a) k := by
  obtain ⟨⟨j, hj⟩, -⟩ := hg.1 a
  have h1 : slopeR g⁻¹ (g a) (-j) := hj.inv
  have h2 : slopeR (g * f) a (j + k) := hk.mul (by rw [hfa]; exact hj)
  have h3 : slopeR (g * f * g⁻¹) (g a) ((j + k) + -j) :=
    h1.mul (by rw [RelIso.inv_apply_self]; exact h2)
  have h4 : (j + k) + -j = k := by ring
  rwa [h4] at h3

theorem slopeL_conj {f g : E} {a : ℝ} {k : ℤ} (hk : slopeL f a k) (hfa : f a = a) (hg : g ∈ G0) :
    slopeL (g * f * g⁻¹) (g a) k := by
  obtain ⟨-, ⟨j, hj⟩⟩ := hg.1 a
  have h1 : slopeL g⁻¹ (g a) (-j) := hj.inv
  have h2 : slopeL (g * f) a (j + k) := hk.mul (by rw [hfa]; exact hj)
  have h3 : slopeL (g * f * g⁻¹) (g a) ((j + k) + -j) :=
    h1.mul (by rw [RelIso.inv_apply_self]; exact h2)
  have h4 : (j + k) + -j = k := by ring
  rwa [h4] at h3

theorem pow_fix {f : E} {a : ℝ} (hfa : f a = a) (n : ℕ) : (f ^ n) a = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', RelIso.mul_apply, ih, hfa]

theorem slopeR_pow {f : E} {a : ℝ} {k : ℤ} (hk : slopeR f a k) (hfa : f a = a) (n : ℕ) :
    slopeR (f ^ n) a (n * k) := by
  induction n with
  | zero => simpa using slopeR.one a
  | succ n ih =>
    rw [pow_succ']
    have : slopeR (f * f ^ n) a (k + n * k) := ih.mul (by rw [pow_fix hfa]; exact hk)
    have e : k + n * k = ((n + 1 : ℕ) : ℤ) * k := by push_cast; ring
    rwa [e] at this

theorem slopeL_pow {f : E} {a : ℝ} {k : ℤ} (hk : slopeL f a k) (hfa : f a = a) (n : ℕ) :
    slopeL (f ^ n) a (n * k) := by
  induction n with
  | zero => simpa using slopeL.one a
  | succ n ih =>
    rw [pow_succ']
    have : slopeL (f * f ^ n) a (k + n * k) := ih.mul (by rw [pow_fix hfa]; exact hk)
    have e : k + n * k = ((n + 1 : ℕ) : ℤ) * k := by push_cast; ring
    rwa [e] at this

theorem slopeR_of_supp {f : E} {c d x : ℝ} (hf : Supp f c d) (hx : x < c) : slopeR f x 0 := by
  filter_upwards [evGt hx] with t ht
  rw [hf t (Or.inl ht.le), hf x (Or.inl hx.le)]; simp

theorem slopeL_of_supp {f : E} {c d x : ℝ} (hf : Supp f c d) (hx : d < x) : slopeL f x 0 := by
  filter_upwards [evLt hx] with t ht
  rw [hf t (Or.inr ht.le), hf x (Or.inr hx.le)]; simp

theorem Supp.pow {f : E} {a b : ℝ} (hf : Supp f a b) (n : ℕ) : Supp (f ^ n) a b := by
  induction n with
  | zero => exact Supp.one a b
  | succ n ih => rw [pow_succ']; exact hf.mul ih

end K135c
