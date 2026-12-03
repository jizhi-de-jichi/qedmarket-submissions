/-
Copyright (c) 2026 Yohann Bearzi. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
-/
module

public import Kourovka135c.Defs

/-!
# The algebraic key lemma
-/

@[expose] public section

open scoped commutatorElement

namespace K135c

/-! ## The algebraic key lemma -/
section key
variable {E : Type*} [Group E]

/-- `lv T x j = T^j x T^-j`, the copy of `x` at level `j`. -/
def lv (T x : E) (j : ℕ) : E := T ^ j * x * (T ^ j)⁻¹

theorem lv_mul (T x y : E) (j : ℕ) : lv T (x * y) j = lv T x j * lv T y j := by
  simp [lv, mul_assoc]

theorem lv_inv (T x : E) (j : ℕ) : lv T x⁻¹ j = (lv T x j)⁻¹ := by
  simp [lv, mul_assoc]

theorem lv_zero (T x : E) : lv T x 0 = x := by simp [lv]

theorem lv_lv (T x : E) (i j : ℕ) : lv T (lv T x i) j = lv T x (j + i) := by
  simp [lv, pow_add, mul_assoc]

theorem T_lv (T x : E) (j : ℕ) : T * lv T x j * T⁻¹ = lv T x (j + 1) := by
  simp [lv, pow_succ', mul_assoc]

/-- the conjugate `u T u⁻¹` -/
def cj (T u : E) : E := u * T * u⁻¹

theorem cj_eq (T u : E) : cj T u = u * (lv T u 1)⁻¹ * T := by
  simp [cj, lv, mul_assoc]

variable {Γ : Subgroup E} {T : E}

theorem lv_comm (hΓ : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ j : ℕ, 1 ≤ j → Commute x (lv T y j))
    {x y : E} (hx : x ∈ Γ) (hy : y ∈ Γ) {i j : ℕ} (hij : i ≠ j) :
    Commute (lv T x i) (lv T y j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h1 := hΓ x hx y hy (k + 1) (by omega)
    have h2 : lv T y (i + k + 1) = lv T (lv T y (k + 1)) i := by rw [lv_lv]; ring_nf
    rw [h2]
    have h3 : ∀ z : E, lv T z i = MulAut.conj (T ^ i) z := fun z => (MulAut.conj_apply _ _).symm
    rw [h3, h3]
    exact h1.map (MulAut.conj (T ^ i)).toMonoidHom
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h1 := hΓ y hy x hx (k + 1) (by omega)
    have h2 : lv T x (j + k + 1) = lv T (lv T x (k + 1)) j := by rw [lv_lv]; ring_nf
    rw [h2]
    have h3 : ∀ z : E, lv T z j = MulAut.conj (T ^ j) z := fun z => (MulAut.conj_apply _ _).symm
    rw [h3, h3]
    exact (h1.map (MulAut.conj (T ^ j)).toMonoidHom).symm

/-- the two conjugators for a single commutator -/
def gg (T p q : E) : E := q⁻¹ * lv T p 1 * lv T (p * q) 2
def kk (T p q : E) : E := (p * q * p⁻¹) * (lv T (p * q) 1)⁻¹

/-- one commutator: `[p,q] T² = T^{kg} T^{k}` -/
theorem one_comm (hΓ : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ j : ℕ, 1 ≤ j → Commute x (lv T y j))
    {p q : E} (hp : p ∈ Γ) (hq : q ∈ Γ) :
    ⁅p, q⁆ * T ^ 2 = cj T (kk T p q * gg T p q) * cj T (kk T p q) := by
  have hpq : p * q ∈ Γ := Γ.mul_mem hp hq
  set P1 := lv T p 1 with hP1
  set P2 := lv T p 2 with hP2
  set Q1 := lv T q 1 with hQ1
  set Z1 := lv T (p * q) 1 with hZ1
  set Z2 := lv T (p * q) 2 with hZ2
  set Z3 := lv T (p * q) 3 with hZ3
  have z1 : Z1 = P1 * Q1 := lv_mul _ _ _ _
  -- what we need : g (lv g 1)⁻¹ = k⁻¹ c (lv k 2)
  have e1 : cj T (kk T p q * gg T p q) * cj T (kk T p q)
      = kk T p q * (gg T p q * (lv T (gg T p q) 1)⁻¹) * (lv T (kk T p q) 2)⁻¹ * T ^ 2 := by
    simp [cj, lv, mul_assoc, pow_succ]
  have e2 : lv T (gg T p q) 1 = Q1⁻¹ * P2 * Z3 := by
    simp only [gg, lv_mul, lv_inv, lv_lv, hQ1, hP2, hZ3]
  have e3 : lv T (kk T p q) 2 = (Z2 * P2⁻¹) * Z3⁻¹ := by
    simp only [kk, lv_mul, lv_inv, lv_lv, hP2, hZ2, hZ3]
  have c1 : Commute Q1 Z2 := lv_comm hΓ hq hpq (by norm_num)
  have c2 : Commute Q1 Z3 := lv_comm hΓ hq hpq (by norm_num)
  have c3 : Commute Q1 P2 := lv_comm hΓ hq hp (by norm_num)
  have c4 : Commute P2 Z3 := lv_comm hΓ hp hpq (by norm_num)
  have c5 : Commute q⁻¹ Z1 := (hΓ _ (Γ.inv_mem hq) _ hpq 1 le_rfl)
  have e4 : gg T p q * (lv T (gg T p q) 1)⁻¹ = q⁻¹ * Z1 * (Z2 * P2⁻¹ * Z3⁻¹) := by
    rw [e2, z1]
    have : gg T p q = q⁻¹ * P1 * Z2 := rfl
    rw [this]
    have h1 : (Q1⁻¹ * P2 * Z3)⁻¹ = Z3⁻¹ * P2⁻¹ * Q1 := by simp [mul_assoc]
    rw [h1]
    have h2 : Z3⁻¹ * P2⁻¹ * Q1 = Q1 * (P2⁻¹ * Z3⁻¹) := by
      have a1 : Commute Q1 (Z3⁻¹ * P2⁻¹) := (c2.inv_right).mul_right (c3.inv_right)
      have a2 : Commute P2⁻¹ Z3⁻¹ := c4.inv_inv
      rw [← a1.eq, a2.eq]
    rw [h2]
    have h3 : Z2 * (Q1 * (P2⁻¹ * Z3⁻¹)) = Q1 * (Z2 * (P2⁻¹ * Z3⁻¹)) := by
      rw [← mul_assoc, ← c1.eq, mul_assoc]
    calc q⁻¹ * P1 * Z2 * (Q1 * (P2⁻¹ * Z3⁻¹))
        = q⁻¹ * P1 * (Z2 * (Q1 * (P2⁻¹ * Z3⁻¹))) := by rw [mul_assoc (q⁻¹ * P1)]
      _ = q⁻¹ * P1 * (Q1 * (Z2 * (P2⁻¹ * Z3⁻¹))) := by rw [h3]
      _ = q⁻¹ * (P1 * Q1) * (Z2 * P2⁻¹ * Z3⁻¹) := by simp only [mul_assoc]
  rw [e1, e4, e3]
  have h5 : kk T p q = (p * q * p⁻¹) * Z1⁻¹ := rfl
  rw [h5]
  have h6 : (p * q * p⁻¹) * Z1⁻¹ * (q⁻¹ * Z1 * (Z2 * P2⁻¹ * Z3⁻¹)) * (Z2 * P2⁻¹ * Z3⁻¹)⁻¹
      = (p * q * p⁻¹) * (Z1⁻¹ * (q⁻¹ * Z1)) := by group
  rw [h6, c5.eq]
  simp [commutatorElement_def, mul_assoc]


/-- the key lemma: for `h ∈ ⁅Γ, Γ⁆`, `h T²` is a product of two conjugates of `T` -/
theorem key (hΓ : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ j : ℕ, 1 ≤ j → Commute x (lv T y j))
    (K : Subgroup E) (hK : Γ ≤ K) (hT : T ∈ K) {h : E} (hh : h ∈ ⁅Γ, Γ⁆) :
    ∃ a ∈ K, ∃ b ∈ K, h * T ^ 2 = cj T a * cj T b := by
  have hlvK : ∀ x ∈ K, ∀ j, lv T x j ∈ K := fun x hx j =>
    K.mul_mem (K.mul_mem (K.pow_mem hT j) hx) (K.inv_mem (K.pow_mem hT j))
  suffices H : h ∈ Γ ∧ ∃ (m s : ℕ) (w u v : E), w ∈ K ∧ u ∈ K ∧ v ∈ K ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → Commute u (lv T x j)) ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → Commute v (lv T x j)) ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → w * lv T x (j + 2 * s) * w⁻¹ = lv T x j) ∧
      h * T ^ 2 = w * (cj T u * cj T v) * w⁻¹ by
    obtain ⟨-, m, s, w, u, v, hw, hu, hv, -, -, -, e⟩ := H
    refine ⟨w * u, K.mul_mem hw hu, w * v, K.mul_mem hw hv, ?_⟩
    rw [e]; simp [cj, mul_assoc]
  -- one step
  have step : ∀ p ∈ Γ, ∀ q ∈ Γ, ∀ h : E, (h ∈ Γ ∧ ∃ (m s : ℕ) (w u v : E), w ∈ K ∧ u ∈ K ∧ v ∈ K ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → Commute u (lv T x j)) ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → Commute v (lv T x j)) ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → w * lv T x (j + 2 * s) * w⁻¹ = lv T x j) ∧
      h * T ^ 2 = w * (cj T u * cj T v) * w⁻¹) →
      (⁅p, q⁆ * h ∈ Γ ∧ ∃ (m s : ℕ) (w u v : E), w ∈ K ∧ u ∈ K ∧ v ∈ K ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → Commute u (lv T x j)) ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → Commute v (lv T x j)) ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → w * lv T x (j + 2 * s) * w⁻¹ = lv T x j) ∧
      (⁅p, q⁆ * h) * T ^ 2 = w * (cj T u * cj T v) * w⁻¹) := by
    rintro p hp q hq h ⟨hh, m, s, w, u, v, hw, hu, hv, hcu, hcv, hcw, e⟩
    set c := ⁅p, q⁆ with hc
    have hcΓ : c ∈ Γ := by
      rw [hc, commutatorElement_def]
      exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hp hq) (Γ.inv_mem hp)) (Γ.inv_mem hq)
    refine ⟨Γ.mul_mem hcΓ hh, ?_⟩
    set X := h * T ^ 2 with hX
    -- conjugation by X raises levels by two
    have hXlv : ∀ x ∈ Γ, ∀ j, X * lv T x j * X⁻¹ = lv T x (j + 2) := by
      intro x hx j
      have h1 : T ^ 2 * lv T x j * (T ^ 2)⁻¹ = lv T x (j + 2) := by
        have := lv_lv T x j 2
        rw [lv] at this; rw [this, add_comm]
      have h2 : Commute h (lv T x (j + 2)) := hΓ h hh x hx (j + 2) (by omega)
      calc X * lv T x j * X⁻¹ = h * (T ^ 2 * lv T x j * (T ^ 2)⁻¹) * h⁻¹ := by
            rw [hX]; simp [mul_assoc]
        _ = lv T x (j + 2) := by rw [h1, h2.eq]; simp [mul_assoc]
    have hXilv : ∀ i : ℕ, ∀ x ∈ Γ, ∀ j, X ^ i * lv T x j * (X ^ i)⁻¹ = lv T x (j + 2 * i) := by
      intro i
      induction i with
      | zero => intro x hx j; simp
      | succ i ih =>
        intro x hx j
        have := ih x hx j
        calc X ^ (i + 1) * lv T x j * (X ^ (i + 1))⁻¹
            = X * (X ^ i * lv T x j * (X ^ i)⁻¹) * X⁻¹ := by
              rw [pow_succ']; simp [mul_assoc]
          _ = lv T x (j + 2 * (i + 1)) := by rw [this, hXlv x hx]; ring_nf
    have hXilv' : ∀ i : ℕ, ∀ x ∈ Γ, ∀ j, (X ^ i)⁻¹ * lv T x (j + 2 * i) * X ^ i = lv T x j := by
      intro i x hx j
      rw [← hXilv i x hx j]; simp [mul_assoc]
    set i := m + 1 with hi
    set n := 2 * i + 2 * s with hn
    have hmn : m ≤ n := by omega
    set u0 := kk T p q * gg T p q with hu0
    set v0 := kk T p q with hv0
    set u1 := lv T u0 n with hu1
    set v1 := lv T v0 n with hv1
    have hpq : p * q ∈ Γ := Γ.mul_mem hp hq
    have hpqp : p * q * p⁻¹ ∈ Γ := Γ.mul_mem hpq (Γ.inv_mem hp)
    -- an element commuting with three consecutive levels commutes with lv v0 k and lv u0 k
    have far : ∀ z : E, ∀ k : ℕ,
        (∀ x ∈ Γ, Commute z (lv T x k) ∧ Commute z (lv T x (k + 1)) ∧ Commute z (lv T x (k + 2))) →
        Commute z (lv T v0 k) ∧ Commute z (lv T u0 k) := by
      intro z k hz
      have hv : Commute z (lv T v0 k) := by
        rw [hv0, kk, lv_mul, lv_inv, lv_lv]
        exact (hz _ hpqp).1.mul_right (hz _ hpq).2.1.inv_right
      refine ⟨hv, ?_⟩
      rw [hu0, lv_mul]
      refine hv.mul_right ?_
      rw [gg, lv_mul, lv_mul, lv_lv, lv_lv]
      exact ((hz _ (Γ.inv_mem hq)).1.mul_right (hz _ hp).2.1).mul_right (hz _ hpq).2.2
    have farm : ∀ z : E, (∀ x ∈ Γ, ∀ j, m ≤ j → Commute z (lv T x j)) →
        ∀ k, m ≤ k → Commute z (lv T v0 k) ∧ Commute z (lv T u0 k) := fun z hz k hk =>
      far z k fun x hx => ⟨hz x hx _ hk, hz x hx _ (by omega), hz x hx _ (by omega)⟩
    have e0 : c * T ^ 2 = cj T u0 * cj T v0 := one_comm hΓ hp hq
    have cj_lv : ∀ z : E, cj T (lv T z n) = T ^ n * cj T z * (T ^ n)⁻¹ := by
      intro z
      have hcomm : (T ^ n)⁻¹ * T * T ^ n = T := by
        have : Commute T (T ^ n) := (Commute.refl T).pow_right n
        rw [mul_assoc, this.eq]; simp
      calc cj T (lv T z n) = T ^ n * z * ((T ^ n)⁻¹ * T * T ^ n) * z⁻¹ * (T ^ n)⁻¹ := by
            simp [cj, lv, mul_assoc]
        _ = T ^ n * cj T z * (T ^ n)⁻¹ := by rw [hcomm]; simp [cj, mul_assoc]
    -- conjugate by T^n
    have e1 : lv T c n * T ^ 2 = cj T u1 * cj T v1 := by
      have h2 : (T ^ n)⁻¹ * T ^ 2 = T ^ 2 * (T ^ n)⁻¹ :=
        (((Commute.refl T).pow_pow n 2).inv_left).eq
      calc lv T c n * T ^ 2 = T ^ n * c * ((T ^ n)⁻¹ * T ^ 2) := by simp [lv, mul_assoc]
        _ = T ^ n * (c * T ^ 2) * (T ^ n)⁻¹ := by rw [h2]; simp [mul_assoc]
        _ = cj T u1 * cj T v1 := by rw [e0, hu1, hv1, cj_lv, cj_lv]; simp [mul_assoc]
    set a := u1 * (lv T u1 1)⁻¹ with ha
    set b := v1 * (lv T v1 1)⁻¹ with hb
    have eu1 : cj T u1 = a * T := cj_eq T u1
    have ev1 : cj T v1 = b * T := cj_eq T v1
    have e2 : lv T c n = a * (T * b * T⁻¹) := by
      have : lv T c n * T ^ 2 = a * (T * b * T⁻¹) * T ^ 2 := by
        rw [e1, eu1, ev1]; simp [pow_two, mul_assoc]
      exact mul_right_cancel this
    have hTb : T * b * T⁻¹ = lv T v0 (n + 1) * (lv T v0 (n + 2))⁻¹ := by
      rw [hb, hv1, lv_lv, show 1 + n = n + 1 by ring]
      calc T * (lv T v0 n * (lv T v0 (n + 1))⁻¹) * T⁻¹
          = (T * lv T v0 n * T⁻¹) * (T * lv T v0 (n + 1) * T⁻¹)⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [T_lv, T_lv]
    have cua : Commute u a := by
      rw [ha, hu1, lv_lv]
      exact (farm u hcu n hmn).2.mul_right (farm u hcu (1 + n) (by omega)).2.inv_right
    have cub : Commute u b := by
      rw [hb, hv1, lv_lv]
      exact (farm u hcu n hmn).1.mul_right (farm u hcu (1 + n) (by omega)).1.inv_right
    have cuTb : Commute u (T * b * T⁻¹) := by
      rw [hTb]
      exact (farm u hcu (n + 1) (by omega)).1.mul_right (farm u hcu (n + 2) (by omega)).1.inv_right
    have cvb : Commute v b := by
      rw [hb, hv1, lv_lv]
      exact (farm v hcv n hmn).1.mul_right (farm v hcv (1 + n) (by omega)).1.inv_right
    have f1 : cj T (u * u1) = a * cj T u := by
      calc cj T (u * u1) = u * cj T u1 * u⁻¹ := by simp [cj, mul_assoc]
        _ = u * a * T * u⁻¹ := by rw [eu1]; simp [mul_assoc]
        _ = a * cj T u := by rw [cua.eq]; simp [cj, mul_assoc]
    have f2 : cj T (v * v1) = b * cj T v := by
      calc cj T (v * v1) = v * cj T v1 * v⁻¹ := by simp [cj, mul_assoc]
        _ = v * b * T * v⁻¹ := by rw [ev1]; simp [mul_assoc]
        _ = b * cj T v := by rw [cvb.eq]; simp [cj, mul_assoc]
    have f3 : cj T u * b = (T * b * T⁻¹) * cj T u := by
      calc cj T u * b = u * T * (u⁻¹ * b) := by simp [cj, mul_assoc]
        _ = u * T * (b * u⁻¹) := by rw [cub.inv_left.eq]
        _ = u * (T * b * T⁻¹) * T * u⁻¹ := by simp [mul_assoc]
        _ = (T * b * T⁻¹) * u * T * u⁻¹ := by rw [cuTb.eq]
        _ = _ := by simp [cj, mul_assoc]
    have e3 : cj T (u * u1) * cj T (v * v1) = lv T c n * (cj T u * cj T v) := by
      rw [f1, f2, e2]
      calc a * cj T u * (b * cj T v) = a * (cj T u * b) * cj T v := by simp [mul_assoc]
        _ = _ := by rw [f3]; simp [mul_assoc]
    -- assemble
    have g1 : X ^ i * c * (X ^ i)⁻¹ = lv T c (2 * i) := by
      have := hXilv i c hcΓ 0
      rwa [lv_zero, zero_add] at this
    have g2 : w * lv T c n * w⁻¹ = lv T c (2 * i) := hcw c hcΓ (2 * i) (by omega)
    have g3 : c * X = (X ^ i)⁻¹ * (lv T c (2 * i) * X) * X ^ i := by
      rw [← g1]
      have : Commute X (X ^ i) := (Commute.refl X).pow_right i
      calc c * X = c * ((X ^ i)⁻¹ * (X ^ i * X)) := by simp
        _ = c * ((X ^ i)⁻¹ * (X * X ^ i)) := by rw [this.eq]
        _ = _ := by simp [mul_assoc]
    have g4 : lv T c (2 * i) * X = w * (cj T (u * u1) * cj T (v * v1)) * w⁻¹ := by
      rw [e3, ← g2]
      nth_rewrite 1 [e]
      simp [mul_assoc]
    have hXK : X ∈ K := K.mul_mem (hK hh) (K.pow_mem hT 2)
    have hpK := hK hp
    have hqK := hK hq
    have hv0K : v0 ∈ K := K.mul_mem (hK hpqp) (K.inv_mem (hlvK _ (hK hpq) 1))
    have hu0K : u0 ∈ K := K.mul_mem hv0K
      (K.mul_mem (K.mul_mem (K.inv_mem hqK) (hlvK _ hpK 1)) (hlvK _ (hK hpq) 2))
    refine ⟨n + 3, s + i, (X ^ i)⁻¹ * w, u * u1, v * v1,
      K.mul_mem (K.inv_mem (K.pow_mem hXK i)) hw, K.mul_mem hu (hlvK _ hu0K n),
      K.mul_mem hv (hlvK _ hv0K n), ?_, ?_, ?_, ?_⟩
    · intro x hx j hj
      refine (hcu x hx j (by omega)).mul_left ?_
      refine (far (lv T x j) n fun y hy => ?_).2.symm
      exact ⟨lv_comm hΓ hx hy (by omega), lv_comm hΓ hx hy (by omega), lv_comm hΓ hx hy (by omega)⟩
    · intro x hx j hj
      refine (hcv x hx j (by omega)).mul_left ?_
      refine (far (lv T x j) n fun y hy => ?_).1.symm
      exact ⟨lv_comm hΓ hx hy (by omega), lv_comm hΓ hx hy (by omega), lv_comm hΓ hx hy (by omega)⟩
    · intro x hx j hj
      have h1 := hcw x hx (j + 2 * i) (by omega)
      have h2 : j + 2 * (s + i) = j + 2 * i + 2 * s := by ring
      rw [h2]
      calc (X ^ i)⁻¹ * w * lv T x (j + 2 * i + 2 * s) * ((X ^ i)⁻¹ * w)⁻¹
          = (X ^ i)⁻¹ * (w * lv T x (j + 2 * i + 2 * s) * w⁻¹) * X ^ i := by simp [mul_assoc]
        _ = lv T x j := by rw [h1, hXilv' i x hx j]
    · rw [mul_assoc, ← hX, g3, g4]; simp [mul_assoc]
  -- induction
  rw [Subgroup.commutator_def] at hh
  induction hh using Subgroup.closure_induction_left with
  | one =>
    refine ⟨Γ.one_mem, 0, 0, 1, 1, 1, K.one_mem, K.one_mem, K.one_mem, ?_, ?_, ?_, ?_⟩
    · intro x _ j _; exact Commute.one_left _
    · intro x _ j _; exact Commute.one_left _
    · intro x _ j _; simp
    · simp [cj, pow_two]
  | mul_left x hx y hy ih =>
    obtain ⟨p, hp, q, hq, rfl⟩ := hx
    exact step p hp q hq y ih
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨p, hp, q, hq, rfl⟩ := hx
    have := step q hq p hp y ih
    rwa [← commutatorElement_inv p q] at this

end key
end K135c
