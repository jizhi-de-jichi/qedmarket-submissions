/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Summation-by-parts and WZ identities for OEIS A179524 `conjecture4`

This module establishes the summation-by-parts reduction of
$\sum_{k=0}^{n-1} (20k+17) a(k)$ to the rational sequence $c(j)$, proves $n \mid R(n, j)$,
and proves the exact WZ rectangle identity connecting $c(j)$ to $(F_{d1}, G_{d1})$.
-/

namespace Oeis179524Conj4

/-! ### Part 1: Elementary binomial and telescoping identities -/

lemma choose_mul_choose_sub (k j : ℕ) :
    k.choose j * (k - j).choose j = k.choose (2 * j) * (2 * j).choose j := by
  have hmul := Nat.choose_mul (n := k) (k := 2 * j) (s := j) (by omega)
  have hsub : 2 * j - j = j := by omega
  rw [hsub] at hmul
  exact hmul.symm

private lemma choose_succ_mul_sub_int (n m : ℕ) :
    ((n + 1 : ℤ) - (m : ℤ)) * ((n + 1).choose m : ℤ) = ((n + 1 : ℤ)) * (n.choose m : ℤ) := by
  by_cases hm : m ≤ n
  · have h1 : (n + 1 - m) * (n + 1).choose m = (n + 1) * n.choose m := by
      have h := Nat.add_one_mul_choose_eq n (n - m)
      have hsym1 : n.choose (n - m) = n.choose m := Nat.choose_symm hm
      have hsym2 : (n + 1).choose (n - m + 1) = (n + 1).choose m := by
        have heq : n + 1 - (n - m + 1) = m := by omega
        rw [← Nat.choose_symm (show n - m + 1 ≤ n + 1 by omega), heq]
      rw [hsym1, hsym2] at h
      have heq2 : n - m + 1 = n + 1 - m := by omega
      rw [heq2] at h
      linarith
    have h1z : (((n + 1 - m : ℕ) : ℤ)) * ((n + 1).choose m : ℤ) =
        (n + 1 : ℤ) * (n.choose m : ℤ) := by
      exact_mod_cast h1
    have hsub : ((n + 1 - m : ℕ) : ℤ) = (n + 1 : ℤ) - (m : ℤ) := by omega
    rw [← hsub]
    exact h1z
  · by_cases hm1 : m = n + 1
    · subst hm1
      have h0 : n.choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0]
      push_cast
      ring
    · have h0a : (n + 1).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h0b : n.choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0a, h0b]
      simp

private lemma choose_mul_succ_int (n m : ℕ) :
    ((m : ℤ) + 1) * (n.choose (m + 1) : ℤ) = ((n : ℤ) - (m : ℤ)) * (n.choose m : ℤ) := by
  by_cases hm : m ≤ n
  · have hnat : (m + 1) * n.choose (m + 1) = (n - m) * n.choose m := by
      have h := Nat.choose_succ_right_eq n m
      linarith
    have hz : ((m + 1 : ℕ) : ℤ) * (n.choose (m + 1) : ℤ) =
        ((n - m : ℕ) : ℤ) * (n.choose m : ℤ) := by
      exact_mod_cast hnat
    have hsub : ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := by omega
    rw [hsub] at hz
    push_cast at hz
    exact hz
  · have h0a : n.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h0b : n.choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0a, h0b]
    simp

private lemma sum_weight_choose_sq (n m : ℕ) :
    ((m : ℤ) + 1) * ∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1 - (m : ℤ)) * (k.choose m : ℤ) ^ 2 =
      ((n : ℤ) - (m : ℤ)) ^ 2 * (n.choose m : ℤ) ^ 2 := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero, zero_sub]
    rcases m with _ | m
    · simp
    · simp [Nat.choose_zero_succ]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hrel := choose_succ_mul_sub_int n m
    have hsq : (((n + 1 : ℕ) : ℤ) - (m : ℤ)) ^ 2 * ((n + 1).choose m : ℤ) ^ 2 =
        (((n + 1 : ℤ) - (m : ℤ)) * ((n + 1).choose m : ℤ)) ^ 2 := by
      push_cast
      ring
    rw [hsq, hrel]
    ring

lemma sum_weight_choose_sq_eq (n m : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1 - (m : ℤ)) * (k.choose m : ℤ) ^ 2 =
      (n : ℤ) * ((n - 1).choose m : ℤ) * (n.choose (m + 1) : ℤ) := by
  have hm1 : ((m : ℤ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hm1
  rw [sum_weight_choose_sq]
  have h1 : ((n : ℤ) - (m : ℤ)) * (n.choose m : ℤ) = (n : ℤ) * ((n - 1).choose m : ℤ) := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa [Nat.add_sub_cancel] using choose_succ_mul_sub_int n' m
  have h2 := choose_mul_succ_int n m
  linear_combination ((n : ℤ) - (m : ℤ)) * (n.choose m : ℤ) * h1 +
    ((n : ℤ) * ((n - 1).choose m : ℤ)) * h2.symm

/-! ### Part 2: Exact recurrences for $U(n, m)$ and divisibility $n \mid R(n, j)$ -/

def U (n m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (k.choose m : ℤ) ^ 2

private lemma U_rec (n m : ℕ) :
    2 * (2 * (m : ℤ) + 3) * U n (m + 1) - ((m : ℤ) + 1) * U n m =
      (2 * (n : ℤ) - 3 * (m : ℤ) - 3) * (n.choose (m + 1) : ℤ) ^ 2 := by
  induction n with
  | zero =>
    simp [U, Nat.choose_zero_succ]
  | succ n ih =>
    have hU1 : U (n + 1) (m + 1) = U n (m + 1) + (n.choose (m + 1) : ℤ) ^ 2 :=
      Finset.sum_range_succ _ n
    have hU0 : U (n + 1) m = U n m + (n.choose m : ℤ) ^ 2 :=
      Finset.sum_range_succ _ n
    have hpas : ((n + 1).choose (m + 1) : ℤ) = (n.choose m : ℤ) + (n.choose (m + 1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ n m
    have hrel := choose_mul_succ_int n m
    rw [hU1, hU0, hpas]
    push_cast
    linear_combination ih + 2 * ((n.choose m : ℤ) + 2 * (n.choose (m + 1) : ℤ)) * hrel

def R (n j : ℕ) : ℤ :=
  (4 * (j : ℤ) + 3) * (2 * (n : ℤ) - 6 * (j : ℤ) - 6) * (n.choose (2 * j + 2) : ℤ) ^ 2 +
    ((j : ℤ) + 1) * (2 * (n : ℤ) - 6 * (j : ℤ) - 3) * (n.choose (2 * j + 1) : ℤ) ^ 2

private lemma T_rec (n j : ℕ) :
    2 * (4 * (j : ℤ) + 3) * (4 * (j : ℤ) + 5) * U n (2 * j + 2) -
      ((j : ℤ) + 1) * (2 * (j : ℤ) + 1) * U n (2 * j) = R n j := by
  have h1 := U_rec n (2 * j)
  have h2 := U_rec n (2 * j + 1)
  have heq : 2 * j + 1 + 1 = 2 * j + 2 := by omega
  rw [heq] at h2
  push_cast at h1 h2
  unfold R
  linear_combination (4 * (j : ℤ) + 3) * h2 + ((j : ℤ) + 1) * h1

lemma U_eq_zero_of_le (n m : ℕ) (hnm : n ≤ m) : U n m = 0 := by
  unfold U
  apply Finset.sum_eq_zero
  intro k hk
  have hkm : k < m := lt_of_lt_of_le (Finset.mem_range.mp hk) hnm
  rw [Nat.choose_eq_zero_of_lt hkm]
  simp

private lemma dvd_mul_choose_linear (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (n : ℤ) ∣ (2 * (n : ℤ) - 3 * (m : ℤ)) * (n.choose m : ℤ) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hnat : (n' + 1) * n'.choose m' = (n' + 1).choose (m' + 1) * (m' + 1) :=
    Nat.add_one_mul_choose_eq n' m'
  have hz : ((n' + 1 : ℕ) : ℤ) * (n'.choose m' : ℤ) =
      ((n' + 1).choose (m' + 1) : ℤ) * ((m' + 1 : ℕ) : ℤ) := by
    exact_mod_cast hnat
  refine ⟨2 * ((n' + 1).choose (m' + 1) : ℤ) - 3 * (n'.choose m' : ℤ), ?_⟩
  push_cast at hz ⊢
  linear_combination 3 * hz

lemma R_dvd (n j : ℕ) (hn : 1 ≤ n) : (n : ℤ) ∣ R n j := by
  unfold R
  have h1 : (n : ℤ) ∣ (2 * (n : ℤ) - 6 * (j : ℤ) - 6) * (n.choose (2 * j + 2) : ℤ) := by
    have h := dvd_mul_choose_linear n (2 * j + 2) hn (by omega)
    have heq : 2 * (n : ℤ) - 3 * ((2 * j + 2 : ℕ) : ℤ) = 2 * (n : ℤ) - 6 * (j : ℤ) - 6 := by
      push_cast; ring
    rwa [heq] at h
  have h2 : (n : ℤ) ∣ (2 * (n : ℤ) - 6 * (j : ℤ) - 3) * (n.choose (2 * j + 1) : ℤ) := by
    have h := dvd_mul_choose_linear n (2 * j + 1) hn (by omega)
    have heq : 2 * (n : ℤ) - 3 * ((2 * j + 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 6 * (j : ℤ) - 3 := by
      push_cast; ring
    rwa [heq] at h
  have hd1 : (n : ℤ) ∣ (4 * (j : ℤ) + 3) * (2 * (n : ℤ) - 6 * (j : ℤ) - 6) *
      (n.choose (2 * j + 2) : ℤ) ^ 2 := by
    rcases h1 with ⟨q, hq⟩
    refine ⟨(4 * (j : ℤ) + 3) * q * (n.choose (2 * j + 2) : ℤ), ?_⟩
    linear_combination (4 * (j : ℤ) + 3) * (n.choose (2 * j + 2) : ℤ) * hq
  have hd2 : (n : ℤ) ∣ ((j : ℤ) + 1) * (2 * (n : ℤ) - 6 * (j : ℤ) - 3) *
      (n.choose (2 * j + 1) : ℤ) ^ 2 := by
    rcases h2 with ⟨q, hq⟩
    refine ⟨((j : ℤ) + 1) * q * (n.choose (2 * j + 1) : ℤ), ?_⟩
    linear_combination ((j : ℤ) + 1) * (n.choose (2 * j + 1) : ℤ) * hq
  exact dvd_add hd1 hd2

/-! ### Part 3: Summation by parts with recursive sequence $c(j)$ -/

def c : ℕ → ℚ
  | 0 => 7
  | j + 1 =>
    ((20 * ((j + 1 : ℕ) : ℚ) + 7) * (-4 : ℚ) ^ (j + 1) *
        (((2 * (j + 1)).choose (j + 1) : ℕ) : ℚ) ^ 2 +
      2 * (4 * (j : ℚ) + 3) * (4 * (j : ℚ) + 5) * c j) /
      (((j + 2 : ℕ) : ℚ) * (2 * (j : ℚ) + 3))

private lemma c_rec (j : ℕ) :
    ((j : ℚ) + 2) * (2 * (j : ℚ) + 3) * c (j + 1) -
      2 * (4 * (j : ℚ) + 3) * (4 * (j : ℚ) + 5) * c j =
      (20 * ((j + 1 : ℕ) : ℚ) + 7) * (-4 : ℚ) ^ (j + 1) *
        (((2 * (j + 1)).choose (j + 1) : ℕ) : ℚ) ^ 2 := by
  have hden : ((j + 2 : ℕ) : ℚ) * (2 * (j : ℚ) + 3) ≠ 0 := by positivity
  simp only [c]
  have hcast : ((j + 2 : ℕ) : ℚ) = (j : ℚ) + 2 := by push_cast; ring
  rw [← hcast]
  field_simp [hden]
  ring

lemma sum_P2_parts (n h : ℕ) :
    ∑ j ∈ Finset.range (h + 1),
        (20 * (j : ℚ) + 7) * (-4 : ℚ) ^ j * (((2 * j).choose j : ℕ) : ℚ) ^ 2 *
          (U n (2 * j) : ℚ) =
      2 * (4 * (h : ℚ) + 3) * (4 * (h : ℚ) + 5) * c h * (U n (2 * h + 2) : ℚ) -
        ∑ j ∈ Finset.range (h + 1), c j * (R n j : ℚ) := by
  induction h with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add,
      pow_zero, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one, c]
    have hT : (2 * 3 * 5 : ℚ) * (U n 2 : ℚ) - (U n 0 : ℚ) = (R n 0 : ℚ) := by
      have h0 := T_rec n 0
      have h0q : ((2 * (4 * (0 : ℤ) + 3) * (4 * (0 : ℤ) + 5) * U n (2 * 0 + 2) -
          ((0 : ℤ) + 1) * (2 * (0 : ℤ) + 1) * U n (2 * 0) : ℤ) : ℚ) = (R n 0 : ℚ) := by
        exact_mod_cast h0
      push_cast at h0q
      linarith
    linear_combination -7 * hT
  | succ h ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j => c j * (R n j : ℚ)) (h + 1)]
    have hc := c_rec h
    have hT : (2 * (4 * ((h + 1 : ℕ) : ℚ) + 3) * (4 * ((h + 1 : ℕ) : ℚ) + 5) *
          (U n (2 * (h + 1) + 2) : ℚ) -
        (((h + 1 : ℕ) : ℚ) + 1) * (2 * ((h + 1 : ℕ) : ℚ) + 1) * (U n (2 * (h + 1)) : ℚ)) =
        (R n (h + 1) : ℚ) := by
      exact_mod_cast T_rec n (h + 1)
    have h2h : 2 * (h + 1) = 2 * h + 2 := by omega
    rw [h2h] at hT ⊢
    push_cast at hc hT ⊢
    linear_combination (U n (2 * h + 2) : ℚ) * hc.symm - c (h + 1) * hT

/-! ### Part 4: Half-integer Pochhammer $(1/2)_m$ and exact WZ pair $(F_{d1}, G_{d1})$ -/

def pochHalfNat (n : ℕ) : ℚ :=
  ∏ i ∈ Finset.range n, ((2 * (i : ℚ) + 1) / 2)

lemma pochHalfNat_zero : pochHalfNat 0 = 1 := by
  simp [pochHalfNat]

lemma pochHalfNat_succ (n : ℕ) :
    pochHalfNat (n + 1) = ((2 * (n : ℚ) + 1) / 2) * pochHalfNat n := by
  unfold pochHalfNat
  rw [Finset.prod_range_succ, mul_comm]

lemma pochHalfNat_pos (n : ℕ) : 0 < pochHalfNat n := by
  induction n with
  | zero => rw [pochHalfNat_zero]; norm_num
  | succ n ih => rw [pochHalfNat_succ]; positivity

lemma pochHalfNat_ne_zero (n : ℕ) : pochHalfNat n ≠ 0 :=
  (pochHalfNat_pos n).ne'

lemma pochHalfNat_eq_choose (n : ℕ) :
    pochHalfNat n = (((2 * n).choose n : ℕ) : ℚ) * (n.factorial : ℚ) / (4 : ℚ) ^ n := by
  induction n with
  | zero => simp [pochHalfNat]
  | succ n ih =>
    rw [pochHalfNat_succ, ih]
    have hch : (n + 1) * (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
      have h1 := Nat.add_one_mul_choose_eq (2 * n + 1) n
      have h2 := Nat.add_one_mul_choose_eq (2 * n) n
      have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
        rw [← Nat.choose_symm (show n ≤ 2 * n + 1 by omega)]
        have : 2 * n + 1 - n = n + 1 := by omega
        rw [this]
      rw [hsym] at h2
      have h2n2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      rw [h2n2]
      apply Nat.eq_of_mul_eq_mul_left (show 0 < n + 1 by omega)
      nlinarith
    have hchq : ((n : ℚ) + 1) * (((2 * (n + 1)).choose (n + 1) : ℕ) : ℚ) =
        2 * (2 * (n : ℚ) + 1) * (((2 * n).choose n : ℕ) : ℚ) := by
      exact_mod_cast hch
    have hfac : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac, pow_succ]
    calc
      (2 * (n : ℚ) + 1) / 2 * ((((2 * n).choose n : ℕ) : ℚ) * (n.factorial : ℚ) / (4 : ℚ) ^ n)
          = (2 * (2 * (n : ℚ) + 1) * (((2 * n).choose n : ℕ) : ℚ)) * (n.factorial : ℚ) /
              ((4 : ℚ) ^ n * 4) := by ring
      _ = (((n : ℚ) + 1) * (((2 * (n + 1)).choose (n + 1) : ℕ) : ℚ)) * (n.factorial : ℚ) /
              ((4 : ℚ) ^ n * 4) := by rw [← hchq]
      _ = (((2 * (n + 1)).choose (n + 1) : ℕ) : ℚ) * (((n : ℚ) + 1) * (n.factorial : ℚ)) /
              ((4 : ℚ) ^ n * 4) := by ring

lemma pochHalfNat_add (a b : ℕ) :
    pochHalfNat (a + b) =
      pochHalfNat a * ∏ i ∈ Finset.range b, ((a : ℚ) + (i : ℚ) + 1 / 2) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, pochHalfNat_succ, ih, Finset.prod_range_succ]
    push_cast
    ring

def pochHalf (m : ℤ) : ℚ :=
  if 0 ≤ m then pochHalfNat m.toNat
  else (-1 : ℚ) ^ (-m).toNat / pochHalfNat (-m).toNat

lemma pochHalf_natCast (n : ℕ) : pochHalf (n : ℤ) = pochHalfNat n := by
  simp [pochHalf]

lemma pochHalf_neg_natCast (n : ℕ) :
    pochHalf (-(n : ℤ)) = (-1 : ℚ) ^ n / pochHalfNat n := by
  rcases n with _ | n
  · simp [pochHalf, pochHalfNat_zero]
  · have hneg : ¬ (0 ≤ -((n + 1 : ℕ) : ℤ)) := by omega
    simp only [pochHalf, hneg, ↓reduceIte, neg_neg, Int.toNat_natCast]

lemma pochHalf_ne_zero (m : ℤ) : pochHalf m ≠ 0 := by
  unfold pochHalf
  split_ifs
  · exact pochHalfNat_ne_zero _
  · exact div_ne_zero (pow_ne_zero _ (by norm_num)) (pochHalfNat_ne_zero _)

lemma pochHalf_add_one (m : ℤ) :
    pochHalf (m + 1) = ((m : ℚ) + 1 / 2) * pochHalf m := by
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      pochHalf_natCast, pochHalf_natCast, pochHalfNat_succ]
    push_cast
    ring
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
    subst hk
    have h1 : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
    rw [h1, pochHalf_neg_natCast, pochHalf_neg_natCast, pochHalfNat_succ, pow_succ]
    have hpne : pochHalfNat k ≠ 0 := pochHalfNat_ne_zero k
    have h2k : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hpne, h2k]
    ring

def M (j : ℕ) : ℚ :=
  (((4 * j + 1).choose (2 * j) : ℕ) : ℚ) / (2 * ((j : ℚ) + 1))

def Hd1 (r k : ℕ) : ℚ :=
  (-16 : ℚ) ^ r * (-1 : ℚ) ^ k * (pochHalf r) ^ 2 * pochHalf ((r : ℤ) - (k : ℤ)) *
      (pochHalf k) ^ 2 /
    ((r.factorial : ℚ) * pochHalf ((2 * r + 1 + k : ℕ) : ℤ))

def Fd1 (r k : ℕ) : ℚ :=
  (20 * (r : ℚ) - 2 * (k : ℚ) + 7) * Hd1 r k

def Gd1 (r k : ℕ) : ℚ :=
  16 * (2 * (r : ℚ) + 1) ^ 2 / (4 * (r : ℚ) + 2 * (k : ℚ) + 3) * Hd1 r k

private def Gd1Shift (r k : ℕ) : ℚ :=
  if r = 0 then 0 else Gd1 (r - 1) k

lemma Hd1_zero_k (k : ℕ) : Hd1 0 k = 2 / (2 * (k : ℚ) + 1) := by
  unfold Hd1
  have hp0 : pochHalf 0 = 1 := by simp [pochHalf, pochHalfNat_zero]
  simp only [Nat.cast_zero, pow_zero, one_mul, pochHalf_natCast, hp0, one_pow,
    zero_sub, pochHalf_neg_natCast, Nat.factorial_zero, Nat.cast_one, mul_zero, zero_add]
  have h1 : pochHalfNat (1 + k) = ((2 * (k : ℚ) + 1) / 2) * pochHalfNat k := by
    rw [show 1 + k = k + 1 by omega, pochHalfNat_succ]
  rw [h1]
  have hpne := pochHalfNat_ne_zero k
  have h2k : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hpne, h2k]
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma wz_identity (r k : ℕ) :
    Fd1 r (k + 1) - Fd1 r k = Gd1Shift r k - Gd1Shift (r + 1) k := by
  rcases r with _ | r
  · simp only [Gd1Shift, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel, zero_sub]
    unfold Fd1 Gd1
    rw [Hd1_zero_k (k + 1), Hd1_zero_k k]
    have h1 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (k : ℚ) + 3) ≠ 0 := by positivity
    push_cast
    field_simp [h1, h2]
    ring
  · simp only [Gd1Shift, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    unfold Fd1 Gd1 Hd1
    set A := pochHalf (r : ℤ)
    set B := pochHalf ((r : ℤ) - (k : ℤ))
    set C := pochHalf (k : ℤ)
    set D := pochHalf ((2 * r + 1 + k : ℕ) : ℤ)
    have hA : A ≠ 0 := pochHalf_ne_zero _
    have hB : B ≠ 0 := pochHalf_ne_zero _
    have hC : C ≠ 0 := pochHalf_ne_zero _
    have hD : D ≠ 0 := pochHalf_ne_zero _
    have hfac : ((r + 1).factorial : ℚ) = ((r : ℚ) + 1) * (r.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hAr1 : pochHalf ((r + 1 : ℕ) : ℤ) = ((r : ℚ) + 1 / 2) * A := by
      rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by omega, pochHalf_add_one]
      change (((r : ℤ) : ℚ) + 1 / 2) * A = _
      push_cast; ring
    have hCk1 : pochHalf ((k + 1 : ℕ) : ℤ) = ((k : ℚ) + 1 / 2) * C := by
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, pochHalf_add_one]
      change (((k : ℤ) : ℚ) + 1 / 2) * C = _
      push_cast; ring
    have hBr1k : pochHalf (((r + 1 : ℕ) : ℤ) - (k : ℤ)) = ((r : ℚ) - (k : ℚ) + 1 / 2) * B := by
      rw [show (((r + 1 : ℕ) : ℤ) - (k : ℤ)) = ((r : ℤ) - (k : ℤ)) + 1 by omega, pochHalf_add_one]
      change ((((r : ℤ) - (k : ℤ) : ℤ) : ℚ) + 1 / 2) * B = _
      push_cast; ring
    have hBr1k1 : pochHalf (((r + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) = B := by
      congr 1; omega
    have hD2 : pochHalf ((2 * (r + 1) + 1 + k : ℕ) : ℤ) =
        ((2 * (r : ℚ) + (k : ℚ) + 5 / 2)) * ((2 * (r : ℚ) + (k : ℚ) + 3 / 2)) * D := by
      have hstep1 : ((2 * (r + 1) + 1 + k : ℕ) : ℤ) =
          (((2 * r + 1 + k : ℕ) : ℤ) + 1) + 1 := by omega
      rw [hstep1, pochHalf_add_one, pochHalf_add_one]
      change (((((2 * r + 1 + k : ℕ) : ℤ) + 1 : ℤ) : ℚ) + 1 / 2) *
          (((((2 * r + 1 + k : ℕ) : ℤ) : ℚ) + 1 / 2) * D) = _
      push_cast; ring
    have hD3 : pochHalf ((2 * (r + 1) + 1 + (k + 1) : ℕ) : ℤ) =
        ((2 * (r : ℚ) + (k : ℚ) + 7 / 2)) * ((2 * (r : ℚ) + (k : ℚ) + 5 / 2)) *
          ((2 * (r : ℚ) + (k : ℚ) + 3 / 2)) * D := by
      have hstep1 : ((2 * (r + 1) + 1 + (k + 1) : ℕ) : ℤ) =
          ((2 * (r + 1) + 1 + k : ℕ) : ℤ) + 1 := by omega
      rw [hstep1, pochHalf_add_one, hD2]
      push_cast; ring
    rw [hAr1, hCk1, hBr1k, hBr1k1, hD2, hD3, hfac, pow_succ (-16 : ℚ) r, pow_succ (-1 : ℚ) k]
    have hd1 : (r : ℚ) + 1 ≠ 0 := by positivity
    have hd2 : 4 * (r : ℚ) + 2 * (k : ℚ) + 3 ≠ 0 := by positivity
    have hd3 : 4 * (r : ℚ) + 2 * (k : ℚ) + 7 ≠ 0 := by positivity
    have hd4 : 2 * (r : ℚ) + (k : ℚ) + 3 / 2 ≠ 0 := by positivity
    have hd5 : 2 * (r : ℚ) + (k : ℚ) + 5 / 2 ≠ 0 := by positivity
    have hd6 : 2 * (r : ℚ) + (k : ℚ) + 7 / 2 ≠ 0 := by positivity
    push_cast
    field_simp [hA, hB, hC, hD, hfac_ne, hd1, hd2, hd3, hd4, hd5, hd6]
    ring

lemma wz_rectangle (j K : ℕ) :
    ∑ r ∈ Finset.range (j + 1), Fd1 r 0 =
      ∑ r ∈ Finset.range (j + 1), Fd1 r K + ∑ k ∈ Finset.range K, Gd1 j k := by
  have hL : ∑ r ∈ Finset.range (j + 1), ∑ k ∈ Finset.range K, (Fd1 r (k + 1) - Fd1 r k) =
      ∑ r ∈ Finset.range (j + 1), Fd1 r K - ∑ r ∈ Finset.range (j + 1), Fd1 r 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro r _
    exact Finset.sum_range_sub (fun k => Fd1 r k) K
  have hR : ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range (j + 1),
        (Gd1Shift r k - Gd1Shift (r + 1) k) =
      -∑ k ∈ Finset.range K, Gd1 j k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.sum_range_sub' (fun r => Gd1Shift r k) (j + 1)]
    simp [Gd1Shift]
  have hcomm : ∑ r ∈ Finset.range (j + 1), ∑ k ∈ Finset.range K, (Fd1 r (k + 1) - Fd1 r k) =
      ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range (j + 1), (Gd1Shift r k - Gd1Shift (r + 1) k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro k _
    refine Finset.sum_congr rfl ?_
    intro r _
    exact wz_identity r k
  rw [hL, hR] at hcomm
  linarith

private lemma choose_4j5_rel (j : ℕ) :
    (j + 1) * (2 * j + 3) * (4 * j + 5).choose (2 * j + 2) =
      2 * (4 * j + 3) * (4 * j + 5) * (4 * j + 1).choose (2 * j) := by
  have hfac1 := Nat.choose_mul_factorial_mul_factorial (show 2 * j + 2 ≤ 4 * j + 5 by omega)
  have hfac2 := Nat.choose_mul_factorial_mul_factorial (show 2 * j ≤ 4 * j + 1 by omega)
  have hs1 : 4 * j + 5 - (2 * j + 2) = 2 * j + 3 := by omega
  have hs2 : 4 * j + 1 - 2 * j = 2 * j + 1 := by omega
  rw [hs1] at hfac1
  rw [hs2] at hfac2
  have hf_pos : 0 < (2 * j).factorial * (2 * j + 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hf_pos
  have hf4 : (4 * j + 5).factorial =
      (4 * j + 5) * (4 * j + 4) * (4 * j + 3) * (4 * j + 2) * (4 * j + 1).factorial := by
    simp only [Nat.factorial_succ]
    ring
  have hf2a : (2 * j + 2).factorial = (2 * j + 2) * (2 * j + 1) * (2 * j).factorial := by
    simp only [Nat.factorial_succ]
    ring
  have hf2b : (2 * j + 3).factorial = (2 * j + 3) * (2 * j + 2) * (2 * j + 1).factorial := by
    simp only [Nat.factorial_succ]
    ring
  have hmul : (2 * j + 2) * (2 * j + 1) * (2 * j + 3) * (2 * j + 2) *
      ((4 * j + 5).choose (2 * j + 2) * ((2 * j).factorial * (2 * j + 1).factorial)) =
      (4 * j + 5) * (4 * j + 4) * (4 * j + 3) * (4 * j + 2) *
      ((4 * j + 1).choose (2 * j) * ((2 * j).factorial * (2 * j + 1).factorial)) := by
    calc
      (2 * j + 2) * (2 * j + 1) * (2 * j + 3) * (2 * j + 2) *
          ((4 * j + 5).choose (2 * j + 2) * ((2 * j).factorial * (2 * j + 1).factorial))
          = (4 * j + 5).choose (2 * j + 2) *
              ((2 * j + 2) * (2 * j + 1) * (2 * j).factorial) *
              ((2 * j + 3) * (2 * j + 2) * (2 * j + 1).factorial) := by ring
      _ = (4 * j + 5).choose (2 * j + 2) * (2 * j + 2).factorial * (2 * j + 3).factorial := by
            rw [← hf2a, ← hf2b]
      _ = (4 * j + 5).factorial := hfac1
      _ = (4 * j + 5) * (4 * j + 4) * (4 * j + 3) * (4 * j + 2) * (4 * j + 1).factorial := hf4
      _ = (4 * j + 5) * (4 * j + 4) * (4 * j + 3) * (4 * j + 2) *
            ((4 * j + 1).choose (2 * j) * (2 * j).factorial * (2 * j + 1).factorial) := by
            rw [← hfac2]
      _ = (4 * j + 5) * (4 * j + 4) * (4 * j + 3) * (4 * j + 2) *
            ((4 * j + 1).choose (2 * j) * ((2 * j).factorial * (2 * j + 1).factorial)) := by ring
  have hpos2 : 0 < 4 * (j + 1) * (2 * j + 1) := by positivity
  apply Nat.eq_of_mul_eq_mul_left hpos2
  have hL : 4 * (j + 1) * (2 * j + 1) *
      ((j + 1) * (2 * j + 3) * (4 * j + 5).choose (2 * j + 2) *
        ((2 * j).factorial * (2 * j + 1).factorial)) =
      (2 * j + 2) * (2 * j + 1) * (2 * j + 3) * (2 * j + 2) *
      ((4 * j + 5).choose (2 * j + 2) * ((2 * j).factorial * (2 * j + 1).factorial)) := by ring
  have hR : 4 * (j + 1) * (2 * j + 1) *
      (2 * (4 * j + 3) * (4 * j + 5) * (4 * j + 1).choose (2 * j) *
        ((2 * j).factorial * (2 * j + 1).factorial)) =
      (4 * j + 5) * (4 * j + 4) * (4 * j + 3) * (4 * j + 2) *
      ((4 * j + 1).choose (2 * j) * ((2 * j).factorial * (2 * j + 1).factorial)) := by ring
  rw [hL, hR]
  exact hmul

private lemma Hd1_r_zero (r : ℕ) :
    M r * Hd1 r 0 =
      (-4 : ℚ) ^ r * (((2 * r).choose r : ℕ) : ℚ) ^ 2 / (((r : ℚ) + 1) * (2 * (r : ℚ) + 1)) := by
  unfold M Hd1
  have hp0 : pochHalf 0 = 1 := by simp [pochHalf, pochHalfNat_zero]
  simp only [Nat.cast_zero, pow_zero, mul_one, sub_zero, add_zero, pochHalf_natCast, hp0, one_pow]
  rw [pochHalfNat_eq_choose r, pochHalfNat_eq_choose (2 * r + 1)]
  have hch_r : ((2 * r).choose r : ℚ) * (r.factorial : ℚ) ^ 2 = ((2 * r).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
    have hs : 2 * r - r = r := by omega
    rw [hs] at h
    have hq : (((2 * r).choose r * r.factorial * r.factorial : ℕ) : ℚ) = ((2 * r).factorial : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    linarith
  have hch_2r : (((2 * (2 * r + 1)).choose (2 * r + 1) : ℕ) : ℚ) =
      2 * (((4 * r + 1).choose (2 * r) : ℕ) : ℚ) := by
    have h := Nat.add_one_mul_choose_eq (4 * r + 1) (2 * r)
    have h2 : 2 * (2 * r + 1) = 4 * r + 1 + 1 := by omega
    rw [h2]
    have hq : (((4 * r + 1 + 1) * (4 * r + 1).choose (2 * r) : ℕ) : ℚ) =
        (((4 * r + 1 + 1).choose (2 * r + 1) * (2 * r + 1) : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    have hne : (2 * (r : ℚ) + 1) ≠ 0 := by positivity
    apply mul_right_cancel₀ hne
    linarith
  have hfac_2r : (((2 * r + 1).factorial : ℕ) : ℚ) =
      (2 * (r : ℚ) + 1) * ((2 * r).factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hch_2r, hfac_2r]
  have h1 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h3 : (((4 * r + 1).choose (2 * r) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h4 : (r : ℚ) + 1 ≠ 0 := by positivity
  have h5 : 2 * (r : ℚ) + 1 ≠ 0 := by positivity
  have h6 : (4 : ℚ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have h7 : (4 : ℚ) ^ (2 * r + 1) ≠ 0 := pow_ne_zero (2 * r + 1) (by norm_num)
  have h4eq : (-16 : ℚ) ^ r * (4 : ℚ) ^ (r * 2) = (-4 : ℚ) ^ r * (4 : ℚ) ^ (r * 3) := by
    have h16 : (-16 : ℚ) ^ r = (-4 : ℚ) ^ r * (4 : ℚ) ^ r := by
      rw [← mul_pow]; norm_num
    rw [h16, mul_assoc, ← pow_add, show r + r * 2 = r * 3 by ring]
  rw [← hch_r]
  field_simp [h1, h3, h4, h5, h6, h7]
  linear_combination 4 * (((2 * r).choose r : ℕ) : ℚ) ^ 2 * h4eq

lemma c_eq_sum_Fd1 (j : ℕ) :
    c j = M j * ∑ r ∈ Finset.range (j + 1), Fd1 r 0 := by
  induction j with
  | zero =>
    simp only [c, M, Nat.cast_zero, mul_zero, zero_add, Nat.choose_zero_right, Nat.cast_one,
      Finset.range_one, Finset.sum_singleton, Fd1, Hd1_zero_k]
    norm_num
  | succ j ih =>
    have hrec := c_rec j
    have hden : ((j : ℚ) + 2) * (2 * (j : ℚ) + 3) ≠ 0 := by positivity
    have hchq : ((j : ℚ) + 1) * (2 * (j : ℚ) + 3) * (((4 * j + 5).choose (2 * j + 2) : ℕ) : ℚ) =
        2 * (4 * (j : ℚ) + 3) * (4 * (j : ℚ) + 5) * (((4 * j + 1).choose (2 * j) : ℕ) : ℚ) := by
      have h := choose_4j5_rel j
      have hq : (((j + 1) * (2 * j + 3) * (4 * j + 5).choose (2 * j + 2) : ℕ) : ℚ) =
          ((2 * (4 * j + 3) * (4 * j + 5) * (4 * j + 1).choose (2 * j) : ℕ) : ℚ) := by
        exact_mod_cast h
      push_cast at hq
      exact hq
    have hFd : M (j + 1) * Fd1 (j + 1) 0 =
        (20 * ((j + 1 : ℕ) : ℚ) + 7) * (-4 : ℚ) ^ (j + 1) *
          (((2 * (j + 1)).choose (j + 1) : ℕ) : ℚ) ^ 2 /
          (((j : ℚ) + 2) * (2 * (j : ℚ) + 3)) := by
      unfold Fd1
      have h := Hd1_r_zero (j + 1)
      push_cast at h ⊢
      calc
        M (j + 1) * ((20 * ((j : ℚ) + 1) - 2 * 0 + 7) * Hd1 (j + 1) 0)
            = (20 * ((j : ℚ) + 1) + 7) * (M (j + 1) * Hd1 (j + 1) 0) := by ring
        _ = (20 * ((j : ℚ) + 1) + 7) *
              ((-4 : ℚ) ^ (j + 1) * (((2 * (j + 1)).choose (j + 1) : ℕ) : ℚ) ^ 2 /
                (((j : ℚ) + 1 + 1) * (2 * ((j : ℚ) + 1) + 1))) := by rw [h]
        _ = (20 * ((j : ℚ) + 1) + 7) * (-4 : ℚ) ^ (j + 1) *
              (((2 * (j + 1)).choose (j + 1) : ℕ) : ℚ) ^ 2 /
              (((j : ℚ) + 2) * (2 * (j : ℚ) + 3)) := by ring
    rw [Finset.sum_range_succ, mul_add, hFd]
    apply mul_left_cancel₀ hden
    have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
    have hj2 : (j : ℚ) + 2 ≠ 0 := by positivity
    have hlhs : ((j : ℚ) + 2) * (2 * (j : ℚ) + 3) * c (j + 1) =
        2 * (4 * (j : ℚ) + 3) * (4 * (j : ℚ) + 5) * c j +
          (20 * ((j + 1 : ℕ) : ℚ) + 7) * (-4 : ℚ) ^ (j + 1) *
            (((2 * (j + 1)).choose (j + 1) : ℕ) : ℚ) ^ 2 := by linarith
    have hcoeff : 2 * (4 * (j : ℚ) + 3) * (4 * (j : ℚ) + 5) * M j =
        ((j : ℚ) + 2) * (2 * (j : ℚ) + 3) * M (j + 1) := by
      unfold M
      have h4j : 4 * (j + 1) + 1 = 4 * j + 5 := by omega
      have h2j : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [h4j, h2j]
      have hcast : (((j + 1 : ℕ) : ℚ) + 1) = (j : ℚ) + 2 := by push_cast; ring
      rw [hcast]
      field_simp [hj1, hj2]
      linear_combination hchq.symm
    rw [hlhs, ih]
    rw [mul_add (((j : ℚ) + 2) * (2 * (j : ℚ) + 3)), mul_div_cancel₀ _ hden]
    linear_combination (∑ r ∈ Finset.range (j + 1), Fd1 r 0) * hcoeff


end Oeis179524Conj4
