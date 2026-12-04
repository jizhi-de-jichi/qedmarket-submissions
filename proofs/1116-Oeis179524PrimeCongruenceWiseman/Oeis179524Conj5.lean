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
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Wilson
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Elementary WZ proof of OEIS A179524 `conjecture5`

We prove that for every odd prime $p$,
$$\sum_{k=0}^{p-1} (20k + 17) a(k) \equiv p \left(10 \left(\frac{-1}{p}\right) + 7\right) \pmod{p^2},$$
where $a(k) = \sum_{j=0}^k (-4)^j \binom{k}{j}^2 \binom{k-j}{j}^2$.

The proof splits $20k + 17 = 10(2k + 1 - 2j) + (20j + 7)$ after rewriting
$\binom{k}{j}\binom{k-j}{j} = \binom{k}{2j}\binom{2j}{j}$:
1. The first sum $P_1(p)$ telescopes exactly to
   $10 p \sum_{j=0}^h (-4)^j \binom{2j}{j}^2 \binom{p-1}{2j}\binom{p}{2j+1}
   \equiv 10 p \left(\frac{-1}{p}\right) \pmod{p^2}$.
2. The second sum $P_2(p)$ transforms via an exact two-step recurrence for
   $U(n, m) = \sum_{k=0}^{n-1} \binom{k}{m}^2$ and summation by parts into
   $p \binom{2p-1}{p-1} \cdot \frac{1}{2} \sum_{r=0}^h F_{d1}(r, 0)$ modulo $p^2$.
3. Applying the exact WZ identity $F_{d1}(r, k+1) - F_{d1}(r, k) = G_{d1}(r-1, k) - G_{d1}(r, k)$
   over $0 \le r, k \le h$ reduces $\frac{1}{2}\sum_{r=0}^h F_{d1}(r, 0) \pmod p$ to two
   boundary contributions congruent to $3$ and $4$ modulo $p$ via Wilson's theorem and Fermat's
   little theorem, yielding $P_2(p) \equiv 7p \pmod{p^2}$.
-/

namespace Oeis179524Conj5

/-! ### Part 1: Elementary binomial and telescoping identities -/

private lemma choose_mul_choose_sub (k j : ℕ) :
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
    have h1z : (((n + 1 - m : ℕ) : ℤ)) * ((n + 1).choose m : ℤ) = (n + 1 : ℤ) * (n.choose m : ℤ) := by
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
    have hz : ((m + 1 : ℕ) : ℤ) * (n.choose (m + 1) : ℤ) = ((n - m : ℕ) : ℤ) * (n.choose m : ℤ) := by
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

private lemma sum_weight_choose_sq_eq (n m : ℕ) (hn : 1 ≤ n) :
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

/-! ### Part 2: Exact recurrences for $U(n, m) = \sum_{k=0}^{n-1} \binom{k}{m}^2$ -/

private def U (n m : ℕ) : ℤ :=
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

private def R (n j : ℕ) : ℤ :=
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

private lemma U_eq_zero_of_le (n m : ℕ) (hnm : n ≤ m) : U n m = 0 := by
  unfold U
  apply Finset.sum_eq_zero
  intro k hk
  have hkm : k < m := lt_of_lt_of_le (Finset.mem_range.mp hk) hnm
  rw [Nat.choose_eq_zero_of_lt hkm]
  simp

/-! ### Part 3: Summation by parts with recursive sequence $c(j)$ -/

private def c : ℕ → ℚ
  | 0 => 7
  | j + 1 =>
    ((20 * ((j + 1 : ℕ) : ℚ) + 7) * (-4 : ℚ) ^ (j + 1) * (((2 * (j + 1)).choose (j + 1) : ℕ) : ℚ) ^ 2 +
      2 * (4 * (j : ℚ) + 3) * (4 * (j : ℚ) + 5) * c j) /
      (((j + 2 : ℕ) : ℚ) * (2 * (j : ℚ) + 3))

private lemma c_rec (j : ℕ) :
    ((j : ℚ) + 2) * (2 * (j : ℚ) + 3) * c (j + 1) -
      2 * (4 * (j : ℚ) + 3) * (4 * (j : ℚ) + 5) * c j =
      (20 * ((j + 1 : ℕ) : ℚ) + 7) * (-4 : ℚ) ^ (j + 1) * (((2 * (j + 1)).choose (j + 1) : ℕ) : ℚ) ^ 2 := by
  have hden : ((j + 2 : ℕ) : ℚ) * (2 * (j : ℚ) + 3) ≠ 0 := by positivity
  simp only [c]
  have hcast : ((j + 2 : ℕ) : ℚ) = (j : ℚ) + 2 := by push_cast; ring
  rw [← hcast]
  field_simp [hden]
  ring

private lemma sum_P2_parts (n h : ℕ) :
    ∑ j ∈ Finset.range (h + 1),
        (20 * (j : ℚ) + 7) * (-4 : ℚ) ^ j * (((2 * j).choose j : ℕ) : ℚ) ^ 2 * (U n (2 * j) : ℚ) =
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
    have hT : (2 * (4 * ((h + 1 : ℕ) : ℚ) + 3) * (4 * ((h + 1 : ℕ) : ℚ) + 5) * (U n (2 * (h + 1) + 2) : ℚ) -
        (((h + 1 : ℕ) : ℚ) + 1) * (2 * ((h + 1 : ℕ) : ℚ) + 1) * (U n (2 * (h + 1)) : ℚ)) =
        (R n (h + 1) : ℚ) := by
      exact_mod_cast T_rec n (h + 1)
    have h2h : 2 * (h + 1) = 2 * h + 2 := by omega
    rw [h2h] at hT ⊢
    push_cast at hc hT ⊢
    linear_combination (U n (2 * h + 2) : ℚ) * hc.symm - c (h + 1) * hT

/-! ### Part 4: Signed half-integer Pochhammer $(1/2)_m$ and exact WZ pair $(F_{d1}, G_{d1})$ -/

private def pochHalfNat (n : ℕ) : ℚ :=
  ∏ i ∈ Finset.range n, ((2 * (i : ℚ) + 1) / 2)

private lemma pochHalfNat_zero : pochHalfNat 0 = 1 := by
  simp [pochHalfNat]

private lemma pochHalfNat_succ (n : ℕ) :
    pochHalfNat (n + 1) = ((2 * (n : ℚ) + 1) / 2) * pochHalfNat n := by
  unfold pochHalfNat
  rw [Finset.prod_range_succ, mul_comm]

private lemma pochHalfNat_ne_zero (n : ℕ) : pochHalfNat n ≠ 0 := by
  unfold pochHalfNat
  rw [Finset.prod_ne_zero_iff]
  intro i _
  positivity

private lemma pochHalfNat_eq_choose (n : ℕ) :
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
          = (2 * (2 * (n : ℚ) + 1) * (((2 * n).choose n : ℕ) : ℚ)) * (n.factorial : ℚ) / ((4 : ℚ) ^ n * 4) := by
            ring
      _ = (((n : ℚ) + 1) * (((2 * (n + 1)).choose (n + 1) : ℕ) : ℚ)) * (n.factorial : ℚ) / ((4 : ℚ) ^ n * 4) := by
            rw [← hchq]
      _ = (((2 * (n + 1)).choose (n + 1) : ℕ) : ℚ) * (((n : ℚ) + 1) * (n.factorial : ℚ)) / ((4 : ℚ) ^ n * 4) := by
            ring

private def pochHalf (m : ℤ) : ℚ :=
  if 0 ≤ m then pochHalfNat m.toNat
  else (-1 : ℚ) ^ (-m).toNat / pochHalfNat (-m).toNat

private lemma pochHalf_natCast (n : ℕ) : pochHalf (n : ℤ) = pochHalfNat n := by
  simp [pochHalf]

private lemma pochHalf_neg_natCast (n : ℕ) :
    pochHalf (-(n : ℤ)) = (-1 : ℚ) ^ n / pochHalfNat n := by
  rcases n with _ | n
  · simp [pochHalf, pochHalfNat_zero]
  · have hneg : ¬ (0 ≤ -((n + 1 : ℕ) : ℤ)) := by omega
    simp only [pochHalf, hneg, ↓reduceIte, neg_neg, Int.toNat_natCast]

private lemma pochHalf_ne_zero (m : ℤ) : pochHalf m ≠ 0 := by
  unfold pochHalf
  split_ifs
  · exact pochHalfNat_ne_zero _
  · exact div_ne_zero (pow_ne_zero _ (by norm_num)) (pochHalfNat_ne_zero _)

private lemma pochHalf_add_one (m : ℤ) :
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

private def Hd1 (r k : ℕ) : ℚ :=
  (-16 : ℚ) ^ r * (-1 : ℚ) ^ k * (pochHalf r) ^ 2 * pochHalf ((r : ℤ) - (k : ℤ)) * (pochHalf k) ^ 2 /
    ((r.factorial : ℚ) * pochHalf ((2 * r + 1 + k : ℕ) : ℤ))

private def Fd1 (r k : ℕ) : ℚ :=
  (20 * (r : ℚ) - 2 * (k : ℚ) + 7) * Hd1 r k

private def Gd1 (r k : ℕ) : ℚ :=
  16 * (2 * (r : ℚ) + 1) ^ 2 / (4 * (r : ℚ) + 2 * (k : ℚ) + 3) * Hd1 r k

private def Gd1Shift (r k : ℕ) : ℚ :=
  if r = 0 then 0 else Gd1 (r - 1) k

private lemma Hd1_zero_k (k : ℕ) : Hd1 0 k = 2 / (2 * (k : ℚ) + 1) := by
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
  · simp only [Gd1Shift, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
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
      have hstep1 : ((2 * (r + 1) + 1 + k : ℕ) : ℤ) = (((2 * r + 1 + k : ℕ) : ℤ) + 1) + 1 := by omega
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

private lemma wz_rectangle (h : ℕ) :
    ∑ r ∈ Finset.range (h + 1), Fd1 r 0 =
      ∑ r ∈ Finset.range (h + 1), Fd1 r (h + 1) + ∑ k ∈ Finset.range (h + 1), Gd1 h k := by
  have hL : ∑ r ∈ Finset.range (h + 1), ∑ k ∈ Finset.range (h + 1), (Fd1 r (k + 1) - Fd1 r k) =
      ∑ r ∈ Finset.range (h + 1), Fd1 r (h + 1) - ∑ r ∈ Finset.range (h + 1), Fd1 r 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro r _
    exact Finset.sum_range_sub (fun k => Fd1 r k) (h + 1)
  have hR : ∑ k ∈ Finset.range (h + 1), ∑ r ∈ Finset.range (h + 1), (Gd1Shift r k - Gd1Shift (r + 1) k) =
      -∑ k ∈ Finset.range (h + 1), Gd1 h k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.sum_range_sub' (fun r => Gd1Shift r k) (h + 1)]
    simp [Gd1Shift]
  have hcomm : ∑ r ∈ Finset.range (h + 1), ∑ k ∈ Finset.range (h + 1), (Fd1 r (k + 1) - Fd1 r k) =
      ∑ k ∈ Finset.range (h + 1), ∑ r ∈ Finset.range (h + 1), (Gd1Shift r k - Gd1Shift (r + 1) k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro k _
    refine Finset.sum_congr rfl ?_
    intro r _
    exact wz_identity r k
  rw [hL, hR] at hcomm
  linarith

/-! ### Part 5: Exact formula connecting $c(j)$ to $\sum_{r=0}^j F_{d1}(r, 0)$ -/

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
      ((j + 1) * (2 * j + 3) * (4 * j + 5).choose (2 * j + 2) * ((2 * j).factorial * (2 * j + 1).factorial)) =
      (2 * j + 2) * (2 * j + 1) * (2 * j + 3) * (2 * j + 2) *
      ((4 * j + 5).choose (2 * j + 2) * ((2 * j).factorial * (2 * j + 1).factorial)) := by ring
  have hR : 4 * (j + 1) * (2 * j + 1) *
      (2 * (4 * j + 3) * (4 * j + 5) * (4 * j + 1).choose (2 * j) * ((2 * j).factorial * (2 * j + 1).factorial)) =
      (4 * j + 5) * (4 * j + 4) * (4 * j + 3) * (4 * j + 2) *
      ((4 * j + 1).choose (2 * j) * ((2 * j).factorial * (2 * j + 1).factorial)) := by ring
  rw [hL, hR]
  exact hmul

private lemma Hd1_r_zero (r : ℕ) :
    (((4 * r + 1).choose (2 * r) : ℕ) : ℚ) / (2 * ((r : ℚ) + 1)) * Hd1 r 0 =
      (-4 : ℚ) ^ r * (((2 * r).choose r : ℕ) : ℚ) ^ 2 / (((r : ℚ) + 1) * (2 * (r : ℚ) + 1)) := by
  unfold Hd1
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
  have hfac_2r : (((2 * r + 1).factorial : ℕ) : ℚ) = (2 * (r : ℚ) + 1) * ((2 * r).factorial : ℚ) := by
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

private lemma c_eq_sum_Fd1 (j : ℕ) :
    c j = (((4 * j + 1).choose (2 * j) : ℕ) : ℚ) / (2 * ((j : ℚ) + 1)) *
      ∑ r ∈ Finset.range (j + 1), Fd1 r 0 := by
  induction j with
  | zero =>
    simp only [c, Nat.cast_zero, mul_zero, zero_add, Nat.choose_zero_right, Nat.cast_one,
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
    have hFd : (((4 * (j + 1) + 1).choose (2 * (j + 1)) : ℕ) : ℚ) / (2 * (((j + 1 : ℕ) : ℚ) + 1)) *
        Fd1 (j + 1) 0 =
        (20 * ((j + 1 : ℕ) : ℚ) + 7) * (-4 : ℚ) ^ (j + 1) * (((2 * (j + 1)).choose (j + 1) : ℕ) : ℚ) ^ 2 /
          (((j : ℚ) + 2) * (2 * (j : ℚ) + 3)) := by
      unfold Fd1
      have h := Hd1_r_zero (j + 1)
      push_cast at h ⊢
      calc
        (((4 * (j + 1) + 1).choose (2 * (j + 1)) : ℕ) : ℚ) / (2 * ((j : ℚ) + 1 + 1)) *
            ((20 * ((j : ℚ) + 1) - 2 * 0 + 7) * Hd1 (j + 1) 0)
            = (20 * ((j : ℚ) + 1) + 7) *
                ((((4 * (j + 1) + 1).choose (2 * (j + 1)) : ℕ) : ℚ) / (2 * ((j : ℚ) + 1 + 1)) *
                  Hd1 (j + 1) 0) := by ring
        _ = (20 * ((j : ℚ) + 1) + 7) *
              ((-4 : ℚ) ^ (j + 1) * (((2 * (j + 1)).choose (j + 1) : ℕ) : ℚ) ^ 2 /
                (((j : ℚ) + 1 + 1) * (2 * ((j : ℚ) + 1) + 1))) := by rw [h]
        _ = (20 * ((j : ℚ) + 1) + 7) * (-4 : ℚ) ^ (j + 1) *
              (((2 * (j + 1)).choose (j + 1) : ℕ) : ℚ) ^ 2 /
              (((j : ℚ) + 2) * (2 * (j : ℚ) + 3)) := by ring
    rw [Finset.sum_range_succ, mul_add, hFd]
    apply mul_left_cancel₀ hden
    have h4j : 4 * (j + 1) + 1 = 4 * j + 5 := by omega
    have h2j : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [h4j, h2j]
    have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
    have hj2 : (j : ℚ) + 2 ≠ 0 := by positivity
    have hlhs : ((j : ℚ) + 2) * (2 * (j : ℚ) + 3) * c (j + 1) =
        2 * (4 * (j : ℚ) + 3) * (4 * (j : ℚ) + 5) * c j +
          (20 * ((j + 1 : ℕ) : ℚ) + 7) * (-4 : ℚ) ^ (j + 1) *
            (((2 * (j + 1)).choose (j + 1) : ℕ) : ℚ) ^ 2 := by linarith
    have hcoeff : 2 * (4 * (j : ℚ) + 3) * (4 * (j : ℚ) + 5) *
        ((((4 * j + 1).choose (2 * j) : ℕ) : ℚ) / (2 * ((j : ℚ) + 1))) =
        ((j : ℚ) + 2) * (2 * (j : ℚ) + 3) *
        ((((4 * j + 5).choose (2 * j + 2) : ℕ) : ℚ) / (2 * (((j + 1 : ℕ) : ℚ) + 1))) := by
      have hcast : (((j + 1 : ℕ) : ℚ) + 1) = (j : ℚ) + 2 := by push_cast; ring
      rw [hcast]
      field_simp [hj1, hj2]
      linear_combination hchq.symm
    rw [hlhs, ih, h2j]
    rw [mul_add (((j : ℚ) + 2) * (2 * (j : ℚ) + 3)), mul_div_cancel₀ _ hden]
    linear_combination (∑ r ∈ Finset.range (j + 1), Fd1 r 0) * hcoeff

/-! ### Part 6: Lightweight $p$-integral rational reduction `RatModP` -/

private def RatModP (p : ℕ) [Fact p.Prime] (q : ℚ) (r : ZMod p) : Prop :=
  ∃ a b : ℤ, (b : ZMod p) ≠ 0 ∧ q = (a : ℚ) / (b : ℚ) ∧ (a : ZMod p) / (b : ZMod p) = r

private lemma RatModP_int (p : ℕ) [Fact p.Prime] (a : ℤ) :
    RatModP p (a : ℚ) (a : ZMod p) :=
  ⟨a, 1, by simp, by simp, by simp⟩

private lemma RatModP_nat (p : ℕ) [Fact p.Prime] (n : ℕ) :
    RatModP p (n : ℚ) (n : ZMod p) :=
  ⟨n, 1, by simp, by simp, by simp⟩

private lemma RatModP_one (p : ℕ) [Fact p.Prime] :
    RatModP p 1 1 :=
  ⟨1, 1, by simp, by simp, by simp⟩

private lemma RatModP_ofNat (p : ℕ) [Fact p.Prime] (n : ℕ) [n.AtLeastTwo] :
    RatModP p (OfNat.ofNat n : ℚ) (OfNat.ofNat n : ZMod p) :=
  RatModP_nat p n

private lemma RatModP_neg {p : ℕ} [Fact p.Prime] {q : ℚ} {r : ZMod p} (hq : RatModP p q r) :
    RatModP p (-q) (-r) := by
  rcases hq with ⟨a, b, hb, hq, hr⟩
  refine ⟨-a, b, hb, ?_, ?_⟩
  · rw [hq]; push_cast; ring
  · rw [← hr]; push_cast; ring

private lemma RatModP_add {p : ℕ} [Fact p.Prime] {q1 q2 : ℚ} {r1 r2 : ZMod p}
    (h1 : RatModP p q1 r1) (h2 : RatModP p q2 r2) :
    RatModP p (q1 + q2) (r1 + r2) := by
  rcases h1 with ⟨a1, b1, hb1, hq1, hr1⟩
  rcases h2 with ⟨a2, b2, hb2, hq2, hr2⟩
  have hb1q : (b1 : ℚ) ≠ 0 := by
    intro h0
    have : b1 = 0 := by exact_mod_cast h0
    exact hb1 (by simp [this])
  have hb2q : (b2 : ℚ) ≠ 0 := by
    intro h0
    have : b2 = 0 := by exact_mod_cast h0
    exact hb2 (by simp [this])
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, ?_, ?_, ?_⟩
  · push_cast; exact mul_ne_zero hb1 hb2
  · rw [hq1, hq2]; push_cast; field_simp [hb1q, hb2q]
  · rw [← hr1, ← hr2]; push_cast; field_simp [hb1, hb2]

private lemma RatModP_sub {p : ℕ} [Fact p.Prime] {q1 q2 : ℚ} {r1 r2 : ZMod p}
    (h1 : RatModP p q1 r1) (h2 : RatModP p q2 r2) :
    RatModP p (q1 - q2) (r1 - r2) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact RatModP_add h1 (RatModP_neg h2)

private lemma RatModP_mul {p : ℕ} [Fact p.Prime] {q1 q2 : ℚ} {r1 r2 : ZMod p}
    (h1 : RatModP p q1 r1) (h2 : RatModP p q2 r2) :
    RatModP p (q1 * q2) (r1 * r2) := by
  rcases h1 with ⟨a1, b1, hb1, hq1, hr1⟩
  rcases h2 with ⟨a2, b2, hb2, hq2, hr2⟩
  refine ⟨a1 * a2, b1 * b2, ?_, ?_, ?_⟩
  · push_cast; exact mul_ne_zero hb1 hb2
  · rw [hq1, hq2]; push_cast; ring
  · rw [← hr1, ← hr2]; push_cast; ring

private lemma RatModP_div {p : ℕ} [Fact p.Prime] {q1 q2 : ℚ} {r1 r2 : ZMod p}
    (h1 : RatModP p q1 r1) (h2 : RatModP p q2 r2) (hr2 : r2 ≠ 0) :
    RatModP p (q1 / q2) (r1 / r2) := by
  rcases h1 with ⟨a1, b1, hb1, hq1, hr1⟩
  rcases h2 with ⟨a2, b2, hb2, hq2, hr2'⟩
  have ha2 : (a2 : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hr2'
    exact hr2 hr2'.symm
  have hb2q : (b2 : ℚ) ≠ 0 := by
    intro h0
    have : b2 = 0 := by exact_mod_cast h0
    exact hb2 (by simp [this])
  refine ⟨a1 * b2, b1 * a2, ?_, ?_, ?_⟩
  · push_cast; exact mul_ne_zero hb1 ha2
  · rw [hq1, hq2]; push_cast; field_simp [hb2q]
  · rw [← hr1, ← hr2']; push_cast; field_simp [hb1, hb2, ha2]

private lemma RatModP_pow {p : ℕ} [Fact p.Prime] {q : ℚ} {r : ZMod p}
    (hq : RatModP p q r) (k : ℕ) : RatModP p (q ^ k) (r ^ k) := by
  induction k with
  | zero => simpa using RatModP_nat p 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact RatModP_mul ih hq

private lemma RatModP_sum {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ℚ) (g : ι → ZMod p)
    (hf : ∀ i ∈ s, RatModP p (f i) (g i)) :
    RatModP p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using RatModP_nat p 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact RatModP_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma RatModP_prod {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ℚ) (g : ι → ZMod p)
    (hf : ∀ i ∈ s, RatModP p (f i) (g i)) :
    RatModP p (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using RatModP_nat p 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact RatModP_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma modEq_sq_of_RatModP_div {p : ℕ} [Fact p.Prime] (N r : ℤ)
    (h : RatModP p ((N : ℚ) / (p : ℚ)) (r : ZMod p)) :
    N ≡ (p : ℤ) * r [ZMOD (p : ℤ) ^ 2] := by
  have hp : p.Prime := Fact.out
  rcases h with ⟨a, b, hb, hq, hr⟩
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hbq : (b : ℚ) ≠ 0 := by
    intro h0
    have : b = 0 := by exact_mod_cast h0
    exact hb (by simp [this])
  have hNb : N * b = (p : ℤ) * a := by
    have hq' : (N : ℚ) * (b : ℚ) = (p : ℚ) * (a : ℚ) := by
      have := congrArg (· * ((p : ℚ) * (b : ℚ))) hq
      field_simp [hpq, hbq] at this
      linarith
    exact_mod_cast hq'
  have hab : (a : ZMod p) = (r : ZMod p) * (b : ZMod p) := by
    rw [← hr, div_mul_cancel₀ _ hb]
  have hdvd1 : (p : ℤ) ∣ a - r * b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hab, sub_self]
  obtain ⟨k, hk⟩ := hdvd1
  have hdvd2 : (p : ℤ) ^ 2 ∣ (N - (p : ℤ) * r) * b := by
    refine ⟨k, ?_⟩
    calc
      (N - (p : ℤ) * r) * b = N * b - (p : ℤ) * (r * b) := by ring
      _ = (p : ℤ) * a - (p : ℤ) * (r * b) := by rw [hNb]
      _ = (p : ℤ) * (a - r * b) := by ring
      _ = (p : ℤ) * ((p : ℤ) * k) := by rw [hk]
      _ = (p : ℤ) ^ 2 * k := by ring
  have hcop : IsCoprime ((p : ℤ) ^ 2) b := by
    have hp_cop : IsCoprime (p : ℤ) b := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hp_ndvd : ¬ (p : ℤ) ∣ b := by
        rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hndvd_nat : ¬ p ∣ b.natAbs := by
        intro hd
        exact hp_ndvd (Int.natCast_dvd.mpr hd)
      have hnat_cop : Nat.Coprime p b.natAbs := hp.coprime_iff_not_dvd.mpr hndvd_nat
      simpa [Int.gcd] using hnat_cop
    exact hp_cop.pow_left
  have hdvd3 : (p : ℤ) ^ 2 ∣ N - (p : ℤ) * r := hcop.dvd_of_dvd_mul_right hdvd2
  exact Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using hdvd3.neg_right)

/-! ### Part 7: Prime arithmetic helpers (`ZMod p` factorials, binomials, and Wilson/Fermat) -/

private lemma natCast_ne_zero_of_not_dvd {p : ℕ} [Fact p.Prime] {n : ℕ} (h : ¬ p ∣ n) :
    (n : ZMod p) ≠ 0 := by
  intro h0
  exact h ((ZMod.natCast_eq_zero_iff n p).mp h0)

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  apply natCast_ne_zero_of_not_dvd
  intro h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)

private lemma factorial_ne_zero_zmod {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n < p) :
    (n.factorial : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  apply natCast_ne_zero_of_not_dvd
  rw [hp.dvd_factorial]
  omega

private lemma prod_range_succ_eq_factorial (n : ℕ) :
    ∏ i ∈ Finset.range n, (i + 1) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

private lemma factorial_pred_eq_neg_one_pow_mul_half_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((p - 1).factorial : ZMod p) = (-1 : ZMod p) ^ (p / 2) * ((p / 2).factorial : ZMod p) ^ 2 := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  have h2h : 2 * h = p - 1 := by omega
  have hp_eq : 2 * h + 1 = p := by omega
  rw [← h2h, ← prod_range_succ_eq_factorial (2 * h), show 2 * h = h + h by omega,
    Finset.prod_range_add, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  have hfirst : (∏ x ∈ Finset.range h, ((x + 1 : ℕ) : ZMod p)) = (h.factorial : ZMod p) := by
    rw [← Nat.cast_prod, prod_range_succ_eq_factorial]
  have hsecond : (∏ x ∈ Finset.range h, ((h + x + 1 : ℕ) : ZMod p)) =
      (-1 : ZMod p) ^ h * (h.factorial : ZMod p) := by
    have hterm : ∀ x ∈ Finset.range h,
        ((h + x + 1 : ℕ) : ZMod p) = -1 * ((h - x : ℕ) : ZMod p) := by
      intro x hx
      have hxh : x < h := Finset.mem_range.mp hx
      have hsum : (h + x + 1) + (h - x) = p := by omega
      have hsumz : ((h + x + 1 : ℕ) : ZMod p) + ((h - x : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, hsum, ZMod.natCast_self]
      linear_combination hsumz
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    have hrefl := Finset.prod_range_reflect (fun i => ((i + 1 : ℕ) : ZMod p)) h
    rw [← hfirst, ← hrefl]
    refine Finset.prod_congr rfl ?_
    intro x hx
    have hxh : x < h := Finset.mem_range.mp hx
    congr 1
    omega
  rw [hfirst, hsecond]
  ring

private lemma central_choose_pred_sq_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (((p - 1).choose (p / 2) : ℕ) : ZMod p) ^ 2 = 1 := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  have h2h : 2 * h = p - 1 := by omega
  have hch := Nat.choose_mul_factorial_mul_factorial (show h ≤ p - 1 by omega)
  have hsub : p - 1 - h = h := by omega
  rw [hsub] at hch
  have hchz : (((p - 1).choose h : ℕ) : ZMod p) * (h.factorial : ZMod p) ^ 2 =
      ((p - 1).factorial : ZMod p) := by
    have hq := congrArg (Nat.cast : ℕ → ZMod p) hch
    push_cast at hq
    linear_combination hq
  rw [factorial_pred_eq_neg_one_pow_mul_half_sq hp2] at hchz
  have hfac_ne : (h.factorial : ZMod p) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (factorial_ne_zero_zmod (by omega))
  have hval : (((p - 1).choose h : ℕ) : ZMod p) = (-1 : ZMod p) ^ h :=
    mul_right_cancel₀ hfac_ne (by linear_combination hchz)
  rw [hval, ← pow_mul, mul_comm h 2, pow_mul]
  norm_num

private lemma choose_two_mul_pred_zmod {p : ℕ} [Fact p.Prime] :
    (((2 * p - 1).choose (p - 1) : ℕ) : ZMod p) = 1 := by
  have hp : p.Prime := Fact.out
  have hch := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ 2 * p - 1 by omega)
  have hsub : 2 * p - 1 - (p - 1) = p := by omega
  rw [hsub] at hch
  have hprod : (2 * p - 1).factorial = p.factorial * ∏ i ∈ Finset.range (p - 1), (p + 1 + i) := by
    have hsplit : 2 * p - 1 = p + (p - 1) := by omega
    rw [← prod_range_succ_eq_factorial (2 * p - 1), hsplit, Finset.prod_range_add,
      prod_range_succ_eq_factorial]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro i _
    ring
  rw [hprod] at hch
  have hcancel : (2 * p - 1).choose (p - 1) * (p - 1).factorial =
      ∏ i ∈ Finset.range (p - 1), (p + 1 + i) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos p)
    linarith
  have hcz : (((2 * p - 1).choose (p - 1) : ℕ) : ZMod p) * ((p - 1).factorial : ZMod p) =
      ((p - 1).factorial : ZMod p) := by
    calc
      (((2 * p - 1).choose (p - 1) : ℕ) : ZMod p) * ((p - 1).factorial : ZMod p)
          = ((∏ i ∈ Finset.range (p - 1), (p + 1 + i) : ℕ) : ZMod p) := by
            simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hcancel
      _ = ∏ i ∈ Finset.range (p - 1), ((p + 1 + i : ℕ) : ZMod p) := Nat.cast_prod _ _
      _ = ∏ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod p) := by
            refine Finset.prod_congr rfl ?_
            intro i _
            push_cast
            simp [add_comm]
      _ = ((p - 1).factorial : ZMod p) := by
            rw [← Nat.cast_prod, prod_range_succ_eq_factorial]
  have hfac_ne : ((p - 1).factorial : ZMod p) ≠ 0 :=
    factorial_ne_zero_zmod (Nat.pred_lt hp.ne_zero)
  exact mul_right_cancel₀ hfac_ne (by simpa using hcz)

/-! ### Part 8: Evaluation of $P_1(p) \pmod{p^2}$ and $P_2(p) \pmod{p^2}$ -/

private lemma P1_modEq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (10 : ℤ) * ∑ j ∈ Finset.range (p / 2 + 1),
        (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
          ∑ k ∈ Finset.range p, (2 * (k : ℤ) + 1 - (2 * j : ℕ)) * (k.choose (2 * j) : ℤ) ^ 2 ≡
      (p : ℤ) * (10 * legendreSym p (-1)) [ZMOD (p : ℤ) ^ 2] := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  have h2h : 2 * h = p - 1 := by omega
  have h2h1 : 2 * h + 1 = p := by omega
  have hsum : ∀ j ∈ Finset.range (h + 1),
      (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
          ∑ k ∈ Finset.range p, (2 * (k : ℤ) + 1 - (2 * j : ℕ)) * (k.choose (2 * j) : ℤ) ^ 2 =
        (p : ℤ) * ((-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
          ((p - 1).choose (2 * j) : ℤ) * (p.choose (2 * j + 1) : ℤ)) := by
    intro j _
    rw [sum_weight_choose_sq_eq p (2 * j) hp.one_le]
    ring
  rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum, Finset.sum_range_succ]
  have hrest : (p : ℤ) ∣ ∑ j ∈ Finset.range h,
      (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
        ((p - 1).choose (2 * j) : ℤ) * (p.choose (2 * j + 1) : ℤ) := by
    apply Finset.dvd_sum
    intro j hj
    have hjh : j < h := Finset.mem_range.mp hj
    have hdvd : p ∣ p.choose (2 * j + 1) :=
      hp.dvd_choose_self (by omega) (by omega)
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdvd) _
  have hlast_eq : (-4 : ℤ) ^ h * ((2 * h).choose h : ℤ) ^ 2 *
      ((p - 1).choose (2 * h) : ℤ) * (p.choose (2 * h + 1) : ℤ) =
      (-4 : ℤ) ^ h * ((p - 1).choose h : ℤ) ^ 2 := by
    rw [h2h1, h2h, Nat.choose_self, Nat.choose_self]
    simp
  have hlast_zmod : (((-4 : ℤ) ^ h * ((p - 1).choose h : ℤ) ^ 2 : ℤ) : ZMod p) =
      (legendreSym p (-1) : ZMod p) := by
    push_cast
    have h4 : (-4 : ZMod p) ^ h = (-1 : ZMod p) ^ h * (2 : ZMod p) ^ (p - 1) := by
      have : (-4 : ZMod p) = (-1 : ZMod p) * (2 : ZMod p) ^ 2 := by norm_num
      rw [this, mul_pow, ← pow_mul, h2h]
    have h2pow : (2 : ZMod p) ^ (p - 1) = 1 :=
      ZMod.pow_card_sub_one_eq_one (two_ne_zero_zmod hp2)
    have hch := central_choose_pred_sq_zmod (p := p) hp2
    have hleg := legendreSym.eq_pow p (-1)
    rw [h4, h2pow, mul_one, hch, mul_one]
    simpa [h] using hleg.symm
  have hlast_dvd : (p : ℤ) ∣ (-4 : ℤ) ^ h * ((p - 1).choose h : ℤ) ^ 2 - legendreSym p (-1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hlast_zmod, sub_self]
  obtain ⟨u, hu⟩ := hrest
  obtain ⟨v, hv⟩ := hlast_dvd
  rw [hlast_eq]
  rw [Int.modEq_iff_dvd]
  refine ⟨-(10 * (u + v)), ?_⟩
  linear_combination -(10 * (p : ℤ)) * hu - 10 * (p : ℤ) * hv

private lemma c_isPInt {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ j < p / 2, ∃ r : ZMod p, RatModP p (c j) r := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨7, RatModP_ofNat p 7⟩
  | succ j ih =>
    intro hj
    obtain ⟨rj, hrj⟩ := ih (by omega)
    have hden_ne : ((((j + 2 : ℕ) : ZMod p) * (2 * (j : ZMod p) + 3))) ≠ 0 := by
      apply mul_ne_zero
      · exact natCast_ne_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      · have hcast : (2 * (j : ZMod p) + 3) = ((2 * j + 3 : ℕ) : ZMod p) := by push_cast; ring
        rw [hcast]
        exact natCast_ne_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hnum_r : RatModP p
        ((20 * ((j + 1 : ℕ) : ℚ) + 7) * (-4 : ℚ) ^ (j + 1) *
            (((2 * (j + 1)).choose (j + 1) : ℕ) : ℚ) ^ 2 +
          2 * (4 * (j : ℚ) + 3) * (4 * (j : ℚ) + 5) * c j)
        ((20 * ((j + 1 : ℕ) : ZMod p) + 7) * (-4 : ZMod p) ^ (j + 1) *
            (((2 * (j + 1)).choose (j + 1) : ℕ) : ZMod p) ^ 2 +
          2 * (4 * (j : ZMod p) + 3) * (4 * (j : ZMod p) + 5) * rj) := by
      apply RatModP_add
      · apply RatModP_mul
        · apply RatModP_mul
          · exact RatModP_add (RatModP_mul (RatModP_ofNat p 20) (RatModP_nat p (j + 1)))
              (RatModP_ofNat p 7)
          · exact RatModP_pow (RatModP_neg (RatModP_ofNat p 4)) (j + 1)
        · exact RatModP_pow (RatModP_nat p ((2 * (j + 1)).choose (j + 1))) 2
      · apply RatModP_mul _ hrj
        apply RatModP_mul
        · exact RatModP_mul (RatModP_ofNat p 2)
            (RatModP_add (RatModP_mul (RatModP_ofNat p 4) (RatModP_nat p j)) (RatModP_ofNat p 3))
        · exact RatModP_add (RatModP_mul (RatModP_ofNat p 4) (RatModP_nat p j)) (RatModP_ofNat p 5)
    have hden_r : RatModP p (((j + 2 : ℕ) : ℚ) * (2 * (j : ℚ) + 3))
        (((j + 2 : ℕ) : ZMod p) * (2 * (j : ZMod p) + 3)) :=
      RatModP_mul (RatModP_nat p (j + 2))
        (RatModP_add (RatModP_mul (RatModP_ofNat p 2) (RatModP_nat p j)) (RatModP_ofNat p 3))
    exact ⟨_, RatModP_div hnum_r hden_r hden_ne⟩

private lemma R_dvd_p_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {j : ℕ} (hj : j < p / 2) :
    (p : ℤ) ^ 2 ∣ R p j := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  unfold R
  have hd1 : (p : ℤ) ∣ (p.choose (2 * j + 2) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) (by omega))
  have hd2 : (p : ℤ) ∣ (p.choose (2 * j + 1) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) (by omega))
  exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd1 2) _)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd2 2) _)

private lemma pochHalfNat_isPInt_unit {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {n : ℕ} (hn : n ≤ p / 2) :
    ∃ u : ZMod p, u ≠ 0 ∧ RatModP p (pochHalfNat n) u := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2ne := two_ne_zero_zmod (p := p) hp2
  refine ⟨∏ i ∈ Finset.range n, ((2 * (i : ZMod p) + 1) / 2), ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    apply div_ne_zero _ h2ne
    have hcast : 2 * (i : ZMod p) + 1 = ((2 * i + 1 : ℕ) : ZMod p) := by push_cast; ring
    rw [hcast]
    exact natCast_ne_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  · unfold pochHalfNat
    apply RatModP_prod
    intro i _
    exact RatModP_div
      (RatModP_add (RatModP_mul (RatModP_ofNat p 2) (RatModP_nat p i)) (RatModP_one p))
      (RatModP_ofNat p 2) h2ne

private lemma pochHalfNat_erase_mid_unit {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {m : ℕ} (hm_lo : p / 2 < m) (hm_hi : 2 * m ≤ 3 * p - 1) :
    ∃ u : ZMod p, u ≠ 0 ∧ RatModP p (pochHalfNat m / (p : ℚ)) u := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2ne := two_ne_zero_zmod (p := p) hp2
  set h := p / 2
  have hmem : h ∈ Finset.range m := Finset.mem_range.mpr hm_lo
  have hsplit : pochHalfNat m / (p : ℚ) =
      (1 / 2 : ℚ) * ∏ i ∈ (Finset.range m).erase h, ((2 * (i : ℚ) + 1) / 2) := by
    unfold pochHalfNat
    rw [← Finset.mul_prod_erase (Finset.range m) (fun i => ((2 * (i : ℚ) + 1) / 2)) hmem]
    have hmid : (2 * (h : ℚ) + 1) = (p : ℚ) := by
      have : 2 * h + 1 = p := by omega
      exact_mod_cast this
    rw [hmid]
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    field_simp [hpq]
  rw [hsplit]
  refine ⟨(1 / 2 : ZMod p) * ∏ i ∈ (Finset.range m).erase h, ((2 * (i : ZMod p) + 1) / 2), ?_, ?_⟩
  · apply mul_ne_zero (div_ne_zero one_ne_zero h2ne)
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have hne : i ≠ h := (Finset.mem_erase.mp hi).1
    have him : i < m := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
    apply div_ne_zero _ h2ne
    have hcast : 2 * (i : ZMod p) + 1 = ((2 * i + 1 : ℕ) : ZMod p) := by push_cast; ring
    rw [hcast]
    apply natCast_ne_zero_of_not_dvd
    intro hdvd
    obtain ⟨t, ht⟩ := hdvd
    have ht_lo : 1 ≤ t := by
      rcases t with _ | t
      · omega
      · omega
    have hlt3p : 2 * i + 1 < 3 * p := by omega
    have ht_hi : t < 3 := by nlinarith
    have ht_odd : t ≠ 2 := by
      intro h2
      subst h2
      omega
    have ht1 : t = 1 := by omega
    subst ht1
    omega
  · apply RatModP_mul (RatModP_div (RatModP_one p) (RatModP_ofNat p 2) h2ne)
    apply RatModP_prod
    intro i _
    exact RatModP_div
      (RatModP_add (RatModP_mul (RatModP_ofNat p 2) (RatModP_nat p i)) (RatModP_one p))
      (RatModP_ofNat p 2) h2ne

private lemma Gd1_lt_modP_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {k : ℕ} (hk : k < p / 2) :
    RatModP p (Gd1 (p / 2) k / 2) 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2ne := two_ne_zero_zmod (p := p) hp2
  set h := p / 2
  have hp_eq : 2 * h + 1 = p := by omega
  obtain ⟨uh, _, huh⟩ := pochHalfNat_isPInt_unit (p := p) hp2 (le_refl h)
  obtain ⟨uhk, _, huhk⟩ := pochHalfNat_isPInt_unit (p := p) hp2 (show h - k ≤ h by omega)
  obtain ⟨uk, _, huk⟩ := pochHalfNat_isPInt_unit (p := p) hp2 (le_of_lt hk)
  obtain ⟨ud, hud_ne, hud⟩ :=
    pochHalfNat_erase_mid_unit (p := p) hp2 (m := 2 * h + 1 + k) (by omega) (by omega)
  have hlin_ne : ((4 * h + 2 * k + 3 : ℕ) : ZMod p) ≠ 0 := by
    apply natCast_ne_zero_of_not_dvd
    intro hdvd
    obtain ⟨t, ht⟩ := hdvd
    have hlo : 2 * p < 4 * h + 2 * k + 3 := by omega
    have hhi : 4 * h + 2 * k + 3 < 3 * p := by omega
    have ht1 : 2 < t := by nlinarith
    have ht2 : t < 3 := by nlinarith
    omega
  have hfac_ne : (h.factorial : ZMod p) ≠ 0 := factorial_ne_zero_zmod (by omega)
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hrew : Gd1 h k / 2 =
      ((8 : ℚ) * (p : ℚ) * (-16 : ℚ) ^ h * (-1 : ℚ) ^ k * (pochHalfNat h) ^ 2 *
        pochHalfNat (h - k) * (pochHalfNat k) ^ 2) /
      (((4 * h + 2 * k + 3 : ℕ) : ℚ) * (h.factorial : ℚ) *
        (pochHalfNat (2 * h + 1 + k) / (p : ℚ))) := by
    unfold Gd1 Hd1
    have hsub : (h : ℤ) - (k : ℤ) = ((h - k : ℕ) : ℤ) := by omega
    rw [hsub, pochHalf_natCast, pochHalf_natCast, pochHalf_natCast, pochHalf_natCast]
    have h2h1q : 2 * (h : ℚ) + 1 = (p : ℚ) := by exact_mod_cast hp_eq
    have h4hq : 4 * (h : ℚ) + 2 * (k : ℚ) + 3 = ((4 * h + 2 * k + 3 : ℕ) : ℚ) := by
      push_cast; ring
    rw [h2h1q, h4hq]
    field_simp [hpq]
    ring
  rw [hrew]
  have hnum : RatModP p
      ((8 : ℚ) * (p : ℚ) * (-16 : ℚ) ^ h * (-1 : ℚ) ^ k * (pochHalfNat h) ^ 2 *
        pochHalfNat (h - k) * (pochHalfNat k) ^ 2) 0 := by
    have hpz : RatModP p (p : ℚ) 0 := by simpa [ZMod.natCast_self] using RatModP_nat p p
    have h1 := RatModP_mul (RatModP_ofNat p 8) hpz
    have h2 := RatModP_mul h1 (RatModP_pow (RatModP_neg (RatModP_ofNat p 16)) h)
    have h3 := RatModP_mul h2 (RatModP_pow (RatModP_neg (RatModP_nat p 1)) k)
    have h4 := RatModP_mul h3 (RatModP_pow huh 2)
    have h5 := RatModP_mul h4 huhk
    have h6 := RatModP_mul h5 (RatModP_pow huk 2)
    simpa using h6
  have hden : RatModP p
      (((4 * h + 2 * k + 3 : ℕ) : ℚ) * (h.factorial : ℚ) *
        (pochHalfNat (2 * h + 1 + k) / (p : ℚ)))
      (((4 * h + 2 * k + 3 : ℕ) : ZMod p) * (h.factorial : ZMod p) * ud) :=
    RatModP_mul (RatModP_mul (RatModP_nat p (4 * h + 2 * k + 3)) (RatModP_nat p h.factorial)) hud
  simpa using RatModP_div hnum hden (mul_ne_zero (mul_ne_zero hlin_ne hfac_ne) hud_ne)

private lemma Fd1_mid_modP_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {r : ℕ} (hr1 : 1 ≤ r) (hrh : r < p / 2) :
    RatModP p (Fd1 r (p / 2 + 1) / 2) 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2ne := two_ne_zero_zmod (p := p) hp2
  set h := p / 2
  have hp_eq : 2 * h + 1 = p := by omega
  obtain ⟨ur, _, hur⟩ := pochHalfNat_isPInt_unit (p := p) hp2 (le_of_lt hrh)
  obtain ⟨uh, _, huh⟩ := pochHalfNat_isPInt_unit (p := p) hp2 (le_refl h)
  obtain ⟨udiff, hudiff_ne, hudiff⟩ :=
    pochHalfNat_isPInt_unit (p := p) hp2 (show h + 1 - r ≤ h by omega)
  obtain ⟨ud, hud_ne, hud⟩ :=
    pochHalfNat_erase_mid_unit (p := p) hp2 (m := 2 * r + 1 + (h + 1)) (by omega) (by omega)
  have hfac_ne : (r.factorial : ZMod p) ≠ 0 := factorial_ne_zero_zmod (by omega)
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hrew : Fd1 r (h + 1) / 2 =
      ((20 * (r : ℚ) - 2 * ((h + 1 : ℕ) : ℚ) + 7) * (-16 : ℚ) ^ r * (-1 : ℚ) ^ (h + 1) *
        (-1 : ℚ) ^ (h + 1 - r) * (pochHalfNat r) ^ 2 * (pochHalfNat h) ^ 2 * (p : ℚ)) /
      ((8 : ℚ) * (r.factorial : ℚ) * pochHalfNat (h + 1 - r) *
        (pochHalfNat (2 * r + 1 + (h + 1)) / (p : ℚ))) := by
    unfold Fd1 Hd1
    have hsub : (r : ℤ) - ((h + 1 : ℕ) : ℤ) = -((h + 1 - r : ℕ) : ℤ) := by omega
    rw [hsub, pochHalf_natCast, pochHalf_natCast, pochHalf_natCast, pochHalf_neg_natCast,
      pochHalfNat_succ h]
    have h2h1q : 2 * (h : ℚ) + 1 = (p : ℚ) := by exact_mod_cast hp_eq
    rw [h2h1q]
    have hne_diff := pochHalfNat_ne_zero (h + 1 - r)
    field_simp [hpq, hne_diff]
    ring
  rw [hrew]
  have hnum : RatModP p
      ((20 * (r : ℚ) - 2 * ((h + 1 : ℕ) : ℚ) + 7) * (-16 : ℚ) ^ r * (-1 : ℚ) ^ (h + 1) *
        (-1 : ℚ) ^ (h + 1 - r) * (pochHalfNat r) ^ 2 * (pochHalfNat h) ^ 2 * (p : ℚ)) 0 := by
    have hpz : RatModP p (p : ℚ) 0 := by simpa [ZMod.natCast_self] using RatModP_nat p p
    have hlin : RatModP p (20 * (r : ℚ) - 2 * ((h + 1 : ℕ) : ℚ) + 7)
        (20 * (r : ZMod p) - 2 * ((h + 1 : ℕ) : ZMod p) + 7) :=
      RatModP_add
        (RatModP_sub (RatModP_mul (RatModP_ofNat p 20) (RatModP_nat p r))
          (RatModP_mul (RatModP_ofNat p 2) (RatModP_nat p (h + 1))))
        (RatModP_ofNat p 7)
    have h1 := RatModP_mul hlin (RatModP_pow (RatModP_neg (RatModP_ofNat p 16)) r)
    have h2 := RatModP_mul h1 (RatModP_pow (RatModP_neg (RatModP_nat p 1)) (h + 1))
    have h3 := RatModP_mul h2 (RatModP_pow (RatModP_neg (RatModP_nat p 1)) (h + 1 - r))
    have h4 := RatModP_mul h3 (RatModP_pow hur 2)
    have h5 := RatModP_mul h4 (RatModP_pow huh 2)
    have h6 := RatModP_mul h5 hpz
    simpa using h6
  have hden : RatModP p
      ((8 : ℚ) * (r.factorial : ℚ) * pochHalfNat (h + 1 - r) *
        (pochHalfNat (2 * r + 1 + (h + 1)) / (p : ℚ)))
      ((8 : ZMod p) * (r.factorial : ZMod p) * udiff * ud) :=
    RatModP_mul (RatModP_mul (RatModP_mul (RatModP_ofNat p 8) (RatModP_nat p r.factorial)) hudiff) hud
  have h8ne : (8 : ZMod p) ≠ 0 := by
    have : (8 : ZMod p) = (2 : ZMod p) ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 h2ne
  simpa using RatModP_div hnum hden (mul_ne_zero (mul_ne_zero (mul_ne_zero h8ne hfac_ne) hudiff_ne) hud_ne)

private lemma Fd1_zero_boundary {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    RatModP p (Fd1 0 (p / 2 + 1) / 2) 3 := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2ne := two_ne_zero_zmod (p := p) hp2
  set h := p / 2
  have hp_eq : 2 * h + 1 = p := by omega
  have hval : Fd1 0 (h + 1) / 2 = (6 - (p : ℚ)) / ((p : ℚ) + 2) := by
    unfold Fd1
    rw [Hd1_zero_k (h + 1)]
    have h2h : 2 * (h : ℚ) + 1 = (p : ℚ) := by exact_mod_cast hp_eq
    have hden : (p : ℚ) + 2 ≠ 0 := by positivity
    have hden2 : 2 * ((h + 1 : ℕ) : ℚ) + 1 = (p : ℚ) + 2 := by push_cast; linarith
    rw [hden2]
    push_cast
    field_simp [hden]
    linarith
  rw [hval]
  have hpz : RatModP p (p : ℚ) 0 := by simpa [ZMod.natCast_self] using RatModP_nat p p
  have hnum : RatModP p (6 - (p : ℚ)) (6 : ZMod p) := by
    simpa using RatModP_sub (RatModP_ofNat p 6) hpz
  have hden : RatModP p ((p : ℚ) + 2) (2 : ZMod p) := by
    simpa using RatModP_add hpz (RatModP_ofNat p 2)
  have hres := RatModP_div hnum hden h2ne
  have h62 : (6 : ZMod p) / (2 : ZMod p) = 3 := by
    rw [div_eq_iff h2ne]
    norm_num
  rwa [h62] at hres

private lemma corner_pair_modP {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    RatModP p ((Fd1 (p / 2) (p / 2 + 1) + Gd1 (p / 2) (p / 2)) / 2) 4 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2ne := two_ne_zero_zmod (p := p) hp2
  set h := p / 2
  have hp_eq : 2 * h + 1 = p := by omega
  have h2h : 2 * h = p - 1 := by omega
  -- Step 1: Express (Fd1 h (h+1) + Gd1 h h) / 2 = ((3p+4)/2) * (p * X)
  let X : ℚ := (16 : ℚ) ^ h * (pochHalfNat h) ^ 4 / ((h.factorial : ℚ) * pochHalfNat (3 * h + 1))
  have hcomb : (Fd1 h (h + 1) + Gd1 h h) / 2 = ((3 * (p : ℚ) + 4) / 2) * ((p : ℚ) * X) := by
    unfold Fd1 Gd1 Hd1 X
    have hsub1 : (h : ℤ) - ((h + 1 : ℕ) : ℤ) = -((1 : ℕ) : ℤ) := by omega
    have hsub0 : (h : ℤ) - (h : ℤ) = 0 := sub_self _
    have h3h1 : 2 * h + 1 + h = 3 * h + 1 := by omega
    have h3h2 : 2 * h + 1 + (h + 1) = (3 * h + 1) + 1 := by omega
    rw [hsub1, hsub0, h3h1, h3h2, pochHalf_neg_natCast 1, pochHalf_natCast, pochHalf_natCast,
      pochHalf_natCast, pochHalf_natCast, pochHalfNat_succ h, pochHalfNat_succ (3 * h + 1)]
    have hp1 : pochHalfNat 1 = 1 / 2 := by simp [pochHalfNat]
    have hp0 : pochHalf 0 = 1 := by simp [pochHalf, pochHalfNat_zero]
    rw [hp1, hp0]
    have h2hq : 2 * (h : ℚ) + 1 = (p : ℚ) := by exact_mod_cast hp_eq
    have h6hq : 2 * ((3 * h + 1 : ℕ) : ℚ) + 1 = 3 * (p : ℚ) := by
      have : 2 * (3 * h + 1) + 1 = 3 * p := by omega
      exact_mod_cast this
    have h4hq : 4 * (h : ℚ) + 2 * (h : ℚ) + 3 = 3 * (p : ℚ) := by linarith
    rw [h6hq, h4hq, pow_succ (-1 : ℚ) h]
    have hsign : (-16 : ℚ) ^ h * (-1 : ℚ) ^ h = (16 : ℚ) ^ h := by
      rw [← mul_pow]; norm_num
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hfac_ne : (h.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
    have hpoch_ne : pochHalfNat (3 * h + 1) ≠ 0 := pochHalfNat_ne_zero _
    push_cast
    field_simp [hpq, hfac_ne, hpoch_ne]
    have hh_q : (h : ℚ) = ((p : ℚ) - 1) / 2 := by linarith
    rw [hsign, hh_q]
    ring
  -- Step 2: Simplify p * X = 2 * ((p-1)!)^3 / (4^h * (h!)^4 * ∏_{j=0}^{p-2} (p + 2*(j+1))/2)
  have hpoch_h : pochHalfNat h = ((p - 1).factorial : ℚ) / ((4 : ℚ) ^ h * (h.factorial : ℚ)) := by
    rw [pochHalfNat_eq_choose h]
    have hch := Nat.choose_mul_factorial_mul_factorial (show h ≤ 2 * h by omega)
    have hsub : 2 * h - h = h := by omega
    rw [hsub, h2h] at hch
    have hchq : (((2 * h).choose h : ℕ) : ℚ) * (h.factorial : ℚ) ^ 2 = ((p - 1).factorial : ℚ) := by
      have hq : (((p - 1).choose h * h.factorial * h.factorial : ℕ) : ℚ) = ((p - 1).factorial : ℚ) := by
        exact_mod_cast hch
      rw [h2h]
      push_cast at hq
      linarith
    have hfac_ne : (h.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
    have h4_ne : (4 : ℚ) ^ h ≠ 0 := pow_ne_zero h (by norm_num)
    field_simp [hfac_ne, h4_ne]
    linear_combination hchq
  let Qprod : ℚ := ∏ j ∈ Finset.range (p - 1), (((p + 2 * (j + 1) : ℕ) : ℚ) / 2)
  have hpoch_3h1 : pochHalfNat (3 * h + 1) = pochHalfNat h * ((p : ℚ) / 2) * Qprod := by
    unfold pochHalfNat Qprod
    have hsplit : 3 * h + 1 = (h + 1) + (p - 1) := by omega
    rw [hsplit, Finset.prod_range_add, Finset.prod_range_succ]
    have h2hq : (2 * (h : ℚ) + 1) / 2 = (p : ℚ) / 2 := by
      have : 2 * h + 1 = p := by omega
      exact_mod_cast congrArg (fun n : ℕ => (n : ℚ) / 2) this
    rw [h2hq]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro j _
    have heq : 2 * (h + 1 + j) + 1 = p + 2 * (j + 1) := by omega
    have heqq : 2 * ((h + 1 + j : ℕ) : ℚ) + 1 = ((p + 2 * (j + 1) : ℕ) : ℚ) := by
      exact_mod_cast heq
    rw [heqq]
  have hpX_eq : (p : ℚ) * X =
      2 * ((p - 1).factorial : ℚ) ^ 3 / ((4 : ℚ) ^ h * (h.factorial : ℚ) ^ 4 * Qprod) := by
    unfold X
    rw [hpoch_3h1]
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hph_ne : pochHalfNat h ≠ 0 := pochHalfNat_ne_zero h
    have hQ_ne : Qprod ≠ 0 := by
      unfold Qprod
      rw [Finset.prod_ne_zero_iff]
      intro j _
      positivity
    have hfac_ne : (h.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
    have h4_ne : (4 : ℚ) ^ h ≠ 0 := pow_ne_zero h (by norm_num)
    have hstep : (p : ℚ) * ((16 : ℚ) ^ h * (pochHalfNat h) ^ 4 /
        ((h.factorial : ℚ) * (pochHalfNat h * ((p : ℚ) / 2) * Qprod))) =
        2 * (16 : ℚ) ^ h * (pochHalfNat h) ^ 3 / ((h.factorial : ℚ) * Qprod) := by
      field_simp [hpq, hph_ne, hQ_ne, hfac_ne]
    rw [hstep, hpoch_h]
    have h16 : (16 : ℚ) ^ h = ((4 : ℚ) ^ h) ^ 2 := by
      rw [← pow_mul, mul_comm h 2, pow_mul]; norm_num
    rw [h16]
    field_simp [hfac_ne, h4_ne, hQ_ne]
  -- Step 3: Evaluate Qprod ≡ -1, 4^h ≡ 1, (h!)^4 ≡ 1, ((p-1)!)^3 ≡ -1 in ZMod p -> p*X ≡ 2
  have hQ_mod : RatModP p Qprod (-1 : ZMod p) := by
    have h1 : RatModP p Qprod (∏ j ∈ Finset.range (p - 1), ((j + 1 : ℕ) : ZMod p)) := by
      unfold Qprod
      apply RatModP_prod
      intro j _
      have hdiv := RatModP_div (RatModP_nat p (p + 2 * (j + 1))) (RatModP_ofNat p 2) h2ne
      have hsimp : ((p + 2 * (j + 1) : ℕ) : ZMod p) / (2 : ZMod p) = ((j + 1 : ℕ) : ZMod p) := by
        rw [div_eq_iff h2ne]
        push_cast
        simp [mul_comm]
      rwa [hsimp] at hdiv
    have hprod_eq : (∏ j ∈ Finset.range (p - 1), ((j + 1 : ℕ) : ZMod p)) = -1 := by
      rw [← Nat.cast_prod, prod_range_succ_eq_factorial, ZMod.wilsons_lemma p]
    rwa [hprod_eq] at h1
  have hwil : ((p - 1).factorial : ZMod p) = -1 := ZMod.wilsons_lemma p
  have h4h : ((4 : ZMod p) ^ h) = 1 := by
    have : (4 : ZMod p) ^ h = (2 : ZMod p) ^ (p - 1) := by
      have h42 : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
      rw [h42, ← pow_mul, h2h]
    rw [this]
    exact ZMod.pow_card_sub_one_eq_one h2ne
  have hfac4 : (h.factorial : ZMod p) ^ 4 = 1 := by
    have hf := factorial_pred_eq_neg_one_pow_mul_half_sq (p := p) hp2
    rw [hwil] at hf
    have hsq := congrArg (· ^ 2) hf
    have hneg1 : ((-1 : ZMod p) ^ h) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm h 2, pow_mul]; norm_num
    calc
      (h.factorial : ZMod p) ^ 4
          = ((-1 : ZMod p) ^ h) ^ 2 * ((h.factorial : ZMod p) ^ 2) ^ 2 := by rw [hneg1]; ring
      _ = (((-1 : ZMod p) ^ h * (h.factorial : ZMod p) ^ 2) ^ 2) := by ring
      _ = (-1 : ZMod p) ^ 2 := hsq.symm
      _ = 1 := by norm_num
  have hpX_mod : RatModP p ((p : ℚ) * X) 2 := by
    rw [hpX_eq]
    have hnum : RatModP p (2 * ((p - 1).factorial : ℚ) ^ 3) (-2 : ZMod p) := by
      have hr := RatModP_mul (RatModP_ofNat p 2) (RatModP_pow (RatModP_nat p (p - 1).factorial) 3)
      rw [hwil] at hr
      convert hr using 1
      norm_num
    have hden : RatModP p ((4 : ℚ) ^ h * (h.factorial : ℚ) ^ 4 * Qprod) (-1 : ZMod p) := by
      have hr := RatModP_mul
        (RatModP_mul (RatModP_pow (RatModP_ofNat p 4) h) (RatModP_pow (RatModP_nat p h.factorial) 4))
        hQ_mod
      rw [h4h, hfac4] at hr
      simpa using hr
    have hres := RatModP_div hnum hden (by simp)
    simpa using hres
  have hcoeff_mod : RatModP p ((3 * (p : ℚ) + 4) / 2) 2 := by
    have hpz : RatModP p (p : ℚ) 0 := by simpa [ZMod.natCast_self] using RatModP_nat p p
    have hnum : RatModP p (3 * (p : ℚ) + 4) (4 : ZMod p) := by
      simpa using RatModP_add (RatModP_mul (RatModP_ofNat p 3) hpz) (RatModP_ofNat p 4)
    have hres := RatModP_div hnum (RatModP_ofNat p 2) h2ne
    have h42 : (4 : ZMod p) / (2 : ZMod p) = 2 := by
      rw [div_eq_iff h2ne]; norm_num
    rwa [h42] at hres
  rw [hcomb]
  have hfinal := RatModP_mul hcoeff_mod hpX_mod
  norm_num at hfinal ⊢
  exact hfinal

private lemma P2_modEq (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (∑ j ∈ Finset.range (p / 2 + 1),
        (20 * (j : ℤ) + 7) * (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * U p (2 * j)) ≡
      (p : ℤ) * 7 [ZMOD (p : ℤ) ^ 2] := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  have h2h : 2 * h = p - 1 := by omega
  have hp_eq : 2 * h + 1 = p := by omega
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  apply modEq_sq_of_RatModP_div
  have hP2_cast : ((∑ j ∈ Finset.range (h + 1),
      (20 * (j : ℤ) + 7) * (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * U p (2 * j) : ℤ) : ℚ) =
      -∑ j ∈ Finset.range (h + 1), c j * (R p j : ℚ) := by
    have hparts := sum_P2_parts p h
    have hU0 : U p (2 * h + 2) = 0 := U_eq_zero_of_le p (2 * h + 2) (by omega)
    rw [hU0] at hparts
    simp only [Int.cast_zero, mul_zero, zero_sub] at hparts
    push_cast
    exact hparts
  rw [hP2_cast, Finset.sum_range_succ]
  -- Evaluate the last term -c h * R p h / p
  have hRh : R p h = -((p : ℤ) * ((h : ℤ) + 1)) := by
    unfold R
    have hc2 : p.choose (2 * h + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hc1 : p.choose (2 * h + 1) = 1 := by rw [hp_eq, Nat.choose_self]
    rw [hc2, hc1]
    have h2p : 2 * (p : ℤ) - 6 * (h : ℤ) - 3 = -(p : ℤ) := by omega
    rw [h2p]
    ring
  have hrew : (-(∑ j ∈ Finset.range h, c j * (R p j : ℚ) + c h * (R p h : ℚ))) / (p : ℚ) =
      (-(∑ j ∈ Finset.range h, c j * ((R p j : ℚ) / (p : ℚ)))) +
        (((2 * p - 1).choose (p - 1) : ℕ) : ℚ) * ((∑ r ∈ Finset.range (h + 1), Fd1 r 0) / 2) := by
    have hRhq : (R p h : ℚ) = -((p : ℚ) * ((h : ℚ) + 1)) := by exact_mod_cast hRh
    rw [hRhq, c_eq_sum_Fd1 h]
    have h4h1 : 4 * h + 1 = 2 * p - 1 := by omega
    rw [h4h1, h2h]
    have hh1 : (h : ℚ) + 1 ≠ 0 := by positivity
    rw [neg_add, add_div]
    congr 1
    · rw [neg_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    · field_simp [hpq, hh1]
  rw [hrew]
  -- Part A: interior terms j < h vanish mod p
  have hA : RatModP p (-(∑ j ∈ Finset.range h, c j * ((R p j : ℚ) / (p : ℚ)))) 0 := by
    have hsum0 : RatModP p (∑ j ∈ Finset.range h, c j * ((R p j : ℚ) / (p : ℚ)))
        (∑ _j ∈ Finset.range h, (0 : ZMod p)) := by
      apply RatModP_sum
      intro j hj
      have hjh : j < h := Finset.mem_range.mp hj
      obtain ⟨rj, hrj⟩ := c_isPInt (p := p) hp2 j hjh
      obtain ⟨qR, hqR⟩ := R_dvd_p_sq (p := p) hp2 hjh
      have hRq : (R p j : ℚ) / (p : ℚ) = (p : ℚ) * (qR : ℚ) := by
        have hq' : (R p j : ℚ) = (p : ℚ) ^ 2 * (qR : ℚ) := by exact_mod_cast hqR
        rw [hq']
        field_simp [hpq]
      rw [hRq]
      have hRp : RatModP p ((p : ℚ) * (qR : ℚ)) 0 := by
        have hpz : RatModP p (p : ℚ) 0 := by simpa [ZMod.natCast_self] using RatModP_nat p p
        simpa using RatModP_mul hpz (RatModP_int p qR)
      simpa using RatModP_mul hrj hRp
    simpa using RatModP_neg hsum0
  -- Part B: WZ rectangle gives (∑_{r=0}^h Fd1 r 0) / 2 ≡ 3 + 4 = 7 mod p
  have hWZ : RatModP p ((∑ r ∈ Finset.range (h + 1), Fd1 r 0) / 2) 7 := by
    rw [wz_rectangle h]
    have hsplit_r : ∑ r ∈ Finset.range (h + 1), Fd1 r (h + 1) =
        Fd1 0 (h + 1) + (∑ r ∈ Finset.Ico 1 h, Fd1 r (h + 1)) + Fd1 h (h + 1) := by
      rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range,
        Finset.sum_eq_sum_Ico_succ_bot (show 0 < h by omega)]
    rw [hsplit_r, Finset.sum_range_succ]
    have hrearr : (Fd1 0 (h + 1) + ∑ r ∈ Finset.Ico 1 h, Fd1 r (h + 1) + Fd1 h (h + 1) +
        (∑ k ∈ Finset.range h, Gd1 h k + Gd1 h h)) / 2 =
        Fd1 0 (h + 1) / 2 + (∑ r ∈ Finset.Ico 1 h, Fd1 r (h + 1) / 2) +
          (∑ k ∈ Finset.range h, Gd1 h k / 2) + (Fd1 h (h + 1) + Gd1 h h) / 2 := by
      rw [← Finset.sum_div, ← Finset.sum_div]
      ring
    rw [hrearr]
    have h0 := Fd1_zero_boundary (p := p) hp2
    have hmid : RatModP p (∑ r ∈ Finset.Ico 1 h, Fd1 r (h + 1) / 2) 0 := by
      have hs : RatModP p (∑ r ∈ Finset.Ico 1 h, Fd1 r (h + 1) / 2)
          (∑ _r ∈ Finset.Ico 1 h, (0 : ZMod p)) := by
        apply RatModP_sum
        intro r hr
        exact Fd1_mid_modP_zero hp5 (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2
      simpa using hs
    have hG : RatModP p (∑ k ∈ Finset.range h, Gd1 h k / 2) 0 := by
      have hs : RatModP p (∑ k ∈ Finset.range h, Gd1 h k / 2)
          (∑ _k ∈ Finset.range h, (0 : ZMod p)) := by
        apply RatModP_sum
        intro k hk
        exact Gd1_lt_modP_zero hp5 (Finset.mem_range.mp hk)
      simpa using hs
    have hcorner := corner_pair_modP (p := p) hp5
    have htot := RatModP_add (RatModP_add (RatModP_add h0 hmid) hG) hcorner
    norm_num at htot ⊢
    exact htot
  have hB : RatModP p
      ((((2 * p - 1).choose (p - 1) : ℕ) : ℚ) * ((∑ r ∈ Finset.range (h + 1), Fd1 r 0) / 2)) 7 := by
    have hch := RatModP_nat p ((2 * p - 1).choose (p - 1))
    rw [choose_two_mul_pred_zmod] at hch
    simpa using RatModP_mul hch hWZ
  simpa using RatModP_add hA hB

/-! ### Part 9: Main theorem (`OeisA179524.conjecture5`) -/

/-- For every odd prime $p$,
$\sum_{k=0}^{p-1} (20k + 17) a(k) \equiv p (10 (-1/p) + 7) \pmod{p^2}$,
where $a(k) = \sum_{j=0}^k (-4)^j \binom{k}{j}^2 \binom{k-j}{j}^2$. -/
public theorem conjecture5_proof (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ k ∈ Finset.range p,
      ((20 * (k : ℤ) + 17) *
        ∑ j ∈ Finset.range (k + 1),
          (-4 : ℤ) ^ j * (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2)) ≡
      (p : ℤ) * (10 * legendreSym p (-1) + 7) [ZMOD (p : ℤ) ^ 2] := by
  have hp_prime : p.Prime := Fact.out
  by_cases hp3 : p = 3
  · subst hp3
    have hleg : legendreSym 3 (-1) = -1 := by
      rw [legendreSym.at_neg_one (by decide)]
      decide
    rw [hleg]
    decide
  · have hp5 : 5 ≤ p := by
      have h2le := hp_prime.two_le
      have h4 : p ≠ 4 := by
        intro h
        subst h
        exact absurd hp_prime (by decide)
      omega
    have hodd := hp_prime.eq_two_or_odd.resolve_left hp2
    set h := p / 2
    have h2h : 2 * h + 1 = p := by omega
    have hswap : (∑ k ∈ Finset.range p,
        ((20 * (k : ℤ) + 17) *
          ∑ j ∈ Finset.range (k + 1),
            (-4 : ℤ) ^ j * (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2)) =
        (10 : ℤ) * ∑ j ∈ Finset.range (h + 1),
          (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
            ∑ k ∈ Finset.range p, (2 * (k : ℤ) + 1 - (2 * j : ℕ)) * (k.choose (2 * j) : ℤ) ^ 2 +
        ∑ j ∈ Finset.range (h + 1),
          (20 * (j : ℤ) + 7) * (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * U p (2 * j) := by
      have hinner : ∀ k ∈ Finset.range p,
          (20 * (k : ℤ) + 17) *
            ∑ j ∈ Finset.range (k + 1),
              (-4 : ℤ) ^ j * (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 =
          ∑ j ∈ Finset.range (h + 1),
            (20 * (k : ℤ) + 17) * ((-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2) := by
        intro k hk
        have hkp : k < p := Finset.mem_range.mp hk
        rw [Finset.mul_sum]
        have hrew : ∀ j ∈ Finset.range (k + 1),
            (20 * (k : ℤ) + 17) * ((-4 : ℤ) ^ j * (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2) =
            (20 * (k : ℤ) + 17) * ((-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2) := by
          intro j _
          have hc : (k.choose j : ℤ) * ((k - j).choose j : ℤ) =
              (k.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ) := by
            exact_mod_cast choose_mul_choose_sub k j
          linear_combination (20 * (k : ℤ) + 17) * (-4 : ℤ) ^ j *
            ((k.choose j : ℤ) * ((k - j).choose j : ℤ) + (k.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ)) * hc
        rw [Finset.sum_congr rfl hrew]
        have h1 : ∑ j ∈ Finset.range (k + 1),
            (20 * (k : ℤ) + 17) * ((-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2) =
            ∑ j ∈ Finset.range p,
              (20 * (k : ℤ) + 17) * ((-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2) := by
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro j _ hj
          have hjk : k < 2 * j := by
            simp only [Finset.mem_range] at hj
            omega
          rw [Nat.choose_eq_zero_of_lt hjk]
          simp
        have h2 : ∑ j ∈ Finset.range (h + 1),
            (20 * (k : ℤ) + 17) * ((-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2) =
            ∑ j ∈ Finset.range p,
              (20 * (k : ℤ) + 17) * ((-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2) := by
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro j _ hj
          have hjk : k < 2 * j := by
            simp only [Finset.mem_range] at hj
            omega
          rw [Nat.choose_eq_zero_of_lt hjk]
          simp
        exact h1.trans h2.symm
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      have hsplit : ∀ j ∈ Finset.range (h + 1),
          ∑ k ∈ Finset.range p,
            (20 * (k : ℤ) + 17) * ((-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2) =
          10 * ((-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
              ∑ k ∈ Finset.range p, (2 * (k : ℤ) + 1 - (2 * j : ℕ)) * (k.choose (2 * j) : ℤ) ^ 2) +
            (20 * (j : ℤ) + 7) * (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * U p (2 * j) := by
        intro j _
        unfold U
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro k _
        push_cast
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hswap]
    have hP1 := P1_modEq p hp2
    have hP2 := P2_modEq p hp5
    have hadd := hP1.add hP2
    convert hadd using 1
    ring

end Oeis179524Conj5
