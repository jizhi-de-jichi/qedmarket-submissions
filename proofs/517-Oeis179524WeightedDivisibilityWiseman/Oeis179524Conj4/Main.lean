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

public import Oeis179524Conj4.LimitBridge
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-!
# Proof of OEIS A179524 `conjecture4`

This module proves integrality of $c(j) = 6 M(j) + V_j(0)$ via a base-$p$ carry bound on the
four-binomial product $\binom{k-1}{m}\binom{2j+2}{j+1}\binom{2j-m}{j}\binom{2j+1}{k+j}$
and completes Zhi-Wei Sun's divisibility conjecture
$n \mid \sum_{k=0}^{n-1} (20k + 17) a(k)$ for all $n \ge 1$.
-/

namespace Oeis179524Conj4

/-! ### Part 7: Integrality of $c(j)$ via four-binomial base-$p$ carries and proof of `conjecture4` -/

private lemma six_M_is_int (j : ℕ) : ∃ z : ℤ, 6 * M j = (z : ℚ) := by
  have h1 : (2 * j + 2) * (4 * j + 2).choose (2 * j) =
      (2 * j + 1) * (4 * j + 2).choose (2 * j + 1) := by
    have h := Nat.choose_succ_right_eq (4 * j + 2) (2 * j)
    have hsub : 4 * j + 2 - 2 * j = 2 * j + 2 := by omega
    rw [hsub] at h
    linarith
  have h2 : (4 * j + 2).choose (2 * j + 1) = 2 * (4 * j + 1).choose (2 * j) := by
    have h := Nat.add_one_mul_choose_eq (4 * j + 1) (2 * j)
    have h42 : 4 * j + 1 + 1 = 4 * j + 2 := by omega
    rw [h42] at h
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 * j + 1 by omega)
    linarith
  have hle : (4 * j + 2).choose (2 * j) ≤ (4 * j + 2).choose (2 * j + 1) := by
    nlinarith
  have hcat : (j + 1) * ((4 * j + 2).choose (2 * j + 1) - (4 * j + 2).choose (2 * j)) =
      (4 * j + 1).choose (2 * j) := by
    have hmul : (2 * j + 2) * ((4 * j + 2).choose (2 * j + 1) - (4 * j + 2).choose (2 * j)) =
        (4 * j + 2).choose (2 * j + 1) := by
      rw [Nat.mul_sub_left_distrib, h1]
      have hstep : (2 * j + 2) * (4 * j + 2).choose (2 * j + 1) =
          (2 * j + 1) * (4 * j + 2).choose (2 * j + 1) + (4 * j + 2).choose (2 * j + 1) := by ring
      omega
    have h2mul : 2 * ((j + 1) * ((4 * j + 2).choose (2 * j + 1) - (4 * j + 2).choose (2 * j))) =
        2 * (4 * j + 1).choose (2 * j) := by
      calc
        2 * ((j + 1) * ((4 * j + 2).choose (2 * j + 1) - (4 * j + 2).choose (2 * j)))
            = (2 * j + 2) * ((4 * j + 2).choose (2 * j + 1) - (4 * j + 2).choose (2 * j)) := by ring
        _ = (4 * j + 2).choose (2 * j + 1) := hmul
        _ = 2 * (4 * j + 1).choose (2 * j) := h2
    omega
  refine ⟨3 * (((4 * j + 2).choose (2 * j + 1) - (4 * j + 2).choose (2 * j) : ℕ) : ℤ), ?_⟩
  unfold M
  have hq : ((j : ℚ) + 1) *
      ((((4 * j + 2).choose (2 * j + 1) - (4 * j + 2).choose (2 * j) : ℕ) : ℚ)) =
      (((4 * j + 1).choose (2 * j) : ℕ) : ℚ) := by
    exact_mod_cast hcat
  have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hj1]
  linarith

private lemma nat_div_add_div_le (a b d : ℕ) : a / d + b / d ≤ (a + b) / d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have h1 := Nat.div_add_mod a d
    have h2 := Nat.div_add_mod b d
    have h3 := Nat.div_add_mod (a + b) d
    have hlt := Nat.mod_lt (a + b) (Nat.pos_of_ne_zero hd)
    by_contra hlt2
    have hmul := Nat.mul_le_mul_left d (show (a + b) / d + 1 ≤ a / d + b / d by omega)
    rw [mul_add, mul_one, mul_add] at hmul
    omega

private lemma carry_eq_one_of_mod_ge (a b d : ℕ) (hd : 0 < d) (h : d ≤ a % d + b % d) :
    1 ≤ (a + b) / d - a / d - b / d := by
  have h1 := Nat.div_add_mod a d
  have h2 := Nat.div_add_mod b d
  have h3 := Nat.div_add_mod (a + b) d
  have hlt := Nat.mod_lt (a + b) hd
  have hge : a / d + b / d + 1 ≤ (a + b) / d := by nlinarith
  omega

private lemma four_carry_ge_one (j k m d : ℕ)
    (hk1 : 1 ≤ k) (hkj : k ≤ j + 1) (hmk : m ≤ k - 1)
    (hd_odd : d % 2 = 1) (hd3 : 3 ≤ d) (hdvd : d ∣ 2 * k - 1) :
    1 ≤ ((k - 1) / d - m / d - (k - 1 - m) / d) +
        ((2 * j + 2) / d - (j + 1) / d - (j + 1) / d) +
        ((2 * j - m) / d - j / d - (j - m) / d) +
        ((2 * j + 1) / d - (k + j) / d - (j + 1 - k) / d) := by
  have hd_pos : 0 < d := by omega
  set h := d / 2
  have hd_eq : d = 2 * h + 1 := by omega
  have hh1 : 1 ≤ h := by omega
  rcases hdvd with ⟨q, hq⟩
  have hq_odd : q % 2 = 1 := by
    have hmod := congrArg (· % 2) hq
    rw [Nat.mul_mod, hd_odd] at hmod
    omega
  have hk_mod : k % d = h + 1 := by
    have h2k : 2 * k = q * d + 1 := by rw [mul_comm q d]; omega
    have hdiv : k = (q / 2) * d + (h + 1) := by
      have : q = 2 * (q / 2) + 1 := by omega
      nlinarith
    rw [hdiv, mul_comm, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hk1_mod : (k - 1) % d = h := by
    have hdiv : k - 1 = (k / d) * d + h := by
      have hdm := Nat.div_add_mod k d
      rw [mul_comm] at hdm
      omega
    rw [hdiv, mul_comm, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hc1 : d ≤ m % d + (k - 1 - m) % d
  · have hcarry := carry_eq_one_of_mod_ge m (k - 1 - m) d hd_pos hc1
    rw [show m + (k - 1 - m) = k - 1 by omega] at hcarry
    omega
  · have hm_le : m % d ≤ h := by
      have h1 := Nat.div_add_mod m d
      have h2 := Nat.div_add_mod (k - 1 - m) d
      have h3 := Nat.div_add_mod (k - 1) d
      have hsum : m + (k - 1 - m) = k - 1 := by omega
      have hmod_sum : (m % d + (k - 1 - m) % d) % d = h := by
        rw [← Nat.add_mod, hsum, hk1_mod]
      rw [Nat.mod_eq_of_lt (by omega)] at hmod_sum
      omega
    by_cases hc2 : d ≤ (j + 1) % d + (j + 1) % d
    · have hcarry := carry_eq_one_of_mod_ge (j + 1) (j + 1) d hd_pos hc2
      rw [show (j + 1) + (j + 1) = 2 * j + 2 by omega] at hcarry
      omega
    · have hj1_le : (j + 1) % d ≤ h := by omega
      set x := j % d
      have hx_lt : x < d := Nat.mod_lt j hd_pos
      by_cases hx_top : x = 2 * h
      · have hjm_mod : (j - m) % d = 2 * h - m % d := by
          have h1 := Nat.div_add_mod j d
          have h2 := Nat.div_add_mod m d
          have h3 := Nat.div_add_mod (j - m) d
          have hmj : m ≤ j := by omega
          have hdiff : j - m = (j / d - m / d) * d + (2 * h - m % d) := by
            have : m / d ≤ j / d := Nat.div_le_div_right hmj
            have : (j / d - m / d) * d + (m / d) * d = (j / d) * d := by
              rw [← Nat.add_mul, Nat.sub_add_cancel this]
            rw [mul_comm d] at h1 h2
            omega
          rw [hdiff, mul_comm, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (by omega)
        have hc3 : d ≤ j % d + (j - m) % d := by
          rw [hjm_mod]
          change d ≤ x + (2 * h - m % d)
          omega
        have hcarry := carry_eq_one_of_mod_ge j (j - m) d hd_pos hc3
        rw [show j + (j - m) = 2 * j - m by omega] at hcarry
        omega
      · have hj1_eq : (j + 1) % d = x + 1 := by
          rw [Nat.add_mod]
          have h1d : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1d]
          exact Nat.mod_eq_of_lt (by omega)
        have hx_le : x ≤ h - 1 := by omega
        have hkj_mod : (k + j) % d = h + 1 + x := by
          rw [Nat.add_mod, hk_mod]
          exact Nat.mod_eq_of_lt (by omega)
        have hjk_mod : (j + 1 - k) % d = h + 1 + x := by
          have h1 := Nat.div_add_mod (j + 1) d
          have h2 := Nat.div_add_mod k d
          have hdiv_ge : k / d + 1 ≤ (j + 1) / d := by
            by_contra hlt
            have hle : (j + 1) / d ≤ k / d := by omega
            nlinarith
          have hdiff : j + 1 - k = ((j + 1) / d - k / d - 1) * d + (h + 1 + x) := by
            have hstep : ((j + 1) / d - k / d - 1) * d + (k / d) * d + d = ((j + 1) / d) * d := by
              have : ((j + 1) / d - k / d - 1) + k / d + 1 = (j + 1) / d := by omega
              nlinarith
            rw [mul_comm d] at h1 h2
            omega
          rw [hdiff, mul_comm, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (by omega)
        have hc4 : d ≤ (k + j) % d + (j + 1 - k) % d := by
          rw [hkj_mod, hjk_mod]; omega
        have hcarry := carry_eq_one_of_mod_ge (k + j) (j + 1 - k) d hd_pos hc4
        rw [show (k + j) + (j + 1 - k) = 2 * j + 1 by omega] at hcarry
        omega

private lemma padicValNat_choose_eq (p a b B : ℕ) [hp : Fact p.Prime] (hB : Nat.log p (a + b) < B) :
    padicValNat p ((a + b).choose a) =
      ∑ i ∈ Finset.Ico 1 B, ((a + b) / p ^ i - a / p ^ i - b / p ^ i) := by
  have ha : Nat.log p a < B := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hB
  have hb : Nat.log p b < B := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hB
  have hch := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + b by omega)
  rw [Nat.add_sub_cancel_left] at hch
  have h1 : padicValNat p ((a + b).choose a * a.factorial * b.factorial) =
      padicValNat p ((a + b).factorial) := by rw [hch]
  have hne_ch : (a + b).choose a ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hne_fa : a.factorial ≠ 0 := Nat.factorial_ne_zero a
  have hne_fb : b.factorial ≠ 0 := Nat.factorial_ne_zero b
  rw [padicValNat.mul (mul_ne_zero hne_ch hne_fa) hne_fb, padicValNat.mul hne_ch hne_fa,
    padicValNat_factorial hB, padicValNat_factorial ha, padicValNat_factorial hb] at h1
  have hsum :
      (∑ i ∈ Finset.Ico 1 B, ((a + b) / p ^ i - a / p ^ i - b / p ^ i)) +
        (∑ i ∈ Finset.Ico 1 B, a / p ^ i) + (∑ i ∈ Finset.Ico 1 B, b / p ^ i) =
      ∑ i ∈ Finset.Ico 1 B, (a + b) / p ^ i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hle := nat_div_add_div_le a b (p ^ i)
    omega
  omega

private lemma dvd_four_choose_prod (j k m : ℕ) (hk1 : 1 ≤ k) (hkj : k ≤ j + 1) (hmk : m ≤ k - 1) :
    (2 * k - 1) ∣
      (k - 1).choose m * (2 * j + 2).choose (j + 1) * (2 * j - m).choose j *
        (2 * j + 1).choose (k + j) := by
  set D := 2 * k - 1
  set N := (k - 1).choose m * (2 * j + 2).choose (j + 1) * (2 * j - m).choose j *
    (2 * j + 1).choose (k + j)
  have hD_ne : D ≠ 0 := by omega
  have hN_ne : N ≠ 0 := by
    have h1 : (k - 1).choose m ≠ 0 := (Nat.choose_pos hmk).ne'
    have h2 : (2 * j + 2).choose (j + 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have h3 : (2 * j - m).choose j ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have h4 : (2 * j + 1).choose (k + j) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
  rw [← Nat.factorization_le_iff_dvd hD_ne hN_ne]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def D hp, Nat.factorization_def N hp]
    set v := padicValNat p D
    by_cases hv : v = 0
    · omega
    · have hp_dvd : p ∣ D := by
        have hpow : p ^ v ∣ D := pow_padicValNat_dvd
        exact dvd_trans (dvd_pow_self p hv) hpow
      have hp_odd : p % 2 = 1 := by
        have hD_odd : D % 2 = 1 := by omega
        rcases hp_dvd with ⟨t, ht⟩
        have hmod := congrArg (· % 2) ht
        rw [hD_odd, Nat.mul_mod] at hmod
        rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
        · rw [h0] at hmod; omega
        · exact h1
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      set B := max (v + 1) (Nat.log p (2 * j + 2) + 1)
      have hB1 : Nat.log p (m + (k - 1 - m)) < B := by
        have : m + (k - 1 - m) ≤ 2 * j + 2 := by omega
        exact lt_of_le_of_lt (Nat.log_mono_right this) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
      have hB2 : Nat.log p ((j + 1) + (j + 1)) < B := by
        rw [show (j + 1) + (j + 1) = 2 * j + 2 by omega]
        exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      have hB3 : Nat.log p (j + (j - m)) < B := by
        have : j + (j - m) ≤ 2 * j + 2 := by omega
        exact lt_of_le_of_lt (Nat.log_mono_right this) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
      have hB4 : Nat.log p ((k + j) + (j + 1 - k)) < B := by
        have : (k + j) + (j + 1 - k) ≤ 2 * j + 2 := by omega
        exact lt_of_le_of_lt (Nat.log_mono_right this) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
      have hN_val : padicValNat p N =
          padicValNat p ((k - 1).choose m) + padicValNat p ((2 * j + 2).choose (j + 1)) +
            padicValNat p ((2 * j - m).choose j) + padicValNat p ((2 * j + 1).choose (k + j)) := by
        have h1 : (k - 1).choose m ≠ 0 := (Nat.choose_pos hmk).ne'
        have h2 : (2 * j + 2).choose (j + 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
        have h3 : (2 * j - m).choose j ≠ 0 := (Nat.choose_pos (by omega)).ne'
        have h4 : (2 * j + 1).choose (k + j) ≠ 0 := (Nat.choose_pos (by omega)).ne'
        simp only [N]
        rw [padicValNat.mul (mul_ne_zero (mul_ne_zero h1 h2) h3) h4,
          padicValNat.mul (mul_ne_zero h1 h2) h3, padicValNat.mul h1 h2]
      rw [hN_val]
      have hc1 := padicValNat_choose_eq p m (k - 1 - m) B hB1
      rw [show m + (k - 1 - m) = k - 1 by omega] at hc1
      have hc2 := padicValNat_choose_eq p (j + 1) (j + 1) B hB2
      rw [show (j + 1) + (j + 1) = 2 * j + 2 by omega] at hc2
      have hc3 := padicValNat_choose_eq p j (j - m) B hB3
      rw [show j + (j - m) = 2 * j - m by omega] at hc3
      have hc4 := padicValNat_choose_eq p (k + j) (j + 1 - k) B hB4
      rw [show (k + j) + (j + 1 - k) = 2 * j + 1 by omega] at hc4
      rw [hc1, hc2, hc3, hc4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      have hsub : Finset.Ico 1 (v + 1) ⊆ Finset.Ico 1 B :=
        Finset.Ico_subset_Ico_right (le_max_left _ _)
      calc
        v = ∑ _i ∈ Finset.Ico 1 (v + 1), 1 := by simp [Nat.card_Ico]
        _ ≤ ∑ i ∈ Finset.Ico 1 (v + 1),
              (((k - 1) / p ^ i - m / p ^ i - (k - 1 - m) / p ^ i) +
                ((2 * j + 2) / p ^ i - (j + 1) / p ^ i - (j + 1) / p ^ i) +
                ((2 * j - m) / p ^ i - j / p ^ i - (j - m) / p ^ i) +
                ((2 * j + 1) / p ^ i - (k + j) / p ^ i - (j + 1 - k) / p ^ i)) := by
              refine Finset.sum_le_sum ?_
              intro i hi
              have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
              have hiv : i ≤ v := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
              have hpi_dvd : p ^ i ∣ 2 * k - 1 :=
                dvd_trans (pow_dvd_pow p hiv) pow_padicValNat_dvd
              have hpi_odd : (p ^ i) % 2 = 1 := by
                rcases hpi_dvd with ⟨t, ht⟩
                have hD_odd : (2 * k - 1) % 2 = 1 := by omega
                have hmod := congrArg (· % 2) ht
                rw [hD_odd, Nat.mul_mod] at hmod
                rcases Nat.mod_two_eq_zero_or_one (p ^ i) with h0 | h1
                · rw [h0] at hmod; omega
                · exact h1
              have hpi3 : 3 ≤ p ^ i :=
                le_trans hp3 (by simpa using Nat.pow_le_pow_right (show 1 ≤ p by omega) hi1)
              exact four_carry_ge_one j k m (p ^ i) hk1 hkj hmk hpi_odd hpi3 hpi_dvd
        _ ≤ ∑ i ∈ Finset.Ico 1 B,
              (((k - 1) / p ^ i - m / p ^ i - (k - 1 - m) / p ^ i) +
                ((2 * j + 2) / p ^ i - (j + 1) / p ^ i - (j + 1) / p ^ i) +
                ((2 * j - m) / p ^ i - j / p ^ i - (j - m) / p ^ i) +
                ((2 * j + 1) / p ^ i - (k + j) / p ^ i - (j + 1 - k) / p ^ i)) :=
              Finset.sum_le_sum_of_subset hsub
  · rw [Nat.factorization_eq_zero_of_not_prime D hp]
    exact Nat.zero_le _

private lemma TTerm_one (j : ℕ) :
    TTerm j 1 =
      -16 * (2 * (j : ℚ) + 1) ^ 2 / ((j : ℚ) + 1) * (-4 : ℚ) ^ j *
        (((2 * j).choose j : ℕ) : ℚ) ^ 2 := by
  unfold TTerm M
  have hp1 : pochHalf (1 : ℤ) = 1 / 2 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, pochHalf_natCast, pochHalfNat_succ, pochHalfNat_zero]
    norm_num
  have hpj1 : pochHalf ((j : ℤ) + 1) = ((2 * (j : ℚ) + 1) / 2) * pochHalfNat j := by
    rw [pochHalf_add_one, pochHalf_natCast]; push_cast; ring
  have hp2j1 : pochHalf (2 * (j : ℤ) + 2 - 1) = pochHalfNat (2 * j + 1) := by
    rw [show 2 * (j : ℤ) + 2 - 1 = ((2 * j + 1 : ℕ) : ℤ) by omega, pochHalf_natCast]
  rw [hp1, hpj1, hp2j1, pochHalf_natCast, pochHalfNat_eq_choose j, pochHalfNat_eq_choose (2 * j + 1)]
  have hch_2j : (((2 * (2 * j + 1)).choose (2 * j + 1) : ℕ) : ℚ) =
      2 * (((4 * j + 1).choose (2 * j) : ℕ) : ℚ) := by
    have h := Nat.add_one_mul_choose_eq (4 * j + 1) (2 * j)
    have h2 : 2 * (2 * j + 1) = 4 * j + 1 + 1 := by omega
    rw [h2]
    have hq : (((4 * j + 1 + 1) * (4 * j + 1).choose (2 * j) : ℕ) : ℚ) =
        (((4 * j + 1 + 1).choose (2 * j + 1) * (2 * j + 1) : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hq
    apply mul_right_cancel₀ (show (2 * (j : ℚ) + 1) ≠ 0 by positivity)
    linarith
  have hfac_2j1 : (((2 * j + 1).factorial : ℕ) : ℚ) =
      (2 * (j : ℚ) + 1) * (((2 * j).choose j : ℕ) : ℚ) * (j.factorial : ℚ) ^ 2 := by
    rw [Nat.factorial_succ]
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at h
    have hq : (((2 * j).choose j : ℕ) : ℚ) * (j.factorial : ℚ) * (j.factorial : ℚ) =
        ((2 * j).factorial : ℚ) := by exact_mod_cast h
    push_cast; rw [← hq]; ring
  rw [hch_2j, hfac_2j1]
  have h1 : (((4 * j + 1).choose (2 * j) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h2 : (((2 * j).choose j : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h3 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : (j : ℚ) + 1 ≠ 0 := by positivity
  have h5 : 2 * (j : ℚ) + 1 ≠ 0 := by positivity
  have h6 : (4 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  have h16 : (-16 : ℚ) ^ j = (-4 : ℚ) ^ j * (4 : ℚ) ^ j := by rw [← mul_pow]; norm_num
  have hpow4 : (4 : ℚ) ^ (2 * j + 1) = 4 * ((4 : ℚ) ^ j) ^ 2 := by
    rw [pow_succ, mul_comm 2 j, pow_mul]; ring
  simp only [show (1 : ℤ) % 2 ≠ 0 by omega, ↓reduceIte]
  rw [h16, hpow4]
  field_simp [h1, h2, h3, h4, h5, h6]
  ring

private lemma rat_term_cancel
    {s1 s2 s3 s4 f_km1 f_2j1k f_kj f_j f_2j1 c_jm c_2j1m c_2jmk c_2j2 c_jk c_2jj
     c_km c_2jmj c_2j1kj qk qj1 q2j1 Dk p4 : ℚ}
    (hd1 : f_kj ≠ 0) (hd2 : f_2j1 ≠ 0) (hd3 : qj1 ≠ 0) (hDk : Dk ≠ 0) (h4 : p4 ≠ 0)
    (hsign : s1 * s2 * s2 * s3 * (-1) = s4)
    (hfac : f_km1 ^ 2 * f_2j1k * f_j * (c_jm * c_2jmk) * (qk * c_jk) * (q2j1 ^ 2 * c_2jj ^ 2) =
      f_kj * f_2j1 * qj1 * (c_km * c_2jmj * c_2j1kj)) :
    (s1 / 4 * f_km1 ^ 2 * f_2j1k / f_kj * f_j / f_2j1 * (s2 * (c_jm * c_2j1m * c_2jmk))) *
        (s2 * 2 / Dk / (p4 * 4) * c_2j2 * qk * c_jk) *
        (-16 * q2j1 ^ 2 / qj1 * (s3 * p4) * c_2jj ^ 2) =
      2 * s4 * c_2j1m * (c_km * c_2j2 * c_2jmj * c_2j1kj / Dk) := by
  rw [← hsign]
  have hden : f_kj * f_2j1 * qj1 * Dk * p4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2) hd3) hDk) h4
  apply mul_right_cancel₀ hden
  have hL :
      ((s1 / 4 * f_km1 ^ 2 * f_2j1k / f_kj * f_j / f_2j1 * (s2 * (c_jm * c_2j1m * c_2jmk))) *
        (s2 * 2 / Dk / (p4 * 4) * c_2j2 * qk * c_jk) *
        (-16 * q2j1 ^ 2 / qj1 * (s3 * p4) * c_2jj ^ 2)) * (f_kj * f_2j1 * qj1 * Dk * p4) =
      2 * (s1 * s2 * s2 * s3 * (-1)) * c_2j1m * c_2j2 * p4 *
        (f_km1 ^ 2 * f_2j1k * f_j * (c_jm * c_2jmk) * (qk * c_jk) * (q2j1 ^ 2 * c_2jj ^ 2)) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    trans (f_kj⁻¹ * f_kj) * (f_2j1⁻¹ * f_2j1) * (qj1⁻¹ * qj1) * (Dk⁻¹ * Dk) * (p4⁻¹ * p4) *
        ((4 : ℚ)⁻¹ * (4 : ℚ)⁻¹ * (-16) * 2) *
        ((s1 * s2 * s2 * s3) * c_2j1m * c_2j2 * p4 *
          (f_km1 ^ 2 * f_2j1k * f_j * (c_jm * c_2jmk) * (qk * c_jk) * (q2j1 ^ 2 * c_2jj ^ 2)))
    · ring
    · have hc : (4 : ℚ)⁻¹ * (4 : ℚ)⁻¹ * (-16) * 2 = -2 := by norm_num
      rw [inv_mul_cancel₀ hd1, inv_mul_cancel₀ hd2, inv_mul_cancel₀ hd3,
        inv_mul_cancel₀ hDk, inv_mul_cancel₀ h4, hc]
      ring
  have hR :
      (2 * (s1 * s2 * s2 * s3 * (-1)) * c_2j1m * (c_km * c_2j2 * c_2jmj * c_2j1kj / Dk)) *
        (f_kj * f_2j1 * qj1 * Dk * p4) =
      2 * (s1 * s2 * s2 * s3 * (-1)) * c_2j1m * c_2j2 * p4 *
        (f_kj * f_2j1 * qj1 * (c_km * c_2jmj * c_2j1kj)) := by
    calc
      (2 * (s1 * s2 * s2 * s3 * (-1)) * c_2j1m * (c_km * c_2j2 * c_2jmj * c_2j1kj / Dk)) *
          (f_kj * f_2j1 * qj1 * Dk * p4)
          = (2 * (s1 * s2 * s2 * s3 * (-1)) * c_2j1m * f_kj * f_2j1 * qj1 * p4) *
              ((c_km * c_2j2 * c_2jmj * c_2j1kj / Dk) * Dk) := by ring
      _ = (2 * (s1 * s2 * s2 * s3 * (-1)) * c_2j1m * f_kj * f_2j1 * qj1 * p4) *
              (c_km * c_2j2 * c_2jmj * c_2j1kj) := by rw [div_mul_cancel₀ _ hDk]
      _ = 2 * (s1 * s2 * s2 * s3 * (-1)) * c_2j1m * c_2j2 * p4 *
              (f_kj * f_2j1 * qj1 * (c_km * c_2jmj * c_2j1kj)) := by ring
  rw [hL, hR, hfac]

private lemma VTerm_zero_eq (j : ℕ) :
    VTerm j 0 =
      ∑ k ∈ Finset.Icc 1 (j + 1), ∑ m ∈ Finset.range k,
        (2 * (-1 : ℚ) ^ (j + k - 1) * (((2 * j + 1).choose m : ℕ) : ℚ) *
          ((((k - 1).choose m * (2 * j + 2).choose (j + 1) * (2 * j - m).choose j *
            (2 * j + 1).choose (k + j) : ℕ) : ℚ) / (2 * (k : ℚ) - 1))) := by
    unfold VTerm
    simp only [Nat.cast_zero, mul_zero, sub_zero, one_pow, one_mul]
    unfold hPoly
    rw [Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkj : k ≤ j + 1 := (Finset.mem_Icc.mp hk).2
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [lagrangeBasis_eval_half j k hk, TTerm_one j]
    unfold hVal
    rw [SAlt_eq_pos j k hk1 hkj]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro m hm
    have hmk : m ≤ k - 1 := by
      have := Finset.mem_range.mp hm
      omega
    -- Algebraic cancellation of factorials and powers of 4
    have hch_2j : (((2 * j).choose j : ℕ) : ℚ) * (j.factorial : ℚ) ^ 2 = ((2 * j).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
      rw [show 2 * j - j = j by omega] at h
      have hq : (((2 * j).choose j : ℕ) : ℚ) * (j.factorial : ℚ) * (j.factorial : ℚ) =
          ((2 * j).factorial : ℚ) := by exact_mod_cast h
      linarith
    have hfac_2j1 : ((2 * j + 1).factorial : ℚ) = (2 * (j : ℚ) + 1) * ((2 * j).factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hch_jk : (((j + 1).choose k : ℕ) : ℚ) * (k.factorial : ℚ) * ((j + 1 - k).factorial : ℚ) =
        ((j + 1).factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkj
    have hfac_k : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
    have hfac_j1 : ((j + 1).factorial : ℚ) = ((j : ℚ) + 1) * (j.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hch_km : (((k - 1).choose m : ℕ) : ℚ) * (m.factorial : ℚ) *
        ((k - 1 - m).factorial : ℚ) = ((k - 1).factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
    have hch_jm : (((j).choose m : ℕ) : ℚ) * (m.factorial : ℚ) * ((j - m).factorial : ℚ) =
        (j.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show m ≤ j by omega)
    have hch_2jm : (((2 * j - m).choose (k - 1 - m) : ℕ) : ℚ) * ((k - 1 - m).factorial : ℚ) *
        ((2 * j + 1 - k).factorial : ℚ) = ((2 * j - m).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k - 1 - m ≤ 2 * j - m by omega)
      rw [show 2 * j - m - (k - 1 - m) = 2 * j + 1 - k by omega] at h
      exact_mod_cast h
    have hch_2jmj : (((2 * j - m).choose j : ℕ) : ℚ) * (j.factorial : ℚ) * ((j - m).factorial : ℚ) =
        ((2 * j - m).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j - m by omega)
      rw [show 2 * j - m - j = j - m by omega] at h
      exact_mod_cast h
    have hch_2j1kj : (((2 * j + 1).choose (k + j) : ℕ) : ℚ) * ((k + j).factorial : ℚ) *
        ((j + 1 - k).factorial : ℚ) = ((2 * j + 1).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k + j ≤ 2 * j + 1 by omega)
      rw [show 2 * j + 1 - (k + j) = j + 1 - k by omega] at h
      exact_mod_cast h
    have hsign :
        (-1 : ℚ) ^ k * (-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ j * (-1) =
        (-1 : ℚ) ^ (j + k - 1) := by
      have hsq : (-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - 1) = 1 := by rw [← mul_pow]; norm_num
      have hkp : (-1 : ℚ) ^ k * (-1) = (-1 : ℚ) ^ (k - 1) := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
        rw [Nat.add_sub_cancel, pow_succ]
        ring
      have hadd : (-1 : ℚ) ^ j * (-1 : ℚ) ^ (k - 1) = (-1 : ℚ) ^ (j + k - 1) := by
        rw [← pow_add, show j + (k - 1) = j + k - 1 by omega]
      calc
        (-1 : ℚ) ^ k * (-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ j * (-1)
            = (-1 : ℚ) ^ j * ((-1 : ℚ) ^ k * (-1)) *
                ((-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - 1)) := by ring
        _ = (-1 : ℚ) ^ j * (-1 : ℚ) ^ (k - 1) * 1 := by rw [hkp, hsq]
        _ = (-1 : ℚ) ^ (j + k - 1) := by rw [mul_one, hadd]
    have hfac_eq :
        ((k - 1).factorial : ℚ) ^ 2 * ((2 * j + 1 - k).factorial : ℚ) * (j.factorial : ℚ) *
          (((j.choose m : ℕ) : ℚ) * (((2 * j - m).choose (k - 1 - m) : ℕ) : ℚ)) *
          ((k : ℚ) * (((j + 1).choose k : ℕ) : ℚ)) *
          ((2 * (j : ℚ) + 1) ^ 2 * (((2 * j).choose j : ℕ) : ℚ) ^ 2) =
        ((k + j).factorial : ℚ) * ((2 * j + 1).factorial : ℚ) * ((j : ℚ) + 1) *
          ((((k - 1).choose m : ℕ) : ℚ) * (((2 * j - m).choose j : ℕ) : ℚ) *
            (((2 * j + 1).choose (k + j) : ℕ) : ℚ)) := by
      have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hkm_ne : ((k - 1 - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hjm_ne : ((j - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hjk_ne : ((j + 1 - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmul_ne : (m.factorial : ℚ) * ((k - 1 - m).factorial : ℚ) * ((j - m).factorial : ℚ) *
          ((j + 1 - k).factorial : ℚ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hm_ne hkm_ne) hjm_ne) hjk_ne
      apply mul_right_cancel₀ hmul_ne
      have hL1 : ((k : ℚ) * (((j + 1).choose k : ℕ) : ℚ)) * ((k - 1).factorial : ℚ) *
          ((j + 1 - k).factorial : ℚ) = ((j : ℚ) + 1) * (j.factorial : ℚ) := by
        rw [← hfac_j1, ← hch_jk, hfac_k]; ring
      have hL2 : ((2 * (j : ℚ) + 1) * (((2 * j).choose j : ℕ) : ℚ)) * (j.factorial : ℚ) ^ 2 =
          ((2 * j + 1).factorial : ℚ) := by
        rw [hfac_2j1, ← hch_2j]; ring
      have hj_ne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hj3_ne : (j.factorial : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 hj_ne
      apply mul_right_cancel₀ hj3_ne
      calc
        ((k - 1).factorial : ℚ) ^ 2 * ((2 * j + 1 - k).factorial : ℚ) * (j.factorial : ℚ) *
            (((j.choose m : ℕ) : ℚ) * (((2 * j - m).choose (k - 1 - m) : ℕ) : ℚ)) *
            ((k : ℚ) * (((j + 1).choose k : ℕ) : ℚ)) *
            ((2 * (j : ℚ) + 1) ^ 2 * (((2 * j).choose j : ℕ) : ℚ) ^ 2) *
            ((m.factorial : ℚ) * ((k - 1 - m).factorial : ℚ) * ((j - m).factorial : ℚ) *
              ((j + 1 - k).factorial : ℚ)) * (j.factorial : ℚ) ^ 3
            = ((k - 1).factorial : ℚ) *
                (((j.choose m : ℕ) : ℚ) * (m.factorial : ℚ) * ((j - m).factorial : ℚ)) *
                ((((2 * j - m).choose (k - 1 - m) : ℕ) : ℚ) * ((k - 1 - m).factorial : ℚ) *
                  ((2 * j + 1 - k).factorial : ℚ)) *
                (((k : ℚ) * (((j + 1).choose k : ℕ) : ℚ)) * ((k - 1).factorial : ℚ) *
                  ((j + 1 - k).factorial : ℚ)) *
                (((2 * (j : ℚ) + 1) * (((2 * j).choose j : ℕ) : ℚ)) * (j.factorial : ℚ) ^ 2) ^ 2 := by
              ring
        _ = ((k - 1).factorial : ℚ) * (j.factorial : ℚ) * ((2 * j - m).factorial : ℚ) *
              (((j : ℚ) + 1) * (j.factorial : ℚ)) * ((2 * j + 1).factorial : ℚ) ^ 2 := by
              rw [hch_jm, hch_2jm, hL1, hL2]
        _ = (((k - 1).choose m : ℕ) : ℚ) * (m.factorial : ℚ) * ((k - 1 - m).factorial : ℚ) *
              ((((2 * j - m).choose j : ℕ) : ℚ) * (j.factorial : ℚ) * ((j - m).factorial : ℚ)) *
              ((((2 * j + 1).choose (k + j) : ℕ) : ℚ) * ((k + j).factorial : ℚ) *
                ((j + 1 - k).factorial : ℚ)) *
              (((2 * j + 1).factorial : ℚ) * ((j : ℚ) + 1) * (j.factorial : ℚ) ^ 2) := by
              rw [hch_km, hch_2jmj, hch_2j1kj]; ring
        _ = ((k + j).factorial : ℚ) * ((2 * j + 1).factorial : ℚ) * ((j : ℚ) + 1) *
              ((((k - 1).choose m : ℕ) : ℚ) * (((2 * j - m).choose j : ℕ) : ℚ) *
                (((2 * j + 1).choose (k + j) : ℕ) : ℚ)) *
              ((m.factorial : ℚ) * ((k - 1 - m).factorial : ℚ) * ((j - m).factorial : ℚ) *
                ((j + 1 - k).factorial : ℚ)) * (j.factorial : ℚ) ^ 3 := by ring
    have hd1 : ((k + j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd2 : ((2 * j + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd3 : (j : ℚ) + 1 ≠ 0 := by positivity
    have hDk : 2 * (k : ℚ) - 1 ≠ 0 := by
      have : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
      linarith
    have h4j : (-4 : ℚ) ^ j = (-1 : ℚ) ^ j * (4 : ℚ) ^ j := by rw [← mul_pow]; norm_num
    have h4ne : (4 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [h4j, pow_succ (4 : ℚ) j]
    exact rat_term_cancel hd1 hd2 hd3 hDk h4ne hsign hfac_eq

private lemma VTerm_zero_is_int (j : ℕ) (_hj : 1 ≤ j) : ∃ z : ℤ, VTerm j 0 = (z : ℚ) := by
  rw [VTerm_zero_eq j]
  have hinner_int : ∀ k ∈ Finset.Icc 1 (j + 1), ∀ m ∈ Finset.range k,
      ∃ z : ℤ,
        2 * (-1 : ℚ) ^ (j + k - 1) * (((2 * j + 1).choose m : ℕ) : ℚ) *
          ((((k - 1).choose m * (2 * j + 2).choose (j + 1) * (2 * j - m).choose j *
            (2 * j + 1).choose (k + j) : ℕ) : ℚ) / (2 * (k : ℚ) - 1)) = (z : ℚ) := by
    intro k hk m hm
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkj : k ≤ j + 1 := (Finset.mem_Icc.mp hk).2
    have hmk : m ≤ k - 1 := by have := Finset.mem_range.mp hm; omega
    obtain ⟨q, hq⟩ := dvd_four_choose_prod j k m hk1 hkj hmk
    refine ⟨2 * (-1 : ℤ) ^ (j + k - 1) * ((2 * j + 1).choose m : ℤ) * (q : ℤ), ?_⟩
    have h2k_ne : 2 * (k : ℚ) - 1 ≠ 0 := by
      have : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
      linarith
    have h2k_cast : ((2 * k - 1 : ℕ) : ℚ) = 2 * (k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hqq : (((k - 1).choose m * (2 * j + 2).choose (j + 1) * (2 * j - m).choose j *
        (2 * j + 1).choose (k + j) : ℕ) : ℚ) = (2 * (k : ℚ) - 1) * (q : ℚ) := by
      rw [← h2k_cast]
      exact_mod_cast hq
    rw [hqq, mul_div_cancel_left₀ _ h2k_ne]
    push_cast; ring
  have houter_int : ∀ k ∈ Finset.Icc 1 (j + 1),
      ∃ z : ℤ,
        ∑ m ∈ Finset.range k,
          (2 * (-1 : ℚ) ^ (j + k - 1) * (((2 * j + 1).choose m : ℕ) : ℚ) *
            ((((k - 1).choose m * (2 * j + 2).choose (j + 1) * (2 * j - m).choose j *
              (2 * j + 1).choose (k + j) : ℕ) : ℚ) / (2 * (k : ℚ) - 1))) = (z : ℚ) := by
    intro k hk
    choose f hf using hinner_int k hk
    refine ⟨∑ m ∈ (Finset.range k).attach, f m.1 m.2, ?_⟩
    rw [Int.cast_sum, ← Finset.sum_attach (Finset.range k)]
    refine Finset.sum_congr rfl ?_
    intro m _
    exact hf m.1 m.2
  choose g hg using houter_int
  refine ⟨∑ k ∈ (Finset.Icc 1 (j + 1)).attach, g k.1 k.2, ?_⟩
  rw [Int.cast_sum, ← Finset.sum_attach (Finset.Icc 1 (j + 1))]
  refine Finset.sum_congr rfl ?_
  intro k _
  exact hg k.1 k.2

private lemma c_is_int (j : ℕ) : ∃ z : ℤ, c j = (z : ℚ) := by
  by_cases hj : j = 0
  · subst hj; exact ⟨7, by simp [c]⟩
  · have hj1 : 1 ≤ j := by omega
    obtain ⟨z1, hz1⟩ := six_M_is_int j
    obtain ⟨z2, hz2⟩ := VTerm_zero_is_int j hj1
    refine ⟨z1 + z2, ?_⟩
    rw [c_eq_six_M_add_V0 j hj1, hz1, hz2]
    push_cast; ring

/-- Complete elementary proof of OEIS A179524 `conjecture4`:
for all $n \ge 1$, $n \mid \sum_{k=0}^{n-1} (20k + 17) a(k)$. -/
theorem conjecture4_proof (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) ∣ ∑ k ∈ Finset.range n,
      (20 * (k : ℤ) + 17) *
        ∑ j ∈ Finset.range (k + 1),
          (-4 : ℤ) ^ j * (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 := by
  -- Step 1: rewrite inner product and interchange sums to P1 + P2
  have hrewrite :
      (∑ k ∈ Finset.range n,
        (20 * (k : ℤ) + 17) *
          ∑ j ∈ Finset.range (k + 1),
            (-4 : ℤ) ^ j * (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2) =
      (10 * (n : ℤ) * ∑ j ∈ Finset.range (n + 1),
        (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
          ((n - 1).choose (2 * j) : ℤ) * (n.choose (2 * j + 1) : ℤ)) +
      (∑ j ∈ Finset.range (n + 1),
        (20 * (j : ℤ) + 7) * (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * U n (2 * j)) := by
    have hinner :
        ∀ k ∈ Finset.range n,
          (20 * (k : ℤ) + 17) *
            ∑ j ∈ Finset.range (k + 1),
              (-4 : ℤ) ^ j * (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 =
          ∑ j ∈ Finset.range (n + 1),
            ((10 * (2 * (k : ℤ) + 1 - (2 * j : ℕ)) + (20 * (j : ℤ) + 7)) *
              (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2) := by
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      have hext :
          ∑ j ∈ Finset.range (k + 1),
            (-4 : ℤ) ^ j * (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 =
          ∑ j ∈ Finset.range (n + 1),
            (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2 := by
        have h1 :
            ∑ j ∈ Finset.range (k + 1),
              (-4 : ℤ) ^ j * (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 =
            ∑ j ∈ Finset.range (k + 1),
              (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro j _
          have hm : (k.choose j : ℤ) * ((k - j).choose j : ℤ) =
              (k.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ) := by
            exact_mod_cast choose_mul_choose_sub k j
          calc
            (-4 : ℤ) ^ j * (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2
                = (-4 : ℤ) ^ j * ((k.choose j : ℤ) * ((k - j).choose j : ℤ)) ^ 2 := by ring
            _ = (-4 : ℤ) ^ j * ((k.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ)) ^ 2 := by rw [hm]
            _ = (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2 := by ring
        rw [h1]
        refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
        intro j _ hjk
        have hkj : k < 2 * j := by
          have : k + 1 ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hjk)
          omega
        rw [Nat.choose_eq_zero_of_lt hkj]
        simp
      rw [hext, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      push_cast; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    have hsplit_j :
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range n,
          (10 * (2 * (k : ℤ) + 1 - (2 * j : ℕ)) + (20 * (j : ℤ) + 7)) *
            (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2 =
        (∑ j ∈ Finset.range (n + 1),
          10 * (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
            ∑ k ∈ Finset.range n, (2 * (k : ℤ) + 1 - ((2 * j : ℕ) : ℤ)) * (k.choose (2 * j) : ℤ) ^ 2) +
        (∑ j ∈ Finset.range (n + 1),
          (20 * (j : ℤ) + 7) * (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * U n (2 * j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      unfold U
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      ring
    rw [hsplit_j]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [sum_weight_choose_sq_eq n (2 * j) hn]
    ring
  rw [hrewrite]
  refine dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) ?_
  choose cInt hcInt using c_is_int
  have hP2_eq :
      ∑ j ∈ Finset.range (n + 1),
        (20 * (j : ℤ) + 7) * (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * U n (2 * j) =
      -∑ j ∈ Finset.range (n + 1), cInt j * R n j := by
    have hq := sum_P2_parts n n
    have hU0 : U n (2 * n + 2) = 0 := U_eq_zero_of_le n (2 * n + 2) (by omega)
    rw [hU0] at hq
    simp only [Int.cast_zero, mul_zero, zero_sub] at hq
    have hq' :
        ((∑ j ∈ Finset.range (n + 1),
          (20 * (j : ℤ) + 7) * (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * U n (2 * j) : ℤ) : ℚ) =
        ((-∑ j ∈ Finset.range (n + 1), cInt j * R n j : ℤ) : ℚ) := by
      push_cast
      rw [hq]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [hcInt j]
    exact_mod_cast hq'
  rw [hP2_eq]
  apply dvd_neg.mpr
  apply Finset.dvd_sum
  intro j _
  exact dvd_mul_of_dvd_right (R_dvd n j hn) _

end Oeis179524Conj4

