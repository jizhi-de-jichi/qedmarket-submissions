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

public import Oeis179524Conj4.LeadingCoeff
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Asymptotic WZ-Gosper bridge for OEIS A179524 `conjecture4`

This module telescopes $\sum_{k=0}^{K-1} M(j) G_{d1}(j, k) = V_j(0) - V_j(K)$ and takes
$K 	o \infty$ via elementary $O(1/K)$ rational bounds to prove $c(j) = 6 M(j) + V_j(0)$.
-/

namespace Oeis179524Conj4

def TTerm (j : ℕ) (m : ℤ) : ℚ :=
  M j * 8 * (2 * (j : ℚ) + 1) ^ 2 * (-16 : ℚ) ^ j *
    ((if m % 2 = 0 then (1 : ℚ) else -1)) *
    (pochHalf j) ^ 2 * pochHalf ((j : ℤ) + m) /
    ((j.factorial : ℚ) * (pochHalf m) ^ 2 * pochHalf (2 * (j : ℤ) + 2 - m))

private lemma TTerm_neg_nat (j k : ℕ) : TTerm j (-(k : ℤ)) = M j * Gd1 j k := by
  unfold TTerm Gd1 Hd1
  have hparity : (if (-(k : ℤ)) % 2 = 0 then (1 : ℚ) else -1) = (-1 : ℚ) ^ k := by
    have hmod : (-(k : ℤ)) % 2 = 0 ↔ Even k := by
      constructor
      · intro h
        have hdvd : (2 : ℤ) ∣ -(k : ℤ) := Int.dvd_of_emod_eq_zero h
        have hdvd2 : (2 : ℤ) ∣ (k : ℤ) := dvd_neg.mp hdvd
        rcases hdvd2 with ⟨t, ht⟩
        exact ⟨t.toNat, by omega⟩
      · rintro ⟨t, rfl⟩
        have : -((t + t : ℕ) : ℤ) = 2 * (-(t : ℤ)) := by push_cast; ring
        rw [this, Int.mul_emod_right]
    split_ifs with h
    · exact (Even.neg_one_pow (hmod.mp h)).symm
    · have hodd : Odd k := Nat.not_even_iff_odd.mp (fun he => h (hmod.mpr he))
      exact (Odd.neg_one_pow hodd).symm
  rw [hparity]
  have hp_neg : pochHalf (-(k : ℤ)) ^ 2 = 1 / (pochHalf (k : ℤ)) ^ 2 := by
    rw [pochHalf_neg_natCast, pochHalf_natCast, div_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hp_2j2 : pochHalf (2 * (j : ℤ) + 2 - -(k : ℤ)) =
      ((4 * (j : ℚ) + 2 * (k : ℚ) + 3) / 2) * pochHalf ((2 * j + 1 + k : ℕ) : ℤ) := by
    have heq : 2 * (j : ℤ) + 2 - -(k : ℤ) = ((2 * j + 1 + k : ℕ) : ℤ) + 1 := by omega
    rw [heq, pochHalf_add_one]
    push_cast; ring
  have hsub : (j : ℤ) + -(k : ℤ) = (j : ℤ) - (k : ℤ) := by omega
  rw [hp_neg, hp_2j2, hsub]
  have h1 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : pochHalf (k : ℤ) ≠ 0 := pochHalf_ne_zero _
  have h3 : pochHalf ((2 * j + 1 + k : ℕ) : ℤ) ≠ 0 := pochHalf_ne_zero _
  have h4 : 4 * (j : ℚ) + 2 * (k : ℚ) + 3 ≠ 0 := by positivity
  field_simp [h1, h2, h3, h4]
  ring

private lemma TTerm_step (j : ℕ) (m : ℤ) :
    (2 * (m : ℚ) + 1) ^ 2 * TTerm j (m + 1) =
      -(2 * (j : ℚ) + 2 * (m : ℚ) + 1) * (4 * (j : ℚ) - 2 * (m : ℚ) + 3) * TTerm j m := by
  unfold TTerm
  have hpar : (if (m + 1) % 2 = 0 then (1 : ℚ) else -1) =
      -(if m % 2 = 0 then (1 : ℚ) else -1) := by
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp [hm, hm1]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp [hm, hm1]
  have h1 : pochHalf ((j : ℤ) + (m + 1)) = ((j : ℚ) + (m : ℚ) + 1 / 2) * pochHalf ((j : ℤ) + m) := by
    rw [show (j : ℤ) + (m + 1) = ((j : ℤ) + m) + 1 by omega, pochHalf_add_one]
    push_cast; ring
  set E : ℚ := 2 * (m : ℚ) + 1
  set D : ℚ := 4 * (j : ℚ) - 2 * (m : ℚ) + 3
  have h2 : pochHalf (m + 1) = (E / 2) * pochHalf m := by
    rw [pochHalf_add_one]; simp only [E]; ring
  have h3 : pochHalf (2 * (j : ℤ) + 2 - m) =
      (D / 2) * pochHalf (2 * (j : ℤ) + 2 - (m + 1)) := by
    rw [show 2 * (j : ℤ) + 2 - m = (2 * (j : ℤ) + 2 - (m + 1)) + 1 by omega, pochHalf_add_one]
    simp only [D]; push_cast; ring
  have hE : E ≠ 0 := by
    intro h0
    dsimp only [E] at h0
    have h2m : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h0
    omega
  have hD : D ≠ 0 := by
    intro h0
    dsimp only [D] at h0
    have h2jm : (4 * (j : ℤ) - 2 * m + 3 : ℤ) = 0 := by exact_mod_cast h0
    omega
  have ha : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb : pochHalf m ≠ 0 := pochHalf_ne_zero _
  have hc : pochHalf (2 * (j : ℤ) + 2 - (m + 1)) ≠ 0 := pochHalf_ne_zero _
  rw [hpar, h1, h2, h3]
  field_simp [ha, hb, hc, hE, hD]

noncomputable def VTerm (j k : ℕ) : ℚ :=
  (1 - 2 * (k : ℚ)) ^ 2 * (hPoly j).eval (1 / 2 - (k : ℚ)) * TTerm j (1 - (k : ℤ))

private lemma VTerm_sub_succ (j k : ℕ) :
    VTerm j k - VTerm j (k + 1) = M j * Gd1 j k := by
  unfold VTerm
  rw [← TTerm_neg_nat j k]
  have h1 : (1 - ((k + 1 : ℕ) : ℤ)) = -(k : ℤ) := by omega
  have h2 : (1 - (k : ℤ)) = -(k : ℤ) + 1 := by omega
  rw [h1, h2]
  have hstep := TTerm_step j (-(k : ℤ))
  have hrec := hPoly_eval_rec j (-((k : ℚ)) - 1 / 2)
  have harg1 : (1 / 2 - ((k + 1 : ℕ) : ℚ)) = -((k : ℚ)) - 1 / 2 := by push_cast; ring
  have harg2 : (1 / 2 - (k : ℚ)) = (-((k : ℚ)) - 1 / 2) + 1 := by ring
  rw [harg1, harg2]
  have hstep' : (1 - 2 * (k : ℚ)) ^ 2 * TTerm j (-(k : ℤ) + 1) =
      -(2 * (j : ℚ) - 2 * (k : ℚ) + 1) * (4 * (j : ℚ) + 2 * (k : ℚ) + 3) * TTerm j (-(k : ℤ)) := by
    push_cast at hstep
    linear_combination hstep
  calc
    (1 - 2 * (k : ℚ)) ^ 2 * (hPoly j).eval (-(k : ℚ) - 1 / 2 + 1) * TTerm j (-(k : ℤ) + 1) -
        (1 - 2 * ((k + 1 : ℕ) : ℚ)) ^ 2 * (hPoly j).eval (-(k : ℚ) - 1 / 2) * TTerm j (-(k : ℤ))
        = (hPoly j).eval (-(k : ℚ) - 1 / 2 + 1) *
            ((1 - 2 * (k : ℚ)) ^ 2 * TTerm j (-(k : ℤ) + 1)) -
          (1 - 2 * ((k + 1 : ℕ) : ℚ)) ^ 2 * (hPoly j).eval (-(k : ℚ) - 1 / 2) *
            TTerm j (-(k : ℤ)) := by ring
    _ = (-(2 * (j : ℚ) - 2 * (k : ℚ) + 1) * (4 * (j : ℚ) + 2 * (k : ℚ) + 3) *
            (hPoly j).eval (-(k : ℚ) - 1 / 2 + 1) -
          (1 - 2 * ((k + 1 : ℕ) : ℚ)) ^ 2 * (hPoly j).eval (-(k : ℚ) - 1 / 2)) *
            TTerm j (-(k : ℤ)) := by rw [hstep']; ring
    _ = (4 * (-(-(k : ℚ) - 1 / 2 + (j : ℚ) + 1) * (2 * (j : ℚ) + 1 - (-(k : ℚ) - 1 / 2)) *
            (hPoly j).eval (-(k : ℚ) - 1 / 2 + 1) -
          (-(k : ℚ) - 1 / 2) ^ 2 * (hPoly j).eval (-(k : ℚ) - 1 / 2))) * TTerm j (-(k : ℤ)) := by
          push_cast; ring
    _ = 4 * (1 / 4) * TTerm j (-(k : ℤ)) := by rw [hrec]
    _ = TTerm j (-(k : ℤ)) := by ring

private lemma c_sub_VTerm_zero (j K : ℕ) :
    c j - VTerm j 0 = M j * (∑ r ∈ Finset.range (j + 1), Fd1 r K) - VTerm j K := by
  rw [c_eq_sum_Fd1 j, wz_rectangle j K, mul_add]
  have htele : M j * ∑ k ∈ Finset.range K, Gd1 j k = VTerm j 0 - VTerm j K := by
    rw [Finset.mul_sum]
    have h := Finset.sum_range_sub' (fun k => VTerm j k) K
    rw [← h]
    refine Finset.sum_congr rfl ?_
    intro k _
    exact (VTerm_sub_succ j k).symm
  rw [htele]
  ring

private lemma rat_exists_nat_gt (q : ℚ) : ∃ K : ℕ, q < (K : ℚ) := by
  refine ⟨q.num.toNat + 1, ?_⟩
  have hden1 : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.pos
  have hnum_le : (q.num : ℚ) ≤ (q.num.toNat : ℚ) := by
    have : q.num ≤ (q.num.toNat : ℤ) := Int.self_le_toNat q.num
    exact_mod_cast this
  have hq_le : q ≤ (q.num.toNat : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    have hden_pos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
    rw [div_le_iff₀ hden_pos]
    have hnn : (0 : ℚ) ≤ (q.num.toNat : ℚ) := Nat.cast_nonneg _
    nlinarith
  push_cast
  linarith

private lemma eq_of_abs_sub_le_div {x y : ℚ} (C : ℚ) (_hC : 0 ≤ C) (N : ℕ)
    (h : ∀ K : ℕ, N ≤ K → |x - y| ≤ C / (K : ℚ)) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨K, hK⟩ := rat_exists_nat_gt (max (N : ℚ) (C / |x - y|))
  have hKN : N ≤ K := by
    have : (N : ℚ) < (K : ℚ) := lt_of_le_of_lt (le_max_left _ _) hK
    exact_mod_cast this.le
  have hKpos : (0 : ℚ) < (K : ℚ) :=
    lt_of_le_of_lt (le_trans (Nat.cast_nonneg N) (le_max_left _ _)) hK
  have hCK : C / |x - y| < (K : ℚ) := lt_of_le_of_lt (le_max_right _ _) hK
  have hle := h K hKN
  have h1 : |x - y| * (K : ℚ) ≤ C := (le_div_iff₀ hKpos).mp hle
  have h2 : C < |x - y| * (K : ℚ) := by
    have := (div_lt_iff₀ hpos).mp hCK
    linarith
  linarith

private lemma abs_Fd1_zero_sub_neg_two (K : ℕ) (hK : 1 ≤ K) :
    |Fd1 0 K - (-2 : ℚ)| ≤ 8 / (K : ℚ) := by
  unfold Fd1
  rw [Hd1_zero_k]
  simp only [Nat.cast_zero]
  have hden : 2 * (K : ℚ) + 1 ≠ 0 := by positivity
  have heq : (20 * (0 : ℚ) - 2 * (K : ℚ) + 7) * (2 / (2 * (K : ℚ) + 1)) - (-2 : ℚ) =
      16 / (2 * (K : ℚ) + 1) := by
    field_simp [hden]; ring
  rw [heq, abs_of_pos (by positivity)]
  have hKpos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (show 0 < K by omega)
  rw [div_le_div_iff₀ (by positivity) hKpos]
  linarith

private lemma abs_Fd1_pos_le (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ K : ℕ, r + 1 ≤ K → |Fd1 r K| ≤ C / (K : ℚ) := by
  refine ⟨(16 : ℚ) ^ r * (pochHalfNat r) ^ 2 / (r.factorial : ℚ) * (20 * (r : ℚ) + 9), by positivity, ?_⟩
  intro K hK
  have hKpos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (show 0 < K by omega)
  have hKge1 : (1 : ℚ) ≤ (K : ℚ) := by exact_mod_cast (show 1 ≤ K by omega)
  unfold Fd1 Hd1
  have hneg : (r : ℤ) - (K : ℤ) = -((K - r : ℕ) : ℤ) := by omega
  rw [hneg, pochHalf_neg_natCast, pochHalf_natCast, pochHalf_natCast, pochHalf_natCast]
  have hratio1 : pochHalfNat K / pochHalfNat (K - r) ≤ (K : ℚ) ^ r := by
    have hadd := pochHalfNat_add (K - r) r
    rw [show K - r + r = K by omega] at hadd
    rw [hadd, mul_div_cancel_left₀ _ (pochHalfNat_ne_zero _)]
    calc
      ∏ i ∈ Finset.range r, (((K - r : ℕ) : ℚ) + (i : ℚ) + 1 / 2)
          ≤ ∏ _i ∈ Finset.range r, (K : ℚ) := by
            gcongr with i hi
            have hir : i < r := Finset.mem_range.mp hi
            have hle : ((K - r : ℕ) : ℚ) + (i : ℚ) + 1 ≤ (K : ℚ) := by
              rw [Nat.cast_sub (by omega)]
              have : (i : ℚ) + 1 ≤ (r : ℚ) := by exact_mod_cast (show i + 1 ≤ r by omega)
              linarith
            linarith
      _ = (K : ℚ) ^ r := by simp
  have hratio2 : (K : ℚ) ^ (2 * r + 1) ≤ pochHalfNat (2 * r + 1 + K) / pochHalfNat K := by
    have hadd := pochHalfNat_add K (2 * r + 1)
    rw [show K + (2 * r + 1) = 2 * r + 1 + K by omega] at hadd
    rw [hadd, mul_div_cancel_left₀ _ (pochHalfNat_ne_zero _)]
    calc
      (K : ℚ) ^ (2 * r + 1) = ∏ _i ∈ Finset.range (2 * r + 1), (K : ℚ) := by simp
      _ ≤ ∏ i ∈ Finset.range (2 * r + 1), ((K : ℚ) + (i : ℚ) + 1 / 2) := by
            gcongr with i _
            linarith [Nat.cast_nonneg (α := ℚ) i]
  have hpoch_bound :
      (pochHalfNat K) ^ 2 / (pochHalfNat (K - r) * pochHalfNat (2 * r + 1 + K)) ≤
        1 / (K : ℚ) ^ 2 := by
    have hp1 : 0 < pochHalfNat K := pochHalfNat_pos K
    have hp2 : 0 < pochHalfNat (K - r) := pochHalfNat_pos (K - r)
    have hp3 : 0 < pochHalfNat (2 * r + 1 + K) := pochHalfNat_pos _
    have hrew : (pochHalfNat K) ^ 2 / (pochHalfNat (K - r) * pochHalfNat (2 * r + 1 + K)) =
        (pochHalfNat K / pochHalfNat (K - r)) / (pochHalfNat (2 * r + 1 + K) / pochHalfNat K) := by
      field_simp [hp1.ne', hp2.ne', hp3.ne']
    rw [hrew]
    have hdiv_le :
        (pochHalfNat K / pochHalfNat (K - r)) / (pochHalfNat (2 * r + 1 + K) / pochHalfNat K) ≤
        (K : ℚ) ^ r / (K : ℚ) ^ (2 * r + 1) := by
      have hpos_d : 0 < (K : ℚ) ^ (2 * r + 1) := by positivity
      have hpos_p : 0 < pochHalfNat (2 * r + 1 + K) / pochHalfNat K := div_pos hp3 hp1
      rw [div_le_div_iff₀ hpos_p hpos_d]
      calc
        (pochHalfNat K / pochHalfNat (K - r)) * (K : ℚ) ^ (2 * r + 1)
            ≤ (K : ℚ) ^ r * (K : ℚ) ^ (2 * r + 1) :=
              mul_le_mul_of_nonneg_right hratio1 hpos_d.le
        _ ≤ (K : ℚ) ^ r * (pochHalfNat (2 * r + 1 + K) / pochHalfNat K) :=
              mul_le_mul_of_nonneg_left hratio2 (by positivity)
    calc
      (pochHalfNat K / pochHalfNat (K - r)) / (pochHalfNat (2 * r + 1 + K) / pochHalfNat K)
          ≤ (K : ℚ) ^ r / (K : ℚ) ^ (2 * r + 1) := hdiv_le
      _ ≤ 1 / (K : ℚ) ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hpow_le : (K : ℚ) ^ (r + 2) ≤ (K : ℚ) ^ (2 * r + 1) :=
              pow_le_pow_right₀ hKge1 (by omega)
            calc
              (K : ℚ) ^ r * (K : ℚ) ^ 2 = (K : ℚ) ^ (r + 2) := (pow_add _ _ _).symm
              _ ≤ (K : ℚ) ^ (2 * r + 1) := hpow_le
              _ = 1 * (K : ℚ) ^ (2 * r + 1) := by ring
  have hlin : |20 * (r : ℚ) - 2 * (K : ℚ) + 7| ≤ (20 * (r : ℚ) + 9) * (K : ℚ) := by
    rw [abs_le]
    constructor <;> nlinarith
  have habs_H :
      |(-16 : ℚ) ^ r * (-1 : ℚ) ^ K * (pochHalfNat r) ^ 2 *
          ((-1 : ℚ) ^ (K - r) / pochHalfNat (K - r)) * (pochHalfNat K) ^ 2 /
          ((r.factorial : ℚ) * pochHalfNat (2 * r + 1 + K))| =
      (16 : ℚ) ^ r * (pochHalfNat r) ^ 2 / (r.factorial : ℚ) *
        ((pochHalfNat K) ^ 2 / (pochHalfNat (K - r) * pochHalfNat (2 * r + 1 + K))) := by
    have h16 : |(-16 : ℚ) ^ r| = (16 : ℚ) ^ r := by rw [abs_pow]; norm_num
    have h1K : |(-1 : ℚ) ^ K| = 1 := by rw [abs_pow]; norm_num
    have h1Kr : |(-1 : ℚ) ^ (K - r)| = 1 := by rw [abs_pow]; norm_num
    simp only [abs_div, abs_mul, h16, h1K, h1Kr, abs_of_pos (pochHalfNat_pos _),
      abs_of_pos (show (0 : ℚ) < (r.factorial : ℚ) by positivity), abs_pow]
    ring
  rw [abs_mul, habs_H]
  calc
    |20 * (r : ℚ) - 2 * (K : ℚ) + 7| *
        ((16 : ℚ) ^ r * (pochHalfNat r) ^ 2 / (r.factorial : ℚ) *
          ((pochHalfNat K) ^ 2 / (pochHalfNat (K - r) * pochHalfNat (2 * r + 1 + K))))
        ≤ ((20 * (r : ℚ) + 9) * (K : ℚ)) *
            ((16 : ℚ) ^ r * (pochHalfNat r) ^ 2 / (r.factorial : ℚ) * (1 / (K : ℚ) ^ 2)) := by
          apply mul_le_mul hlin
          · exact mul_le_mul_of_nonneg_left hpoch_bound (by positivity)
          · have := pochHalfNat_pos K
            have := pochHalfNat_pos (K - r)
            have := pochHalfNat_pos (2 * r + 1 + K)
            positivity
          · positivity
    _ = (16 : ℚ) ^ r * (pochHalfNat r) ^ 2 / (r.factorial : ℚ) * (20 * (r : ℚ) + 9) / (K : ℚ) := by
          field_simp [hKpos.ne']

private lemma poly_abs_eval_le (E : Polynomial ℚ) (d : ℕ) (hdeg : E.natDegree ≤ d) :
    ∀ k : ℕ, 1 ≤ k →
      |E.eval (k : ℚ)| ≤ (∑ i ∈ Finset.range (d + 1), |E.coeff i|) * (k : ℚ) ^ d := by
  intro k hk
  have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  calc
    |∑ i ∈ Finset.range (d + 1), E.coeff i * (k : ℚ) ^ i|
        ≤ ∑ i ∈ Finset.range (d + 1), |E.coeff i * (k : ℚ) ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (d + 1), |E.coeff i| * (k : ℚ) ^ d := by
          refine Finset.sum_le_sum ?_
          intro i hi
          have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) k)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 hid) (abs_nonneg _)
    _ = (∑ i ∈ Finset.range (d + 1), |E.coeff i|) * (k : ℚ) ^ d := (Finset.sum_mul _ _ _).symm

private lemma coeff_mul_add_of_natDegree_le {p q : Polynomial ℚ} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (a, b)]
  · intro x hx hne
    have hsum : x.1 + x.2 = a + b := Finset.mem_antidiagonal.mp hx
    by_cases h1 : a < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · have h2 : b < x.2 := by
        rcases x with ⟨x1, x2⟩
        simp only [ne_eq, Prod.mk.injEq] at hne
        simp only at hsum h1 ⊢
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))

private lemma prod_X_add_C_natDegree_and_coeff (s : Finset ℕ) (g : ℕ → ℚ) :
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (g i))).natDegree ≤ s.card ∧
      (∏ i ∈ s, (Polynomial.X + Polynomial.C (g i))).coeff s.card = 1 := by
  classical
  have hrew : ∏ i ∈ s, (Polynomial.X + Polynomial.C (g i)) =
      ∏ i ∈ s, (Polynomial.C (1 : ℚ) * (Polynomial.X - Polynomial.C (-(g i)))) := by
    refine Finset.prod_congr rfl ?_
    intro i _; simp [sub_neg_eq_add]
  constructor
  · calc
      (∏ i ∈ s, (Polynomial.X + Polynomial.C (g i))).natDegree
          ≤ ∑ i ∈ s, (Polynomial.X + Polynomial.C (g i)).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _i ∈ s, 1 := by
            refine Finset.sum_le_sum ?_
            intro i _
            calc
              (Polynomial.X + Polynomial.C (g i)).natDegree
                  ≤ max (Polynomial.X : Polynomial ℚ).natDegree (Polynomial.C (g i)).natDegree :=
                    Polynomial.natDegree_add_le _ _
              _ ≤ 1 := by simp [Polynomial.natDegree_X]
      _ = s.card := by simp
  · rw [hrew, prod_natDegree_le_coeff]
    simp

private lemma abs_VTerm_sub_neg_eight_M (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ K : ℕ, j + 2 ≤ K → |VTerm j K - (-8 * M j)| ≤ C / (K : ℚ) := by
  set aj := (hPoly j).coeff j
  set P1 : Polynomial ℚ := (Polynomial.C 2 * Polynomial.X + 1) ^ 2
  set P2 : Polynomial ℚ := (hPoly j).comp (-Polynomial.X - Polynomial.C (1 / 2 : ℚ))
  set P3 : Polynomial ℚ := ∏ i ∈ Finset.range j, (Polynomial.X + Polynomial.C ((i : ℚ) - (j : ℚ) + 1 / 2))
  set DPoly : Polynomial ℚ := ∏ i ∈ Finset.range (2 * j + 2), (Polynomial.X + Polynomial.C ((i : ℚ) + 1 / 2))
  set PPoly : Polynomial ℚ := P1 * P2 * P3
  set leadC : ℚ := 4 * (-1 : ℚ) ^ j * aj
  set EPoly : Polynomial ℚ := PPoly - Polynomial.C leadC * DPoly
  have hP1_deg : P1.natDegree ≤ 2 := by
    calc
      P1.natDegree ≤ 2 * (Polynomial.C (2 : ℚ) * Polynomial.X + 1).natDegree := Polynomial.natDegree_pow_le
      _ ≤ 2 * 1 := by
            apply Nat.mul_le_mul_left
            calc
              (Polynomial.C (2 : ℚ) * Polynomial.X + 1).natDegree
                  ≤ max (Polynomial.C (2 : ℚ) * Polynomial.X).natDegree (1 : Polynomial ℚ).natDegree :=
                    Polynomial.natDegree_add_le _ _
              _ ≤ 1 := by
                    simp only [Polynomial.natDegree_one, max_le_iff, zero_le, and_true]
                    calc
                      (Polynomial.C (2 : ℚ) * Polynomial.X).natDegree
                          ≤ (Polynomial.C (2 : ℚ)).natDegree + (Polynomial.X : Polynomial ℚ).natDegree :=
                            Polynomial.natDegree_mul_le
                      _ ≤ 1 := by simp [Polynomial.natDegree_X]
      _ = 2 := by omega
  have hP1_c2 : P1.coeff 2 = 4 := by
    have h2 : Polynomial.C (2 : ℚ) ^ 2 = Polynomial.C 4 := by rw [← map_pow]; norm_num
    have h22 : (2 : Polynomial ℚ) * Polynomial.C (2 : ℚ) = Polynomial.C 4 := by
      rw [show (2 : Polynomial ℚ) = Polynomial.C 1 + Polynomial.C 1 by simp; ring,
        ← map_add, ← map_mul]
      norm_num
    have hsq : P1 = Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + 1 := by
      simp only [P1]
      linear_combination Polynomial.X ^ 2 * h2 + Polynomial.X * h22
    rw [hsq]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hP2_deg : P2.natDegree ≤ j := by
    calc
      P2.natDegree ≤ (hPoly j).natDegree * (-Polynomial.X - Polynomial.C (1 / 2 : ℚ)).natDegree :=
        Polynomial.natDegree_comp_le
      _ ≤ j * 1 := by
            apply Nat.mul_le_mul (hPoly_natDegree_le j)
            calc
              (-Polynomial.X - Polynomial.C (1 / 2 : ℚ)).natDegree
                  ≤ max (-Polynomial.X : Polynomial ℚ).natDegree (Polynomial.C (1 / 2 : ℚ)).natDegree :=
                    Polynomial.natDegree_sub_le _ _
              _ ≤ 1 := by simp [Polynomial.natDegree_neg, Polynomial.natDegree_X]
      _ = j := by omega
  have hP2_cj : P2.coeff j = (-1 : ℚ) ^ j * aj := by
    have hsum : hPoly j =
        ∑ d ∈ Finset.range (j + 1), Polynomial.C ((hPoly j).coeff d) * Polynomial.X ^ d :=
      Polynomial.as_sum_range_C_mul_X_pow' (hPoly j) (Nat.lt_succ_of_le (hPoly_natDegree_le j))
    have hcomp : P2 =
        ∑ d ∈ Finset.range (j + 1),
          Polynomial.C ((hPoly j).coeff d) * (-Polynomial.X - Polynomial.C (1 / 2 : ℚ)) ^ d := by
      unfold P2
      conv_lhs => rw [hsum]
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl ?_
      intro d _
      simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp]
    rw [hcomp, Polynomial.finsetSum_coeff, Finset.sum_range_succ]
    have hlt : ∑ d ∈ Finset.range j,
        (Polynomial.C ((hPoly j).coeff d) * (-Polynomial.X - Polynomial.C (1 / 2 : ℚ)) ^ d).coeff j = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      have hdj : d < j := Finset.mem_range.mp hd
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc
        (Polynomial.C ((hPoly j).coeff d) * (-Polynomial.X - Polynomial.C (1 / 2 : ℚ)) ^ d).natDegree
            ≤ (Polynomial.C ((hPoly j).coeff d)).natDegree +
              ((-Polynomial.X - Polynomial.C (1 / 2 : ℚ)) ^ d).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + d * (-Polynomial.X - Polynomial.C (1 / 2 : ℚ)).natDegree := by
              rw [Polynomial.natDegree_C]; exact Nat.add_le_add_left Polynomial.natDegree_pow_le _
        _ ≤ d * 1 := by
              rw [zero_add]
              apply Nat.mul_le_mul_left
              calc
                (-Polynomial.X - Polynomial.C (1 / 2 : ℚ)).natDegree
                    ≤ max (-Polynomial.X : Polynomial ℚ).natDegree (Polynomial.C (1 / 2 : ℚ)).natDegree :=
                      Polynomial.natDegree_sub_le _ _
                _ ≤ 1 := by simp [Polynomial.natDegree_neg, Polynomial.natDegree_X]
        _ < j := by omega
    rw [hlt, zero_add, Polynomial.coeff_C_mul]
    have hlin : (-Polynomial.X - Polynomial.C (1 / 2 : ℚ)) ^ j =
        Polynomial.C ((-1 : ℚ) ^ j) * (Polynomial.X + Polynomial.C (1 / 2 : ℚ)) ^ j := by
      rw [map_pow, ← mul_pow]
      congr 1
      simp only [map_neg, map_one]; ring
    rw [hlin, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
    simp [aj]; ring
  have hP3 := prod_X_add_C_natDegree_and_coeff (Finset.range j) (fun i => (i : ℚ) - (j : ℚ) + 1 / 2)
  rw [Finset.card_range] at hP3
  have hD := prod_X_add_C_natDegree_and_coeff (Finset.range (2 * j + 2)) (fun i => (i : ℚ) + 1 / 2)
  rw [Finset.card_range] at hD
  have hP12_deg : (P1 * P2).natDegree ≤ 2 + j :=
    le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hP1_deg hP2_deg)
  have hP12_c : (P1 * P2).coeff (2 + j) = 4 * (-1 : ℚ) ^ j * aj := by
    rw [coeff_mul_add_of_natDegree_le hP1_deg hP2_deg, hP1_c2, hP2_cj]
    ring
  have hP_deg : PPoly.natDegree ≤ 2 * j + 2 := by
    change (P1 * P2 * P3).natDegree ≤ 2 * j + 2
    have hle : (P1 * P2 * P3).natDegree ≤ (2 + j) + j :=
      le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hP12_deg hP3.1)
    omega
  have hP_c : PPoly.coeff (2 * j + 2) = leadC := by
    have h := coeff_mul_add_of_natDegree_le hP12_deg hP3.1
    rw [show 2 + j + j = 2 * j + 2 by omega] at h
    rw [show PPoly = P1 * P2 * P3 from rfl, h, hP12_c, hP3.2, mul_one]
  have hE_deg : EPoly.natDegree ≤ 2 * j + 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [show EPoly = PPoly - Polynomial.C leadC * DPoly from rfl,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    by_cases hn2 : n = 2 * j + 2
    · subst hn2
      rw [hP_c, hD.2, mul_one, sub_self]
    · have hgt : 2 * j + 2 < n := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP_deg hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hD.1 hgt), mul_zero, sub_zero]
  set pref : ℚ := M j * 8 * (2 * (j : ℚ) + 1) ^ 2 * (16 : ℚ) ^ j * (pochHalfNat j) ^ 2 / (j.factorial : ℚ)
  have hpref_pos : 0 < pref := by
    unfold pref M
    have : 0 < ((4 * j + 1).choose (2 * j) : ℚ) := by
      exact_mod_cast Nat.choose_pos (show 2 * j ≤ 4 * j + 1 by omega)
    have := pochHalfNat_pos j
    positivity
  have hpref_lead : pref * leadC = -8 * M j := by
    have haj : aj = (-1 : ℚ) ^ (j + 1) /
        (4 * (2 * (j : ℚ) + 1) ^ 2 * (j.factorial : ℚ) * (((2 * j).choose j : ℕ) : ℚ) ^ 2) :=
      hPoly_coeff_j j hj
    have hph := pochHalfNat_eq_choose j
    have h16 : (16 : ℚ) ^ j = ((4 : ℚ) ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsign : (-1 : ℚ) ^ j * (-1 : ℚ) ^ (j + 1) = -1 := by
      rw [pow_succ]
      have hsq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by rw [← mul_pow]; norm_num
      linarith
    have h1 : 2 * (j : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 : (((2 * j).choose j : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have h4 : (4 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
    simp only [pref, leadC, haj, hph, h16]
    have hcancel :
        M j * 8 * (2 * (j : ℚ) + 1) ^ 2 * ((4 : ℚ) ^ j) ^ 2 *
            ((((2 * j).choose j : ℕ) : ℚ) * (j.factorial : ℚ) / (4 : ℚ) ^ j) ^ 2 /
          (j.factorial : ℚ) *
          (4 * (-1 : ℚ) ^ j *
            ((-1 : ℚ) ^ (j + 1) /
              (4 * (2 * (j : ℚ) + 1) ^ 2 * (j.factorial : ℚ) * (((2 * j).choose j : ℕ) : ℚ) ^ 2))) =
        8 * M j * ((-1 : ℚ) ^ j * (-1 : ℚ) ^ (j + 1)) := by
      field_simp [h1, h2, h3, h4]
    rw [hcancel, hsign]
    ring
  set CE : ℚ := ∑ i ∈ Finset.range (2 * j + 2), |EPoly.coeff i|
  refine ⟨2 * pref * CE, by positivity, ?_⟩
  intro K hK
  set k := K - 1
  have hkj : j + 1 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hKeq : K = k + 1 := by omega
  have hV_eq : VTerm j K = pref * (PPoly.eval (k : ℚ) / DPoly.eval (k : ℚ)) := by
    rw [hKeq]
    unfold VTerm TTerm
    have h1 : (1 - ((k + 1 : ℕ) : ℤ)) = -(k : ℤ) := by omega
    have h2 : (j : ℤ) + -(k : ℤ) = -((k - j : ℕ) : ℤ) := by omega
    have h3 : 2 * (j : ℤ) + 2 - -(k : ℤ) = ((2 * j + 2 + k : ℕ) : ℤ) := by omega
    have hpar : (if (-(k : ℤ)) % 2 = 0 then (1 : ℚ) else -1) = (-1 : ℚ) ^ k := by
      have hmod : (-(k : ℤ)) % 2 = 0 ↔ Even k := by
        constructor
        · intro h
          rcases dvd_neg.mp (Int.dvd_of_emod_eq_zero h) with ⟨t, ht⟩
          exact ⟨t.toNat, by omega⟩
        · rintro ⟨t, ht⟩
          have : -(k : ℤ) = 2 * (-(t : ℤ)) := by rw [ht]; push_cast; ring
          rw [this, Int.mul_emod_right]
      split_ifs with h
      · exact (Even.neg_one_pow (hmod.mp h)).symm
      · exact (Odd.neg_one_pow (Nat.not_even_iff_odd.mp (fun he => h (hmod.mpr he)))).symm
    rw [h1, h2, h3, hpar, pochHalf_natCast, pochHalf_neg_natCast, pochHalf_neg_natCast,
      pochHalf_natCast]
    have hP1ev : P1.eval (k : ℚ) = (1 - 2 * ((k + 1 : ℕ) : ℚ)) ^ 2 := by
      simp only [P1, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      push_cast; ring
    have hP2ev : P2.eval (k : ℚ) = (hPoly j).eval (1 / 2 - ((k + 1 : ℕ) : ℚ)) := by
      simp only [P2, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_neg,
        Polynomial.eval_X, Polynomial.eval_C]
      congr 1; push_cast; ring
    have hP3ev : P3.eval (k : ℚ) = pochHalfNat k / pochHalfNat (k - j) := by
      apply eq_div_of_mul_eq (pochHalfNat_ne_zero _)
      have hadd := pochHalfNat_add (k - j) j
      rw [show k - j + j = k by omega] at hadd
      rw [hadd, mul_comm]
      congr 1
      simp only [P3, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.prod_congr rfl ?_
      intro i _
      have hkj_cast : ((k - j : ℕ) : ℚ) = (k : ℚ) - (j : ℚ) := Nat.cast_sub (by omega)
      rw [hkj_cast]
      ring
    have hDev : DPoly.eval (k : ℚ) = pochHalfNat (2 * j + 2 + k) / pochHalfNat k := by
      apply eq_div_of_mul_eq (pochHalfNat_ne_zero _)
      have hadd := pochHalfNat_add k (2 * j + 2)
      rw [show k + (2 * j + 2) = 2 * j + 2 + k by omega] at hadd
      rw [hadd, mul_comm]
      congr 1
      simp only [DPoly, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.prod_congr rfl ?_
      intro i _; ring
    rw [show PPoly.eval (k : ℚ) = P1.eval (k : ℚ) * P2.eval (k : ℚ) * P3.eval (k : ℚ) by
      simp [PPoly, Polynomial.eval_mul], hP1ev, hP2ev, hP3ev, hDev]
    have hsign : (-16 : ℚ) ^ j * (-1 : ℚ) ^ k * (-1 : ℚ) ^ (k - j) = (16 : ℚ) ^ j := by
      have h16 : (-16 : ℚ) ^ j = (-1 : ℚ) ^ j * (16 : ℚ) ^ j := by rw [← mul_pow]; norm_num
      have hpow : (-1 : ℚ) ^ j * (-1 : ℚ) ^ (k - j) = (-1 : ℚ) ^ k := by
        rw [← pow_add, show j + (k - j) = k by omega]
      have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc
        (-16 : ℚ) ^ j * (-1 : ℚ) ^ k * (-1 : ℚ) ^ (k - j)
            = (16 : ℚ) ^ j * ((-1 : ℚ) ^ k * ((-1 : ℚ) ^ j * (-1 : ℚ) ^ (k - j))) := by
              rw [h16]; ring
        _ = (16 : ℚ) ^ j * ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) := by rw [hpow]
        _ = (16 : ℚ) ^ j := by rw [hsq, mul_one]
    have hsqk : ((-1 : ℚ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hp1 : pochHalfNat k ≠ 0 := pochHalfNat_ne_zero _
    have hp2 : pochHalfNat (k - j) ≠ 0 := pochHalfNat_ne_zero _
    have hp3 : pochHalfNat (2 * j + 2 + k) ≠ 0 := pochHalfNat_ne_zero _
    have hf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    unfold pref
    set hval : ℚ := (hPoly j).eval (1 / 2 - ((k + 1 : ℕ) : ℚ))
    rw [div_pow, hsqk]
    have hfactor :
        M j * 8 * (2 * (j : ℚ) + 1) ^ 2 * (-16 : ℚ) ^ j * (-1 : ℚ) ^ k * (pochHalfNat j) ^ 2 *
            ((-1 : ℚ) ^ (k - j) / pochHalfNat (k - j)) =
        M j * 8 * (2 * (j : ℚ) + 1) ^ 2 * (16 : ℚ) ^ j * (pochHalfNat j) ^ 2 /
          pochHalfNat (k - j) := by
      rw [← hsign]; ring
    rw [hfactor]
    field_simp [hp1, hp2, hp3, hf]
  have hD_lb : (k : ℚ) ^ (2 * j + 2) ≤ DPoly.eval (k : ℚ) := by
    simp only [DPoly, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    calc
      (k : ℚ) ^ (2 * j + 2) = ∏ _i ∈ Finset.range (2 * j + 2), (k : ℚ) := by simp
      _ ≤ ∏ i ∈ Finset.range (2 * j + 2), ((k : ℚ) + ((i : ℚ) + 1 / 2)) := by
            gcongr with i _
            linarith [Nat.cast_nonneg (α := ℚ) i]
  have hD_pos : 0 < DPoly.eval (k : ℚ) := lt_of_lt_of_le (by positivity) hD_lb
  rw [hV_eq, ← hpref_lead]
  have hsub : pref * (PPoly.eval (k : ℚ) / DPoly.eval (k : ℚ)) - pref * leadC =
      pref * (EPoly.eval (k : ℚ) / DPoly.eval (k : ℚ)) := by
    have hEev : EPoly.eval (k : ℚ) = PPoly.eval (k : ℚ) - leadC * DPoly.eval (k : ℚ) := by
      simp [EPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hEev]
    field_simp [hD_pos.ne']
  rw [hsub, abs_mul, abs_of_pos hpref_pos, abs_div, abs_of_pos hD_pos]
  have hE_ub := poly_abs_eval_le EPoly (2 * j + 1) hE_deg k hk1
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (show 0 < K by omega)
  have hratio_le : |EPoly.eval (k : ℚ)| / DPoly.eval (k : ℚ) ≤ CE / (k : ℚ) := by
    rw [div_le_div_iff₀ hD_pos hk_pos]
    calc
      |EPoly.eval (k : ℚ)| * (k : ℚ)
          ≤ (CE * (k : ℚ) ^ (2 * j + 1)) * (k : ℚ) := mul_le_mul_of_nonneg_right hE_ub hk_pos.le
      _ = CE * (k : ℚ) ^ (2 * j + 2) := by rw [mul_assoc, ← pow_succ]
      _ ≤ CE * DPoly.eval (k : ℚ) := mul_le_mul_of_nonneg_left hD_lb (by positivity)
  have h2k : (K : ℚ) ≤ 2 * (k : ℚ) := by
    have : K ≤ 2 * k := by omega
    exact_mod_cast this
  calc
    pref * (|EPoly.eval (k : ℚ)| / DPoly.eval (k : ℚ))
        ≤ pref * (CE / (k : ℚ)) := mul_le_mul_of_nonneg_left hratio_le hpref_pos.le
    _ ≤ 2 * pref * CE / (K : ℚ) := by
          rw [← mul_div_assoc, div_le_div_iff₀ hk_pos hK_pos]
          have hnn : 0 ≤ pref * CE := by positivity
          nlinarith

lemma c_eq_six_M_add_V0 (j : ℕ) (hj : 1 ≤ j) :
    c j = 6 * M j + VTerm j 0 := by
  have hV_lim := abs_VTerm_sub_neg_eight_M j hj
  rcases hV_lim with ⟨CV, hCV, hV_bound⟩
  have hF_lim : ∀ r ∈ Finset.Icc 1 j, ∃ C : ℚ, 0 ≤ C ∧ ∀ K : ℕ, r + 1 ≤ K → |Fd1 r K| ≤ C / (K : ℚ) :=
    fun r hr => abs_Fd1_pos_le r (Finset.mem_Icc.mp hr).1
  choose CF hCF_nn hCF_bound using hF_lim
  have hM_nn : 0 ≤ M j := by
    unfold M
    positivity
  have hsum_F_bound : ∃ CS : ℚ, 0 ≤ CS ∧
      ∀ K : ℕ, j + 1 ≤ K → |∑ r ∈ Finset.range (j + 1), Fd1 r K - (-2 : ℚ)| ≤ CS / (K : ℚ) := by
    refine ⟨8 + ∑ r ∈ (Finset.Icc 1 j).attach, CF r.1 r.2, ?_, ?_⟩
    · have hnn : 0 ≤ ∑ r ∈ (Finset.Icc 1 j).attach, CF r.1 r.2 :=
        Finset.sum_nonneg (fun r _ => hCF_nn r.1 r.2)
      linarith
    · intro K hK
      have hsplit : ∑ r ∈ Finset.range (j + 1), Fd1 r K =
          Fd1 0 K + ∑ r ∈ Finset.Icc 1 j, Fd1 r K := by
        rw [Finset.sum_range_succ']
        have hbij : ∑ k ∈ Finset.range j, Fd1 (k + 1) K = ∑ r ∈ Finset.Icc 1 j, Fd1 r K := by
          refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
          · intro k1 _ k2 _ h; omega
          · intro r hr
            have hr' := Finset.mem_Icc.mp hr
            refine ⟨r - 1, ?_, by omega⟩
            simp only [Finset.mem_range]; omega
          · intro k _; rfl
        rw [hbij, add_comm]
      rw [hsplit, show Fd1 0 K + (∑ r ∈ Finset.Icc 1 j, Fd1 r K) - (-2 : ℚ) =
        (Fd1 0 K - (-2 : ℚ)) + ∑ r ∈ Finset.Icc 1 j, Fd1 r K by ring]
      calc
        |(Fd1 0 K - (-2 : ℚ)) + ∑ r ∈ Finset.Icc 1 j, Fd1 r K|
            ≤ |Fd1 0 K - (-2 : ℚ)| + |∑ r ∈ Finset.Icc 1 j, Fd1 r K| := abs_add_le _ _
        _ ≤ 8 / (K : ℚ) + ∑ r ∈ Finset.Icc 1 j, |Fd1 r K| :=
              add_le_add (abs_Fd1_zero_sub_neg_two K (by omega)) (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ 8 / (K : ℚ) + ∑ r ∈ (Finset.Icc 1 j).attach, (CF r.1 r.2 / (K : ℚ)) := by
              apply add_le_add (le_refl _)
              rw [← Finset.sum_attach (Finset.Icc 1 j) (fun r => |Fd1 r K|)]
              refine Finset.sum_le_sum ?_
              intro r _
              have hrj : r.1 ≤ j := (Finset.mem_Icc.mp r.2).2
              exact hCF_bound r.1 r.2 K (by omega)
        _ = (8 + ∑ r ∈ (Finset.Icc 1 j).attach, CF r.1 r.2) / (K : ℚ) := by
              rw [← Finset.sum_div, add_div]
  rcases hsum_F_bound with ⟨CS, hCS, hF_bound⟩
  have hdiff : c j - VTerm j 0 = 6 * M j := by
    apply eq_of_abs_sub_le_div (M j * CS + CV) (by positivity) (j + 2)
    intro K hK
    rw [c_sub_VTerm_zero j K]
    have hrew : M j * (∑ r ∈ Finset.range (j + 1), Fd1 r K) - VTerm j K - 6 * M j =
        M j * (∑ r ∈ Finset.range (j + 1), Fd1 r K - (-2 : ℚ)) - (VTerm j K - (-8 * M j)) := by
      ring
    rw [hrew]
    calc
      |M j * (∑ r ∈ Finset.range (j + 1), Fd1 r K - (-2 : ℚ)) - (VTerm j K - (-8 * M j))|
          ≤ |M j * (∑ r ∈ Finset.range (j + 1), Fd1 r K - (-2 : ℚ))| +
              |VTerm j K - (-8 * M j)| := abs_sub _ _
      _ = M j * |∑ r ∈ Finset.range (j + 1), Fd1 r K - (-2 : ℚ)| + |VTerm j K - (-8 * M j)| := by
            rw [abs_mul, abs_of_nonneg hM_nn]
      _ ≤ M j * (CS / (K : ℚ)) + CV / (K : ℚ) :=
            add_le_add (mul_le_mul_of_nonneg_left (hF_bound K (by omega)) hM_nn) (hV_bound K hK)
      _ = (M j * CS + CV) / (K : ℚ) := by ring
  linarith


end Oeis179524Conj4
