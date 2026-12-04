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

public import Oeis179524Conj4.GosperPoly

@[expose] public section

/-!
# Leading coefficient of the Gosper polynomial for OEIS A179524 `conjecture4`

This module computes the exact degree-$j$ coefficient of $h_j$ via finite differences
and partial fractions:
$$[X^j]\, h_j = \frac{(-1)^{j+1}}{4 (2j+1)^2 j! \binom{2j}{j}^2}.$$
-/

namespace Oeis179524Conj4

/-! ### Part 6: Leading coefficient $a_j$ and exact limit $c(j) = 3 C_{2j+1} + V_j(0)$ -/

private lemma fin_diff_fac (d : ℕ) :
    ∀ (L m : ℕ), 1 ≤ L →
      ∑ r ∈ Finset.range (d + 1),
          (-1 : ℚ) ^ (d - r) * (d.choose r : ℚ) * ((m + r).factorial : ℚ) /
            ((m + r + L).factorial : ℚ) =
        (-1 : ℚ) ^ d * ((L - 1 + d).factorial : ℚ) * (m.factorial : ℚ) /
          (((L - 1).factorial : ℚ) * ((m + L + d).factorial : ℚ)) := by
  induction d with
  | zero =>
    intro L m _
    rw [zero_add]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, Nat.choose_self,
      Nat.cast_one, one_mul, add_zero]
    have hf : ((L - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hf]
  | succ d ih =>
    intro L m hL
    have hsplit :
        ∑ r ∈ Finset.range (d + 2),
          (-1 : ℚ) ^ (d + 1 - r) * ((d + 1).choose r : ℚ) * ((m + r).factorial : ℚ) /
            ((m + r + L).factorial : ℚ) =
        ∑ r ∈ Finset.range (d + 1),
          (-1 : ℚ) ^ (d - r) * (d.choose r : ℚ) *
            (((m + (r + 1)).factorial : ℚ) / ((m + (r + 1) + L).factorial : ℚ) -
              ((m + r).factorial : ℚ) / ((m + r + L).factorial : ℚ)) := by
      have hsum1 :
          ∑ r ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (d - r) * (d.choose r : ℚ) *
              (((m + (r + 1)).factorial : ℚ) / ((m + (r + 1) + L).factorial : ℚ) -
                ((m + r).factorial : ℚ) / ((m + r + L).factorial : ℚ)) =
          (∑ r ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (d - r) * (d.choose r : ℚ) *
              ((m + (r + 1)).factorial : ℚ) / ((m + (r + 1) + L).factorial : ℚ)) -
          (∑ r ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ (d - r) * (d.choose r : ℚ) *
              ((m + r).factorial : ℚ) / ((m + r + L).factorial : ℚ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro r _; ring
      rw [hsum1, Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ _ d]
      rw [Finset.sum_range_succ' (fun r => (-1 : ℚ) ^ (d - r) * (d.choose r : ℚ) *
        ((m + r).factorial : ℚ) / ((m + r + L).factorial : ℚ)) d]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
        pow_zero, one_mul, add_zero]
      have hmid :
          ∑ k ∈ Finset.range d,
            (-1 : ℚ) ^ (d + 1 - (k + 1)) * ((d + 1).choose (k + 1) : ℚ) *
              ((m + (k + 1)).factorial : ℚ) / ((m + (k + 1) + L).factorial : ℚ) =
          (∑ k ∈ Finset.range d,
            (-1 : ℚ) ^ (d - k) * (d.choose k : ℚ) *
              ((m + (k + 1)).factorial : ℚ) / ((m + (k + 1) + L).factorial : ℚ)) -
          (∑ k ∈ Finset.range d,
            (-1 : ℚ) ^ (d - (k + 1)) * (d.choose (k + 1) : ℚ) *
              ((m + (k + 1)).factorial : ℚ) / ((m + (k + 1) + L).factorial : ℚ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hkd : k < d := Finset.mem_range.mp hk
        rw [Nat.choose_succ_succ]
        have heq1 : d + 1 - (k + 1) = d - k := by omega
        have heq2 : d - k = (d - (k + 1)) + 1 := by omega
        rw [heq1, heq2, pow_succ]
        push_cast; ring
      rw [hmid, Finset.sum_range_succ _ d]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
      rw [pow_succ (-1 : ℚ) d]
      ring
    rw [hsplit]
    have hdiff :
        ∀ r, (((m + (r + 1)).factorial : ℚ) / ((m + (r + 1) + L).factorial : ℚ) -
          ((m + r).factorial : ℚ) / ((m + r + L).factorial : ℚ)) =
        -(L : ℚ) * ((m + r).factorial : ℚ) / ((m + r + (L + 1)).factorial : ℚ) := by
      intro r
      have h1 : ((m + (r + 1)).factorial : ℚ) =
          ((m : ℚ) + (r : ℚ) + 1) * ((m + r).factorial : ℚ) := by
        rw [show m + (r + 1) = (m + r) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have h2 : ((m + (r + 1) + L).factorial : ℚ) =
          ((m : ℚ) + (r : ℚ) + (L : ℚ) + 1) * ((m + r + L).factorial : ℚ) := by
        rw [show m + (r + 1) + L = (m + r + L) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have h3 : m + r + (L + 1) = m + (r + 1) + L := by omega
      rw [h3, h1, h2]
      have hf : ((m + r + L).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpos : (m : ℚ) + (r : ℚ) + (L : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hf, hpos]
      ring
    have hrew :
        ∑ r ∈ Finset.range (d + 1),
          (-1 : ℚ) ^ (d - r) * (d.choose r : ℚ) *
            (((m + (r + 1)).factorial : ℚ) / ((m + (r + 1) + L).factorial : ℚ) -
              ((m + r).factorial : ℚ) / ((m + r + L).factorial : ℚ)) =
        -(L : ℚ) * ∑ r ∈ Finset.range (d + 1),
          (-1 : ℚ) ^ (d - r) * (d.choose r : ℚ) * ((m + r).factorial : ℚ) /
            ((m + r + (L + 1)).factorial : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [hdiff r]
      ring
    rw [hrew, ih (L + 1) m (by omega)]
    have hL1 : L + 1 - 1 = L := by omega
    have hL2 : L + d = L - 1 + (d + 1) := by omega
    have hL3 : m + (L + 1) + d = m + L + (d + 1) := by omega
    have hLf : (L.factorial : ℚ) = (L : ℚ) * ((L - 1).factorial : ℚ) := by
      obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' hL
      rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
    rw [hL1, hL2, hL3, hLf, pow_succ (-1 : ℚ) d]
    have hLne : (L : ℚ) ≠ 0 := by
      have : (1 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
      linarith
    have hf1 : ((L - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((m + L + (d + 1)).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hLne, hf1, hf2]

private lemma fin_diff_poly_zero :
    ∀ (j : ℕ) (P : Polynomial ℚ), P.natDegree < j →
      ∑ m ∈ Finset.range (j + 1), (-1 : ℚ) ^ m * (j.choose m : ℚ) * P.eval (m : ℚ) = 0 := by
  intro j
  induction j with
  | zero =>
    intro P hP
    omega
  | succ j ih =>
    intro P hP
    rcases j with _ | j
    · have hP0 : P.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hP0]
      simp [Finset.sum_range_succ]
    · set Q : Polynomial ℚ := P - P.comp (Polynomial.X + 1)
      have hdegQ : Q.natDegree < j + 1 := by
        rw [Nat.lt_succ_iff, Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn
        have hsum : P = ∑ d ∈ Finset.range (j + 2), Polynomial.C (P.coeff d) * Polynomial.X ^ d :=
          Polynomial.as_sum_range_C_mul_X_pow' P hP
        have hcomp : P.comp (Polynomial.X + 1) =
            ∑ d ∈ Finset.range (j + 2), Polynomial.C (P.coeff d) * (Polynomial.X + 1) ^ d := by
          conv_lhs => rw [hsum]
          rw [Polynomial.sum_comp]
          refine Finset.sum_congr rfl ?_
          intro d _
          simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp]
        change (P - P.comp (Polynomial.X + 1)).coeff n = 0
        have hrew :
            P - P.comp (Polynomial.X + 1) =
            (∑ d ∈ Finset.range (j + 2), Polynomial.C (P.coeff d) * Polynomial.X ^ d) -
            (∑ d ∈ Finset.range (j + 2), Polynomial.C (P.coeff d) * (Polynomial.X + 1) ^ d) :=
          congrArg₂ (· - ·) hsum hcomp
        rw [hrew]
        rw [← Finset.sum_sub_distrib, Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro d hd
        have hdj : d ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        rw [← mul_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_X_add_one_pow]
        by_cases hdn : d = n
        · subst hdn; simp
        · have hlt : d < n := by omega
          have hne : n ≠ d := by omega
          simp [Nat.choose_eq_zero_of_lt hlt, hne]
      have hQ := ih Q hdegQ
      have hsplit :
          ∑ m ∈ Finset.range (j + 1 + 1 + 1),
              (-1 : ℚ) ^ m * ((j + 1 + 1).choose m : ℚ) * P.eval (m : ℚ) =
          ∑ m ∈ Finset.range (j + 1 + 1),
              (-1 : ℚ) ^ m * ((j + 1).choose m : ℚ) * Q.eval (m : ℚ) := by
        have hQev : ∀ m : ℕ, Q.eval (m : ℚ) = P.eval (m : ℚ) - P.eval ((m : ℚ) + 1) := by
          intro m
          simp [Q, Polynomial.eval_sub, Polynomial.eval_comp]
        have hR :
            ∑ m ∈ Finset.range (j + 1 + 1),
                (-1 : ℚ) ^ m * ((j + 1).choose m : ℚ) * Q.eval (m : ℚ) =
            (∑ m ∈ Finset.range (j + 1 + 1),
                (-1 : ℚ) ^ m * ((j + 1).choose m : ℚ) * P.eval (m : ℚ)) -
            (∑ m ∈ Finset.range (j + 1 + 1),
                (-1 : ℚ) ^ m * ((j + 1).choose m : ℚ) * P.eval ((m : ℚ) + 1)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl ?_
          intro m _
          rw [hQev m]; ring
        rw [hR, Finset.sum_range_succ' _ (j + 2), Finset.sum_range_succ _ (j + 1)]
        rw [Finset.sum_range_succ' (fun m => (-1 : ℚ) ^ m * ((j + 1).choose m : ℚ) * P.eval (m : ℚ))
          (j + 1)]
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul,
          Nat.cast_zero]
        have hmid :
            ∑ k ∈ Finset.range (j + 1),
                (-1 : ℚ) ^ (k + 1) * ((j + 2).choose (k + 1) : ℚ) * P.eval ((k + 1 : ℕ) : ℚ) =
            (∑ k ∈ Finset.range (j + 1),
                (-1 : ℚ) ^ (k + 1) * ((j + 1).choose (k + 1) : ℚ) * P.eval ((k + 1 : ℕ) : ℚ)) -
            (∑ k ∈ Finset.range (j + 1),
                (-1 : ℚ) ^ k * ((j + 1).choose k : ℚ) * P.eval ((k : ℚ) + 1)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [Nat.choose_succ_succ, pow_succ]
          push_cast; ring
        rw [hmid, Finset.sum_range_succ _ (j + 1)]
        simp only [Nat.choose_self, Nat.cast_one, mul_one]
        rw [pow_succ (-1 : ℚ) (j + 1)]
        push_cast; ring
      rw [hsplit, hQ]

private lemma sum_legendre_div (j : ℕ) (hj : 1 ≤ j) :
    ∑ m ∈ Finset.range (j + 1),
        (-1 : ℚ) ^ m * (j.choose m : ℚ) * (((2 * j - m).choose j : ℕ) : ℚ) /
          (2 * (j : ℚ) + 1 - (m : ℚ)) =
      (j.factorial : ℚ) ^ 2 / ((2 * j + 1).factorial : ℚ) := by
  let qPoly : Polynomial ℚ := ∏ i ∈ Finset.Icc 1 j, (Polynomial.X - Polynomial.C (i : ℚ))
  have hq0 : qPoly.eval 0 = (-1 : ℚ) ^ j * (j.factorial : ℚ) := by
    simp only [qPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_sub]
    have hbij : ∏ i ∈ Finset.Icc 1 j, (-(i : ℚ)) =
        ∏ r ∈ Finset.range j, (-((r : ℚ) + 1)) := by
      refine Finset.prod_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Icc] at hi1 hi2; omega
      · intro r hr; refine ⟨r + 1, ?_, by omega⟩; simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢; omega
      · intro i hi; simp only [Finset.mem_Icc] at hi; rw [Nat.cast_sub hi.1]; push_cast; ring
    rw [hbij]
    clear hbij hj
    induction j with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]; push_cast; ring
  have hq_deg : qPoly.natDegree ≤ j := by
    calc
      qPoly.natDegree ≤ ∑ i ∈ Finset.Icc 1 j, (Polynomial.X - Polynomial.C (i : ℚ)).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ = ∑ _i ∈ Finset.Icc 1 j, 1 := by
            refine Finset.sum_congr rfl ?_; intro i _; exact Polynomial.natDegree_X_sub_C _
      _ = j := by simp [Nat.card_Icc]
  have hq_sub : ∃ rPoly : Polynomial ℚ,
      qPoly - Polynomial.C (qPoly.eval 0) = Polynomial.X * rPoly ∧ rPoly.natDegree < j := by
    have hcoeff0 : (qPoly - Polynomial.C (qPoly.eval 0)).coeff 0 = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero, sub_self]
    refine ⟨(qPoly - Polynomial.C (qPoly.eval 0)).divX, ?_, ?_⟩
    · have h := Polynomial.X_mul_divX_add (qPoly - Polynomial.C (qPoly.eval 0))
      rw [hcoeff0, map_zero, add_zero] at h
      exact h.symm
    · rw [Nat.lt_iff_le_pred hj, Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [Polynomial.coeff_divX, Polynomial.coeff_sub, Polynomial.coeff_C]
      have hne : n + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, sub_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rcases hq_sub with ⟨rPoly, hr_eq, hr_deg⟩
  have hq_eval : ∀ m ≤ j,
      qPoly.eval (2 * (j : ℚ) + 1 - (m : ℚ)) =
        (j.factorial : ℚ) * (((2 * j - m).choose j : ℕ) : ℚ) := by
    intro m hmj
    simp only [qPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hprod_fac :
        (∏ i ∈ Finset.Icc 1 j, (2 * (j : ℚ) + 1 - (m : ℚ) - (i : ℚ))) * ((j - m).factorial : ℚ) =
        ((2 * j - m).factorial : ℚ) := by
      have hbij :
          ∏ i ∈ Finset.Icc 1 j, (2 * (j : ℚ) + 1 - (m : ℚ) - (i : ℚ)) =
          ∏ t ∈ Finset.range j, (((j - m : ℕ) : ℚ) + (t : ℚ) + 1) := by
        refine Finset.prod_bij (fun i _ => j - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
        · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Icc] at hi1 hi2; omega
        · intro t ht
          have ht' : t < j := Finset.mem_range.mp ht
          refine ⟨j - t, ?_, by omega⟩
          simp only [Finset.mem_Icc]; omega
        · intro i hi
          simp only [Finset.mem_Icc] at hi
          rw [Nat.cast_sub hmj, Nat.cast_sub hi.2]
          ring
      rw [hbij]
      have hdesc : ∀ a b : ℕ,
          (∏ t ∈ Finset.range b, ((a : ℚ) + (t : ℚ) + 1)) * (a.factorial : ℚ) =
          ((a + b).factorial : ℚ) := by
        intro a b
        induction b with
        | zero => simp
        | succ b ihb =>
          rw [Finset.prod_range_succ, mul_assoc, mul_comm _ (a.factorial : ℚ), ← mul_assoc,
            show (∏ t ∈ Finset.range b, ((a : ℚ) + (t : ℚ) + 1)) * (a.factorial : ℚ) =
              ((a + b).factorial : ℚ) from ihb,
            show a + (b + 1) = (a + b) + 1 by omega, Nat.factorial_succ]
          push_cast; ring
      have h2jm : (j - m) + j = 2 * j - m := by omega
      rw [hdesc (j - m) j, h2jm]
    have hch : (((2 * j - m).choose j : ℕ) : ℚ) * (j.factorial : ℚ) * ((j - m).factorial : ℚ) =
        ((2 * j - m).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j - m by omega)
      rw [show 2 * j - m - j = j - m by omega] at h
      exact_mod_cast h
    have hf : ((j - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    apply mul_right_cancel₀ hf
    rw [hprod_fac, ← hch]
    ring
  let P : Polynomial ℚ := rPoly.comp (Polynomial.C (2 * (j : ℚ) + 1) - Polynomial.X)
  have hP_deg : P.natDegree < j := by
    calc
      P.natDegree ≤ rPoly.natDegree * (Polynomial.C (2 * (j : ℚ) + 1) - Polynomial.X).natDegree :=
        Polynomial.natDegree_comp_le
      _ ≤ rPoly.natDegree * 1 := by
            apply Nat.mul_le_mul_left
            calc
              (Polynomial.C (2 * (j : ℚ) + 1) - Polynomial.X).natDegree
                  ≤ max (Polynomial.C (2 * (j : ℚ) + 1)).natDegree (Polynomial.X : Polynomial ℚ).natDegree :=
                    Polynomial.natDegree_sub_le _ _
              _ ≤ 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; decide
      _ < j := by omega
  have hP0 := fin_diff_poly_zero j P hP_deg
  have hterm : ∀ m ∈ Finset.range (j + 1),
      (((2 * j - m).choose j : ℕ) : ℚ) / (2 * (j : ℚ) + 1 - (m : ℚ)) =
      (-1 : ℚ) ^ j / (2 * (j : ℚ) + 1 - (m : ℚ)) + P.eval (m : ℚ) / (j.factorial : ℚ) := by
    intro m hm
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have htne : 2 * (j : ℚ) + 1 - (m : ℚ) ≠ 0 := by
      have : (m : ℚ) ≤ (j : ℚ) := by exact_mod_cast hmj
      linarith
    have hf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hev := congrArg (Polynomial.eval (2 * (j : ℚ) + 1 - (m : ℚ))) hr_eq
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at hev
    rw [hq_eval m hmj, hq0] at hev
    have hPev : P.eval (m : ℚ) = rPoly.eval (2 * (j : ℚ) + 1 - (m : ℚ)) := by
      simp [P, Polynomial.eval_comp]
    rw [hPev]
    field_simp [htne, hf]
    linarith
  have hdecomp :
      ∑ m ∈ Finset.range (j + 1),
          (-1 : ℚ) ^ m * (j.choose m : ℚ) * (((2 * j - m).choose j : ℕ) : ℚ) /
            (2 * (j : ℚ) + 1 - (m : ℚ)) =
      (-1 : ℚ) ^ j * ∑ m ∈ Finset.range (j + 1),
          (-1 : ℚ) ^ m * (j.choose m : ℚ) / (2 * (j : ℚ) + 1 - (m : ℚ)) +
        (∑ m ∈ Finset.range (j + 1), (-1 : ℚ) ^ m * (j.choose m : ℚ) * P.eval (m : ℚ)) /
          (j.factorial : ℚ) := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro m hm
    have h := hterm m hm
    calc
      (-1 : ℚ) ^ m * (j.choose m : ℚ) * (((2 * j - m).choose j : ℕ) : ℚ) /
          (2 * (j : ℚ) + 1 - (m : ℚ))
          = (-1 : ℚ) ^ m * (j.choose m : ℚ) *
              ((((2 * j - m).choose j : ℕ) : ℚ) / (2 * (j : ℚ) + 1 - (m : ℚ))) := by ring
      _ = (-1 : ℚ) ^ m * (j.choose m : ℚ) *
            ((-1 : ℚ) ^ j / (2 * (j : ℚ) + 1 - (m : ℚ)) + P.eval (m : ℚ) / (j.factorial : ℚ)) := by
            rw [h]
      _ = (-1 : ℚ) ^ j * ((-1 : ℚ) ^ m * (j.choose m : ℚ) / (2 * (j : ℚ) + 1 - (m : ℚ))) +
            (-1 : ℚ) ^ m * (j.choose m : ℚ) * P.eval (m : ℚ) / (j.factorial : ℚ) := by ring
  rw [hdecomp, hP0, zero_div, add_zero]
  have hrev :
      ∑ m ∈ Finset.range (j + 1),
          (-1 : ℚ) ^ m * (j.choose m : ℚ) / (2 * (j : ℚ) + 1 - (m : ℚ)) =
      ∑ r ∈ Finset.range (j + 1),
          (-1 : ℚ) ^ (j - r) * (j.choose r : ℚ) * ((j + r).factorial : ℚ) /
            ((j + r + 1).factorial : ℚ) := by
    refine Finset.sum_bij (fun m _ => j - m) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
    · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_range] at hm1 hm2; omega
    · intro r hr
      have hr' : r < j + 1 := Finset.mem_range.mp hr
      refine ⟨j - r, ?_, by omega⟩
      simp only [Finset.mem_range]; omega
    · intro m hm
      have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hsub : j - (j - m) = m := by omega
      have hch : j.choose (j - m) = j.choose m := Nat.choose_symm hmj
      have hfac : (((j + (j - m) + 1).factorial : ℕ) : ℚ) =
          (2 * (j : ℚ) + 1 - (m : ℚ)) * ((j + (j - m)).factorial : ℚ) := by
        rw [Nat.factorial_succ]
        have hcast : ((j + (j - m) + 1 : ℕ) : ℚ) = 2 * (j : ℚ) + 1 - (m : ℚ) := by
          have : j + (j - m) + 1 = 2 * j + 1 - m := by omega
          rw [this, Nat.cast_sub (by omega)]; push_cast; ring
        push_cast at hcast ⊢
        rw [← hcast]
      have hf : ((j + (j - m)).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hden : 2 * (j : ℚ) + 1 - (m : ℚ) ≠ 0 := by
        have : (m : ℚ) ≤ (j : ℚ) := by exact_mod_cast hmj
        linarith
      rw [hsub, hch, hfac]
      field_simp [hf, hden]
  rw [hrev, fin_diff_fac j 1 j (by omega)]
  simp only [Nat.sub_self, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul]
  have h2j1 : j + 1 + j = 2 * j + 1 := by omega
  have hsign : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by rw [← mul_pow]; norm_num
  rw [h2j1]
  calc
    (-1 : ℚ) ^ j * ((-1 : ℚ) ^ j * (j.factorial : ℚ) * (j.factorial : ℚ) /
        ((2 * j + 1).factorial : ℚ))
        = ((-1 : ℚ) ^ j * (-1 : ℚ) ^ j) * (j.factorial : ℚ) ^ 2 /
            ((2 * j + 1).factorial : ℚ) := by ring
    _ = (j.factorial : ℚ) ^ 2 / ((2 * j + 1).factorial : ℚ) := by rw [hsign, one_mul]

lemma hPoly_coeff_j (j : ℕ) (hj : 1 ≤ j) :
    (hPoly j).coeff j =
      (-1 : ℚ) ^ (j + 1) /
        (4 * (2 * (j : ℚ) + 1) ^ 2 * (j.factorial : ℚ) * (((2 * j).choose j : ℕ) : ℚ) ^ 2) := by
  unfold hPoly
  rw [Polynomial.finsetSum_coeff]
  have hstep1 :
      ∑ k ∈ Finset.Icc 1 (j + 1), (Polynomial.C (hVal j k) * lagrangeBasis j k).coeff j =
      ∑ k ∈ Finset.Icc 1 (j + 1), ∑ m ∈ Finset.range k,
        -(1 / 4 : ℚ) * (j.factorial : ℚ) / ((2 * j + 1).factorial : ℚ) *
          (((j.choose m : ℕ) : ℚ) * (((2 * j + 1).choose m : ℕ) : ℚ)) *
          ((-1 : ℚ) ^ (j + 1 - k) * ((k - 1).factorial : ℚ) * ((2 * j + 1 - k).factorial : ℚ) /
            (((j + 1 - k).factorial : ℚ) * ((k + j).factorial : ℚ)) *
            (((2 * j - m).choose (k - 1 - m) : ℕ) : ℚ)) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkj : k ≤ j + 1 := (Finset.mem_Icc.mp hk).2
    rw [Polynomial.coeff_C_mul, lagrangeBasis_coeff_j j k hk]
    unfold hVal
    rw [SAlt_eq_pos j k hk1 hkj]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro m _
    have hsign : (-1 : ℚ) ^ k * (-1 : ℚ) ^ (k - 1) = -1 := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [Nat.add_sub_cancel, pow_succ]
      have hsq : (-1 : ℚ) ^ k' * (-1 : ℚ) ^ k' = 1 := by rw [← mul_pow]; norm_num
      linarith
    have hf1 : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((j + 1 - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : ((k + j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf4 : ((2 * j + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hf1, hf2, hf3, hf4]
    linear_combination
      (((j.choose m : ℕ) : ℚ) * (((2 * j + 1).choose m : ℕ) : ℚ) *
        (((2 * j - m).choose (k - 1 - m) : ℕ) : ℚ)) * hsign
  rw [hstep1]
  -- Swap sums: k ∈ Icc 1 (j + 1), m ∈ range k  <->  m ∈ range (j + 1), k ∈ Icc (m + 1) (j + 1)
  have hswap :
      (∑ k ∈ Finset.Icc 1 (j + 1), ∑ m ∈ Finset.range k,
        -(1 / 4 : ℚ) * (j.factorial : ℚ) / ((2 * j + 1).factorial : ℚ) *
          (((j.choose m : ℕ) : ℚ) * (((2 * j + 1).choose m : ℕ) : ℚ)) *
          ((-1 : ℚ) ^ (j + 1 - k) * ((k - 1).factorial : ℚ) * ((2 * j + 1 - k).factorial : ℚ) /
            (((j + 1 - k).factorial : ℚ) * ((k + j).factorial : ℚ)) *
            (((2 * j - m).choose (k - 1 - m) : ℕ) : ℚ))) =
      ∑ m ∈ Finset.range (j + 1),
        -(1 / 4 : ℚ) * (j.factorial : ℚ) / ((2 * j + 1).factorial : ℚ) *
          (((j.choose m : ℕ) : ℚ) * (((2 * j + 1).choose m : ℕ) : ℚ)) *
          ∑ k ∈ Finset.Icc (m + 1) (j + 1),
            (-1 : ℚ) ^ (j + 1 - k) * ((k - 1).factorial : ℚ) * ((2 * j + 1 - k).factorial : ℚ) /
              (((j + 1 - k).factorial : ℚ) * ((k + j).factorial : ℚ)) *
              (((2 * j - m).choose (k - 1 - m) : ℕ) : ℚ) := by
    trans ∑ k ∈ Finset.Icc 1 (j + 1), ∑ m ∈ Finset.range (j + 1),
        if m < k then
          -(1 / 4 : ℚ) * (j.factorial : ℚ) / ((2 * j + 1).factorial : ℚ) *
            (((j.choose m : ℕ) : ℚ) * (((2 * j + 1).choose m : ℕ) : ℚ)) *
            ((-1 : ℚ) ^ (j + 1 - k) * ((k - 1).factorial : ℚ) * ((2 * j + 1 - k).factorial : ℚ) /
              (((j + 1 - k).factorial : ℚ) * ((k + j).factorial : ℚ)) *
              (((2 * j - m).choose (k - 1 - m) : ℕ) : ℚ))
        else 0
    · refine Finset.sum_congr rfl ?_
      intro k hk
      have hkj : k ≤ j + 1 := (Finset.mem_Icc.mp hk).2
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (j + 1)).filter (fun m => m < k) = Finset.range k := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro m hm
      have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hfilt : (Finset.Icc 1 (j + 1)).filter (fun k => m < k) = Finset.Icc (m + 1) (j + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt]
  rw [hswap]
  have hinner : ∀ m ∈ Finset.range (j + 1),
      ∑ k ∈ Finset.Icc (m + 1) (j + 1),
          (-1 : ℚ) ^ (j + 1 - k) * ((k - 1).factorial : ℚ) * ((2 * j + 1 - k).factorial : ℚ) /
            (((j + 1 - k).factorial : ℚ) * ((k + j).factorial : ℚ)) *
            (((2 * j - m).choose (k - 1 - m) : ℕ) : ℚ) =
      (-1 : ℚ) ^ (j - m) * (m.factorial : ℚ) * ((2 * j - m).factorial : ℚ) ^ 2 /
        (((j - m).factorial : ℚ) * (j.factorial : ℚ) * ((2 * j + 1).factorial : ℚ)) := by
    intro m hm
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hbij :
        ∑ k ∈ Finset.Icc (m + 1) (j + 1),
            (-1 : ℚ) ^ (j + 1 - k) * ((k - 1).factorial : ℚ) * ((2 * j + 1 - k).factorial : ℚ) /
              (((j + 1 - k).factorial : ℚ) * ((k + j).factorial : ℚ)) *
              (((2 * j - m).choose (k - 1 - m) : ℕ) : ℚ) =
        ((2 * j - m).factorial : ℚ) / ((j - m).factorial : ℚ) *
          ∑ r ∈ Finset.range ((j - m) + 1),
            (-1 : ℚ) ^ ((j - m) - r) * ((j - m).choose r : ℚ) * ((m + r).factorial : ℚ) /
              ((m + r + (j + 1)).factorial : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - 1 - m) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
      · intro r hr; refine ⟨m + 1 + r, ?_, by omega⟩
        simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢; omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        set r := k - 1 - m
        have hk_eq1 : k - 1 = m + r := by omega
        have hk_eq2 : j + 1 - k = (j - m) - r := by omega
        have hk_eq3 : k + j = m + r + (j + 1) := by omega
        have hk_eq4 : 2 * j + 1 - k = (2 * j - m) - r := by omega
        have hch1 : (((2 * j - m).choose r : ℕ) : ℚ) * (r.factorial : ℚ) *
            (((2 * j - m) - r).factorial : ℚ) = ((2 * j - m).factorial : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * j - m by omega)
        have hch2 : (((j - m).choose r : ℕ) : ℚ) * (r.factorial : ℚ) *
            (((j - m) - r).factorial : ℚ) = ((j - m).factorial : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show r ≤ j - m by omega)
        have hf1 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : (((j - m) - r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf3 : ((m + r + (j + 1)).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf4 : ((j - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hk_eq1, hk_eq2, hk_eq3, hk_eq4]
        field_simp [hf1, hf2, hf3, hf4]
        have h1 : (((2 * j - m).choose r : ℕ) : ℚ) * (((2 * j - m - r).factorial : ℕ) : ℚ) *
            ((j - m).factorial : ℚ) =
            ((2 * j - m).factorial : ℚ) * (((j - m).choose r : ℕ) : ℚ) *
              (((j - m - r).factorial : ℕ) : ℚ) := by
          apply mul_right_cancel₀ hf1
          calc
            (((2 * j - m).choose r : ℕ) : ℚ) * (((2 * j - m - r).factorial : ℕ) : ℚ) *
                ((j - m).factorial : ℚ) * (r.factorial : ℚ)
                = ((((2 * j - m).choose r : ℕ) : ℚ) * (r.factorial : ℚ) *
                    (((2 * j - m - r).factorial : ℕ) : ℚ)) * ((j - m).factorial : ℚ) := by ring
            _ = ((2 * j - m).factorial : ℚ) * ((j - m).factorial : ℚ) := by rw [hch1]
            _ = ((2 * j - m).factorial : ℚ) * ((((j - m).choose r : ℕ) : ℚ) * (r.factorial : ℚ) *
                    (((j - m - r).factorial : ℕ) : ℚ)) := by rw [hch2]
            _ = ((2 * j - m).factorial : ℚ) * (((j - m).choose r : ℕ) : ℚ) *
                  (((j - m - r).factorial : ℕ) : ℚ) * (r.factorial : ℚ) := by ring
        linear_combination h1
    rw [hbij, fin_diff_fac (j - m) (j + 1) m (by omega)]
    have h1 : j + 1 - 1 = j := by omega
    have h2 : j + (j - m) = 2 * j - m := by omega
    have h3 : m + (j + 1) + (j - m) = 2 * j + 1 := by omega
    rw [h1, h2, h3]
    ring
  have houter :
      (∑ m ∈ Finset.range (j + 1),
        -(1 / 4 : ℚ) * (j.factorial : ℚ) / ((2 * j + 1).factorial : ℚ) *
          (((j.choose m : ℕ) : ℚ) * (((2 * j + 1).choose m : ℕ) : ℚ)) *
          ∑ k ∈ Finset.Icc (m + 1) (j + 1),
            (-1 : ℚ) ^ (j + 1 - k) * ((k - 1).factorial : ℚ) * ((2 * j + 1 - k).factorial : ℚ) /
              (((j + 1 - k).factorial : ℚ) * ((k + j).factorial : ℚ)) *
              (((2 * j - m).choose (k - 1 - m) : ℕ) : ℚ)) =
      (-1 : ℚ) ^ (j + 1) * (j.factorial : ℚ) / (4 * ((2 * j + 1).factorial : ℚ)) *
        ∑ m ∈ Finset.range (j + 1),
          (-1 : ℚ) ^ m * (j.choose m : ℚ) * (((2 * j - m).choose j : ℕ) : ℚ) /
            (2 * (j : ℚ) + 1 - (m : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m hm
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [hinner m hm]
    have hch1 : (((2 * j + 1).choose m : ℕ) : ℚ) * (m.factorial : ℚ) *
        ((2 * j + 1 - m).factorial : ℚ) = ((2 * j + 1).factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * j + 1 by omega)
    have hch2 : (((2 * j - m).choose j : ℕ) : ℚ) * (j.factorial : ℚ) * ((j - m).factorial : ℚ) =
        ((2 * j - m).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j - m by omega)
      rw [show 2 * j - m - j = j - m by omega] at h
      exact_mod_cast h
    have hfac2 : ((2 * j + 1 - m).factorial : ℚ) =
        (2 * (j : ℚ) + 1 - (m : ℚ)) * ((2 * j - m).factorial : ℚ) := by
      have hsub : 2 * j + 1 - m = (2 * j - m) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
      have hcast : ((2 * j - m + 1 : ℕ) : ℚ) = 2 * (j : ℚ) + 1 - (m : ℚ) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      push_cast at hcast ⊢
      rw [← hcast]
    have hsign : -((-1 : ℚ) ^ (j - m)) = (-1 : ℚ) ^ (j + 1) * (-1 : ℚ) ^ m := by
      rw [pow_succ]
      have hpow : (-1 : ℚ) ^ j = (-1 : ℚ) ^ (j - m) * (-1 : ℚ) ^ m := by
        rw [← pow_add, show j - m + m = j by omega]
      have hsq : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by rw [← mul_pow]; norm_num
      calc
        -((-1 : ℚ) ^ (j - m)) = -((-1 : ℚ) ^ (j - m) * ((-1 : ℚ) ^ m * (-1 : ℚ) ^ m)) := by
          rw [hsq, mul_one]
        _ = -(((-1 : ℚ) ^ (j - m) * (-1 : ℚ) ^ m) * (-1 : ℚ) ^ m) := by ring
        _ = (-1 : ℚ) ^ j * -1 * (-1 : ℚ) ^ m := by rw [← hpow]; ring
    have hf1 : ((2 * j + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((j - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hden : 2 * (j : ℚ) + 1 - (m : ℚ) ≠ 0 := by
      have : (m : ℚ) ≤ (j : ℚ) := by exact_mod_cast hmj
      linarith
    have hcomb : (((2 * j + 1).choose m : ℕ) : ℚ) * (m.factorial : ℚ) *
        ((2 * j - m).factorial : ℚ) ^ 2 * (2 * (j : ℚ) + 1 - (m : ℚ)) =
        ((2 * j + 1).factorial : ℚ) * (((2 * j - m).choose j : ℕ) : ℚ) * (j.factorial : ℚ) *
          ((j - m).factorial : ℚ) := by
      calc
        (((2 * j + 1).choose m : ℕ) : ℚ) * (m.factorial : ℚ) *
            ((2 * j - m).factorial : ℚ) ^ 2 * (2 * (j : ℚ) + 1 - (m : ℚ))
            = ((((2 * j + 1).choose m : ℕ) : ℚ) * (m.factorial : ℚ) *
                ((2 * (j : ℚ) + 1 - (m : ℚ)) * ((2 * j - m).factorial : ℚ))) *
                ((2 * j - m).factorial : ℚ) := by ring
        _ = ((((2 * j + 1).choose m : ℕ) : ℚ) * (m.factorial : ℚ) *
              ((2 * j + 1 - m).factorial : ℚ)) * ((2 * j - m).factorial : ℚ) := by rw [← hfac2]
        _ = ((2 * j + 1).factorial : ℚ) * ((2 * j - m).factorial : ℚ) := by rw [hch1]
        _ = ((2 * j + 1).factorial : ℚ) *
              ((((2 * j - m).choose j : ℕ) : ℚ) * (j.factorial : ℚ) * ((j - m).factorial : ℚ)) := by
              rw [← hch2]
        _ = ((2 * j + 1).factorial : ℚ) * (((2 * j - m).choose j : ℕ) : ℚ) *
              (j.factorial : ℚ) * ((j - m).factorial : ℚ) := by ring
    field_simp [hf1, hf2, hf3, hden]
    calc
      -((j.choose m : ℚ) * (((2 * j + 1).choose m : ℕ) : ℚ) * (-1 : ℚ) ^ (j - m) *
          (m.factorial : ℚ) * ((2 * j - m).factorial : ℚ) ^ 2 * (2 * (j : ℚ) + 1 - (m : ℚ)))
          = (j.choose m : ℚ) * (-((-1 : ℚ) ^ (j - m))) *
              ((((2 * j + 1).choose m : ℕ) : ℚ) * (m.factorial : ℚ) *
                ((2 * j - m).factorial : ℚ) ^ 2 * (2 * (j : ℚ) + 1 - (m : ℚ))) := by ring
      _ = (j.choose m : ℚ) * ((-1 : ℚ) ^ (j + 1) * (-1 : ℚ) ^ m) *
            (((2 * j + 1).factorial : ℚ) * (((2 * j - m).choose j : ℕ) : ℚ) *
              (j.factorial : ℚ) * ((j - m).factorial : ℚ)) := by rw [hsign, hcomb]
      _ = (j.factorial : ℚ) * ((2 * j + 1).factorial : ℚ) * (j.choose m : ℚ) *
            ((j - m).factorial : ℚ) * (-1 : ℚ) ^ (j + 1) * (-1 : ℚ) ^ m *
            (((2 * j - m).choose j : ℕ) : ℚ) := by ring
  rw [houter, sum_legendre_div j hj]
  have hfac2j1 : ((2 * j + 1).factorial : ℚ) =
      (2 * (j : ℚ) + 1) * (((2 * j).choose j : ℕ) : ℚ) * (j.factorial : ℚ) ^ 2 := by
    rw [Nat.factorial_succ]
    have hch := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at hch
    have hchq : (((2 * j).choose j : ℕ) : ℚ) * (j.factorial : ℚ) * (j.factorial : ℚ) =
        ((2 * j).factorial : ℚ) := by exact_mod_cast hch
    push_cast
    rw [← hchq]
    ring
  rw [hfac2j1]
  have h1 : 2 * (j : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (((2 * j).choose j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h3 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h1, h2, h3]


end Oeis179524Conj4
