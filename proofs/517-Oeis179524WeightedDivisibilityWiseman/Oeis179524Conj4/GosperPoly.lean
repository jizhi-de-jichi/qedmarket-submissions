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

public import Oeis179524Conj4.WZParts
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Choose.Vandermonde

@[expose] public section

/-!
# Gosper interpolation polynomial for OEIS A179524 `conjecture4`

This module constructs the degree-$j$ Lagrange interpolation polynomial $h_j \in \mathbb{Q}[X]$
satisfying the Gosper functional equation
$-(y + j + 1)(2j + 1 - y) h_j(y + 1) - y^2 h_j(y) = 1/4$ identically.
-/

namespace Oeis179524Conj4

/-! ### Part 5: Gosper polynomial $h_j(X)$ via Lagrange interpolation -/

def SAlt (j k : ℕ) : ℤ :=
  ∑ r ∈ Finset.range k, (-1 : ℤ) ^ r * ((2 * j + 1).choose r : ℤ) * ((r + j).choose j : ℤ)

def hVal (j k : ℕ) : ℚ :=
  (-1 : ℚ) ^ k / 4 * ((k - 1).factorial : ℚ) ^ 2 * ((2 * j + 1 - k).factorial : ℚ) /
    ((k + j).factorial : ℚ) * (j.factorial : ℚ) / ((2 * j + 1).factorial : ℚ) * (SAlt j k : ℚ)

private lemma hVal_one (j : ℕ) :
    hVal j 1 = -1 / (4 * ((j : ℚ) + 1) * (2 * (j : ℚ) + 1)) := by
  unfold hVal SAlt
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_zero_right, zero_add,
    Nat.choose_self, mul_one, Int.cast_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
    one_pow, pow_one]
  have h1 : 2 * j + 1 - 1 = 2 * j := by omega
  have h2 : ((2 * j + 1).factorial : ℚ) = (2 * (j : ℚ) + 1) * ((2 * j).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h3 : ((1 + j).factorial : ℚ) = ((j : ℚ) + 1) * (j.factorial : ℚ) := by
    rw [show 1 + j = j + 1 by omega, Nat.factorial_succ]; push_cast; ring
  rw [h1, h2, h3]
  have hf1 : ((2 * j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
  have hj2 : 2 * (j : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hf1, hf2, hj1, hj2]

private lemma hVal_rec (j k : ℕ) (hk1 : 1 ≤ k) (hkj : k ≤ j) :
    -((k : ℚ) + (j : ℚ) + 1) * (2 * (j : ℚ) + 1 - (k : ℚ)) * hVal j (k + 1) -
      (k : ℚ) ^ 2 * hVal j k = 1 / 4 := by
  unfold hVal
  have hS : (SAlt j (k + 1) : ℚ) - (SAlt j k : ℚ) =
      (-1 : ℚ) ^ k * (((2 * j + 1).choose k : ℕ) : ℚ) * (((k + j).choose j : ℕ) : ℚ) := by
    unfold SAlt
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have hfk : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    ring
  have hf2j : ((2 * j + 1 - k).factorial : ℚ) =
      (2 * (j : ℚ) + 1 - (k : ℚ)) * ((2 * j + 1 - (k + 1)).factorial : ℚ) := by
    have hsub : 2 * j + 1 - k = (2 * j + 1 - (k + 1)) + 1 := by omega
    rw [hsub, Nat.factorial_succ]
    have hcast : ((2 * j + 1 - (k + 1) + 1 : ℕ) : ℚ) = 2 * (j : ℚ) + 1 - (k : ℚ) := by
      have : 2 * j + 1 - (k + 1) + 1 = 2 * j + 1 - k := by omega
      rw [this, Nat.cast_sub (by omega)]
      push_cast; ring
    push_cast at hcast ⊢
    rw [← hcast]
  have hfkj : ((k + 1 + j).factorial : ℚ) = ((k : ℚ) + (j : ℚ) + 1) * ((k + j).factorial : ℚ) := by
    rw [show k + 1 + j = (k + j) + 1 by omega, Nat.factorial_succ]
    push_cast; ring
  have hch1 : (((2 * j + 1).choose k : ℕ) : ℚ) * (k.factorial : ℚ) *
      ((2 * j + 1 - k).factorial : ℚ) = ((2 * j + 1).factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * j + 1 by omega)
  have hch2 : (((k + j).choose j : ℕ) : ℚ) * (j.factorial : ℚ) * (k.factorial : ℚ) =
      ((k + j).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ k + j by omega)
    rw [show k + j - j = k by omega] at h
    exact_mod_cast h
  have hd1 : ((k + j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd2 : ((2 * j + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd3 : (k : ℚ) + (j : ℚ) + 1 ≠ 0 := by positivity
  have hsubk : k + 1 - 1 = k := by omega
  rw [hsubk, hfkj, pow_succ (-1 : ℚ) k]
  have hsimp :
      -((k : ℚ) + (j : ℚ) + 1) * (2 * (j : ℚ) + 1 - (k : ℚ)) *
        ((-1 : ℚ) ^ k * -1 / 4 * (k.factorial : ℚ) ^ 2 *
          ((2 * j + 1 - (k + 1)).factorial : ℚ) /
          (((k : ℚ) + (j : ℚ) + 1) * ((k + j).factorial : ℚ)) * (j.factorial : ℚ) /
          ((2 * j + 1).factorial : ℚ) * (SAlt j (k + 1) : ℚ)) -
      (k : ℚ) ^ 2 *
        ((-1 : ℚ) ^ k / 4 * ((k - 1).factorial : ℚ) ^ 2 * ((2 * j + 1 - k).factorial : ℚ) /
          ((k + j).factorial : ℚ) * (j.factorial : ℚ) / ((2 * j + 1).factorial : ℚ) *
          (SAlt j k : ℚ)) =
      (-1 : ℚ) ^ k / 4 * (k.factorial : ℚ) ^ 2 * ((2 * j + 1 - k).factorial : ℚ) *
        (j.factorial : ℚ) / (((k + j).factorial : ℚ) * ((2 * j + 1).factorial : ℚ)) *
        ((SAlt j (k + 1) : ℚ) - (SAlt j k : ℚ)) := by
    rw [hf2j, hfk]
    field_simp [hd1, hd2, hd3]
  rw [hsimp, hS]
  have hsign : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hprod : (k.factorial : ℚ) ^ 2 * ((2 * j + 1 - k).factorial : ℚ) * (j.factorial : ℚ) *
      ((((2 * j + 1).choose k : ℕ) : ℚ) * (((k + j).choose j : ℕ) : ℚ)) =
      ((k + j).factorial : ℚ) * ((2 * j + 1).factorial : ℚ) := by
    rw [← hch1, ← hch2]
    ring
  calc
    (-1 : ℚ) ^ k / 4 * (k.factorial : ℚ) ^ 2 * ((2 * j + 1 - k).factorial : ℚ) *
        (j.factorial : ℚ) / (((k + j).factorial : ℚ) * ((2 * j + 1).factorial : ℚ)) *
        ((-1 : ℚ) ^ k * (((2 * j + 1).choose k : ℕ) : ℚ) * (((k + j).choose j : ℕ) : ℚ))
        = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) / 4 *
            ((k.factorial : ℚ) ^ 2 * ((2 * j + 1 - k).factorial : ℚ) * (j.factorial : ℚ) *
              ((((2 * j + 1).choose k : ℕ) : ℚ) * (((k + j).choose j : ℕ) : ℚ))) /
            (((k + j).factorial : ℚ) * ((2 * j + 1).factorial : ℚ)) := by ring
    _ = 1 / 4 * (((k + j).factorial : ℚ) * ((2 * j + 1).factorial : ℚ)) /
          (((k + j).factorial : ℚ) * ((2 * j + 1).factorial : ℚ)) := by rw [hsign, hprod]
    _ = 1 / 4 := by field_simp [hd1, hd2]

private lemma sum_alt_choose (N b : ℕ) :
    ∑ t ∈ Finset.range (b + 1), (-1 : ℤ) ^ t * ((N + 1).choose t : ℤ) =
      (-1 : ℤ) ^ b * (N.choose b : ℤ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, pow_succ]
    push_cast
    ring

private lemma choose_add_eq_sum (r j : ℕ) :
    (r + j).choose j = ∑ m ∈ Finset.range (j + 1), j.choose m * r.choose m := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl ?_
  intro m hm
  have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Nat.choose_symm hmj, mul_comm]

lemma SAlt_eq_pos (j k : ℕ) (hk1 : 1 ≤ k) (hkj : k ≤ j + 1) :
    SAlt j k = (-1 : ℤ) ^ (k - 1) *
      ∑ m ∈ Finset.range k,
        (j.choose m : ℤ) * ((2 * j + 1).choose m : ℤ) * ((2 * j - m).choose (k - 1 - m) : ℤ) := by
  unfold SAlt
  have hstep1 :
      ∑ r ∈ Finset.range k, (-1 : ℤ) ^ r * ((2 * j + 1).choose r : ℤ) * ((r + j).choose j : ℤ) =
      ∑ r ∈ Finset.range k, ∑ m ∈ Finset.range k,
        (-1 : ℤ) ^ r * ((2 * j + 1).choose r : ℤ) * (j.choose m : ℤ) * (r.choose m : ℤ) := by
    refine Finset.sum_congr rfl ?_
    intro r hr
    have hrk : r < k := Finset.mem_range.mp hr
    rw [choose_add_eq_sum r j]
    have hsplit : ∑ m ∈ Finset.range (j + 1), j.choose m * r.choose m =
        ∑ m ∈ Finset.range k, j.choose m * r.choose m := by
      symm
      refine Finset.sum_subset (Finset.range_mono hkj) ?_
      intro m _ hmk
      have hrm : r < m := lt_of_lt_of_le hrk (not_lt.mp (by simpa [Finset.mem_range] using hmk))
      rw [Nat.choose_eq_zero_of_lt hrm, mul_zero]
    rw [hsplit]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m _
    ring
  rw [hstep1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro m hm
  have hmk : m < k := Finset.mem_range.mp hm
  have hrew :
      ∑ r ∈ Finset.range k,
        (-1 : ℤ) ^ r * ((2 * j + 1).choose r : ℤ) * (j.choose m : ℤ) * (r.choose m : ℤ) =
      (j.choose m : ℤ) * ((2 * j + 1).choose m : ℤ) *
        ∑ r ∈ Finset.Ico m k, (-1 : ℤ) ^ r * ((2 * j + 1 - m).choose (r - m) : ℤ) := by
    rw [Finset.mul_sum]
    have hsplit : ∑ r ∈ Finset.range k,
          (-1 : ℤ) ^ r * ((2 * j + 1).choose r : ℤ) * (j.choose m : ℤ) * (r.choose m : ℤ) =
        ∑ r ∈ Finset.Ico m k,
          (-1 : ℤ) ^ r * ((2 * j + 1).choose r : ℤ) * (j.choose m : ℤ) * (r.choose m : ℤ) := by
      symm
      refine Finset.sum_subset (fun r hr => Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2) ?_
      intro r hr hnot
      have hrm : r < m := by
        simp only [Finset.mem_Ico, Finset.mem_range] at hr hnot
        omega
      rw [Nat.choose_eq_zero_of_lt hrm]
      simp
    rw [hsplit]
    refine Finset.sum_congr rfl ?_
    intro r hr
    have hmr : m ≤ r := (Finset.mem_Ico.mp hr).1
    have hmul : (2 * j + 1).choose r * r.choose m =
        (2 * j + 1).choose m * (2 * j + 1 - m).choose (r - m) := Nat.choose_mul hmr
    have hmulz : ((2 * j + 1).choose r : ℤ) * (r.choose m : ℤ) =
        ((2 * j + 1).choose m : ℤ) * ((2 * j + 1 - m).choose (r - m) : ℤ) := by
      exact_mod_cast hmul
    linear_combination (-1 : ℤ) ^ r * (j.choose m : ℤ) * hmulz
  rw [hrew]
  have hshift :
      ∑ r ∈ Finset.Ico m k, (-1 : ℤ) ^ r * ((2 * j + 1 - m).choose (r - m) : ℤ) =
      (-1 : ℤ) ^ m *
        ∑ t ∈ Finset.range ((k - 1 - m) + 1), (-1 : ℤ) ^ t * ((2 * j - m + 1).choose t : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => r - m) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢
      omega
    · intro r1 hr1 r2 hr2 h
      simp only [Finset.mem_Ico] at hr1 hr2
      omega
    · intro t ht
      refine ⟨t + m, ?_, by omega⟩
      simp only [Finset.mem_range, Finset.mem_Ico] at ht ⊢
      omega
    · intro r hr
      have hmr : m ≤ r := (Finset.mem_Ico.mp hr).1
      have h2j : 2 * j + 1 - m = 2 * j - m + 1 := by omega
      rw [h2j, ← mul_assoc, ← pow_add, show m + (r - m) = r by omega]
  rw [hshift, sum_alt_choose (2 * j - m) (k - 1 - m)]
  have hpow : (-1 : ℤ) ^ m * (-1 : ℤ) ^ (k - 1 - m) = (-1 : ℤ) ^ (k - 1) := by
    rw [← pow_add, show m + (k - 1 - m) = k - 1 by omega]
  calc
    (j.choose m : ℤ) * ((2 * j + 1).choose m : ℤ) *
        ((-1 : ℤ) ^ m * ((-1 : ℤ) ^ (k - 1 - m) * ((2 * j - m).choose (k - 1 - m) : ℤ)))
        = ((-1 : ℤ) ^ m * (-1 : ℤ) ^ (k - 1 - m)) *
            ((j.choose m : ℤ) * ((2 * j + 1).choose m : ℤ) *
              ((2 * j - m).choose (k - 1 - m) : ℤ)) := by ring
    _ = (-1 : ℤ) ^ (k - 1) *
          ((j.choose m : ℤ) * ((2 * j + 1).choose m : ℤ) *
            ((2 * j - m).choose (k - 1 - m) : ℤ)) := by rw [hpow]

noncomputable def lagrangeBasis (j k : ℕ) : Polynomial ℚ :=
  ∏ i ∈ (Finset.Icc 1 (j + 1)).erase k,
    Polynomial.C (1 / ((k : ℚ) - (i : ℚ))) * (Polynomial.X - Polynomial.C (i : ℚ))

private lemma lagrangeBasis_eval_self (j k : ℕ) :
    (lagrangeBasis j k).eval (k : ℚ) = 1 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_one
  intro i hi
  have hne : i ≠ k := (Finset.mem_erase.mp hi).1
  have hsub : (k : ℚ) - (i : ℚ) ≠ 0 := by
    intro h
    apply hne
    have : (k : ℚ) = (i : ℚ) := sub_eq_zero.mp h
    exact (Nat.cast_injective this).symm
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  field_simp [hsub]

private lemma lagrangeBasis_eval_other (j k m : ℕ) (hm : m ∈ Finset.Icc 1 (j + 1)) (hne : m ≠ k) :
    (lagrangeBasis j k).eval (m : ℚ) = 0 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hm⟩)
  simp

private lemma lagrangeBasis_natDegree_le (j k : ℕ) (hk : k ∈ Finset.Icc 1 (j + 1)) :
    (lagrangeBasis j k).natDegree ≤ j := by
  unfold lagrangeBasis
  have hcard : ((Finset.Icc 1 (j + 1)).erase k).card = j := by
    rw [Finset.card_erase_of_mem hk, Nat.card_Icc]
    omega
  calc
    (∏ i ∈ (Finset.Icc 1 (j + 1)).erase k,
        Polynomial.C (1 / ((k : ℚ) - (i : ℚ))) * (Polynomial.X - Polynomial.C (i : ℚ))).natDegree
        ≤ ∑ i ∈ (Finset.Icc 1 (j + 1)).erase k,
            (Polynomial.C (1 / ((k : ℚ) - (i : ℚ))) *
              (Polynomial.X - Polynomial.C (i : ℚ))).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i ∈ (Finset.Icc 1 (j + 1)).erase k, 1 := by
          refine Finset.sum_le_sum ?_
          intro i _
          calc
            (Polynomial.C (1 / ((k : ℚ) - (i : ℚ))) *
                (Polynomial.X - Polynomial.C (i : ℚ))).natDegree
                ≤ (Polynomial.C (1 / ((k : ℚ) - (i : ℚ)))).natDegree +
                  (Polynomial.X - Polynomial.C (i : ℚ)).natDegree := Polynomial.natDegree_mul_le
            _ = 0 + 1 := by
                  rw [Polynomial.natDegree_C, Polynomial.natDegree_X_sub_C]
            _ = 1 := by omega
    _ = j := by simp [hcard]

lemma prod_natDegree_le_coeff (s : Finset ℕ) (f : ℕ → ℚ) (g : ℕ → ℚ) :
    (∏ i ∈ s, (Polynomial.C (f i) * (Polynomial.X - Polynomial.C (g i)))).coeff s.card =
      ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    set P := ∏ i ∈ s, (Polynomial.C (f i) * (Polynomial.X - Polynomial.C (g i)))
    have hdegP : P.natDegree ≤ s.card := by
      calc
        P.natDegree ≤ ∑ i ∈ s, (Polynomial.C (f i) * (Polynomial.X - Polynomial.C (g i))).natDegree :=
          Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _i ∈ s, 1 := by
              refine Finset.sum_le_sum ?_
              intro i _
              calc
                (Polynomial.C (f i) * (Polynomial.X - Polynomial.C (g i))).natDegree
                    ≤ (Polynomial.C (f i)).natDegree +
                      (Polynomial.X - Polynomial.C (g i)).natDegree := Polynomial.natDegree_mul_le
                _ = 0 + 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_sub_C]
                _ = 1 := by omega
        _ = s.card := by simp
    have hgt : P.coeff (s.card + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hmul : Polynomial.C (f a) * (Polynomial.X - Polynomial.C (g a)) * P =
        Polynomial.C (f a) * (Polynomial.X * P) - Polynomial.C (f a * g a) * P := by
      rw [map_mul]; ring
    rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, hgt, mul_zero, sub_zero, ih]

private lemma prod_sub_erase_Icc (j k : ℕ) (hk1 : 1 ≤ k) (hkj : k ≤ j + 1) :
    ∏ i ∈ (Finset.Icc 1 (j + 1)).erase k, ((k : ℚ) - (i : ℚ)) =
      (-1 : ℚ) ^ (j + 1 - k) * ((k - 1).factorial : ℚ) * ((j + 1 - k).factorial : ℚ) := by
  have hunion : (Finset.Icc 1 (j + 1)).erase k =
      Finset.Ico 1 k ∪ Finset.Ioc k (j + 1) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Ico 1 k) (Finset.Ioc k (j + 1)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Ico, Finset.mem_Ioc] at hi1 hi2
    omega
  rw [hunion, Finset.prod_union hdisj]
  have hL : ∏ i ∈ Finset.Ico 1 k, ((k : ℚ) - (i : ℚ)) = ((k - 1).factorial : ℚ) := by
    have hbij : ∏ i ∈ Finset.Ico 1 k, ((k : ℚ) - (i : ℚ)) =
        ∏ t ∈ Finset.range (k - 1), ((t : ℚ) + 1) := by
      refine Finset.prod_bij (fun i _ => k - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
        omega
      · intro i1 hi1 i2 hi2 h
        simp only [Finset.mem_Ico] at hi1 hi2
        omega
      · intro t ht
        have ht' : t < k - 1 := Finset.mem_range.mp ht
        refine ⟨k - 1 - t, ?_, by omega⟩
        simp only [Finset.mem_Ico]
        omega
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        have h1 : ((k - 1 - i : ℕ) : ℚ) + 1 = (k : ℚ) - (i : ℚ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring
        exact h1.symm
    rw [hbij]
    clear hbij
    induction (k - 1) with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast; ring
  have hR : ∏ i ∈ Finset.Ioc k (j + 1), ((k : ℚ) - (i : ℚ)) =
      (-1 : ℚ) ^ (j + 1 - k) * ((j + 1 - k).factorial : ℚ) := by
    have hbij : ∏ i ∈ Finset.Ioc k (j + 1), ((k : ℚ) - (i : ℚ)) =
        ∏ t ∈ Finset.range (j + 1 - k), (-((t : ℚ) + 1)) := by
      refine Finset.prod_bij (fun i _ => i - k - 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ioc, Finset.mem_range] at hi ⊢
        omega
      · intro i1 hi1 i2 hi2 h
        simp only [Finset.mem_Ioc] at hi1 hi2
        omega
      · intro t ht
        refine ⟨k + 1 + t, ?_, by omega⟩
        simp only [Finset.mem_range, Finset.mem_Ioc] at ht ⊢
        omega
      · intro i hi
        simp only [Finset.mem_Ioc] at hi
        have h1 : (((i - k - 1 : ℕ) : ℚ) + 1) = (i : ℚ) - (k : ℚ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring
        linarith
    rw [hbij]
    clear hbij
    induction (j + 1 - k) with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]
      push_cast; ring
  rw [hL, hR]
  ring

lemma lagrangeBasis_coeff_j (j k : ℕ) (hk : k ∈ Finset.Icc 1 (j + 1)) :
    (lagrangeBasis j k).coeff j =
      (-1 : ℚ) ^ (j + 1 - k) / (((k - 1).factorial : ℚ) * ((j + 1 - k).factorial : ℚ)) := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkj : k ≤ j + 1 := (Finset.mem_Icc.mp hk).2
  have hcard : ((Finset.Icc 1 (j + 1)).erase k).card = j := by
    rw [Finset.card_erase_of_mem hk, Nat.card_Icc]
    omega
  unfold lagrangeBasis
  have hpc := prod_natDegree_le_coeff ((Finset.Icc 1 (j + 1)).erase k)
    (fun i => 1 / ((k : ℚ) - (i : ℚ))) (fun i => (i : ℚ))
  rw [hcard] at hpc
  rw [hpc]
  rw [Finset.prod_div_distrib, Finset.prod_const_one, prod_sub_erase_Icc j k hk1 hkj]
  have hf1 : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((j + 1 - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsign : (-1 : ℚ) ^ (j + 1 - k) * (-1 : ℚ) ^ (j + 1 - k) = 1 := by
    rw [← mul_pow]; norm_num
  have hne : (-1 : ℚ) ^ (j + 1 - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hf1, hf2, hne]
  linear_combination hsign.symm

lemma lagrangeBasis_eval_half (j k : ℕ) (hk : k ∈ Finset.Icc 1 (j + 1)) :
    (lagrangeBasis j k).eval (1 / 2 : ℚ) =
      (-1 : ℚ) ^ (k - 1) * 2 / (2 * (k : ℚ) - 1) / (4 : ℚ) ^ (j + 1) *
        (((2 * j + 2).choose (j + 1) : ℕ) : ℚ) * (k : ℚ) * (((j + 1).choose k : ℕ) : ℚ) := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkj : k ≤ j + 1 := (Finset.mem_Icc.mp hk).2
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  have hev :
      ∏ i ∈ (Finset.Icc 1 (j + 1)).erase k,
        (Polynomial.C (1 / ((k : ℚ) - (i : ℚ))) * (Polynomial.X - Polynomial.C (i : ℚ))).eval
          (1 / 2 : ℚ) =
      (∏ i ∈ (Finset.Icc 1 (j + 1)).erase k, ((1 / 2 : ℚ) - (i : ℚ))) /
        (∏ i ∈ (Finset.Icc 1 (j + 1)).erase k, ((k : ℚ) - (i : ℚ))) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl ?_
    intro i _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    ring
  rw [hev, prod_sub_erase_Icc j k hk1 hkj]
  have hfull : ∏ i ∈ Finset.Icc 1 (j + 1), ((1 / 2 : ℚ) - (i : ℚ)) =
      (-1 : ℚ) ^ (j + 1) * pochHalfNat (j + 1) := by
    unfold pochHalfNat
    have hbij : ∏ i ∈ Finset.Icc 1 (j + 1), ((1 / 2 : ℚ) - (i : ℚ)) =
        ∏ r ∈ Finset.range (j + 1), (-((2 * (r : ℚ) + 1) / 2)) := by
      refine Finset.prod_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
        omega
      · intro i1 hi1 i2 hi2 h
        simp only [Finset.mem_Icc] at hi1 hi2
        omega
      · intro r hr
        refine ⟨r + 1, ?_, by omega⟩
        simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢
        omega
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        rw [Nat.cast_sub (by omega)]
        push_cast; ring
    rw [hbij, Finset.prod_neg, Finset.card_range]
  have hmul_num : ((1 / 2 : ℚ) - (k : ℚ)) *
      ∏ i ∈ (Finset.Icc 1 (j + 1)).erase k, ((1 / 2 : ℚ) - (i : ℚ)) =
      (-1 : ℚ) ^ (j + 1) * pochHalfNat (j + 1) := by
    rw [Finset.mul_prod_erase (Finset.Icc 1 (j + 1)) (fun i => (1 / 2 : ℚ) - (i : ℚ)) hk, hfull]
  have h2k : 2 * (k : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
    linarith
  have hhalf_k : (1 / 2 : ℚ) - (k : ℚ) ≠ 0 := by
    intro h; apply h2k; linarith
  have hnum : ∏ i ∈ (Finset.Icc 1 (j + 1)).erase k, ((1 / 2 : ℚ) - (i : ℚ)) =
      (-1 : ℚ) ^ (j + 1) * pochHalfNat (j + 1) / ((1 / 2 : ℚ) - (k : ℚ)) :=
    eq_div_of_mul_eq hhalf_k (by rw [mul_comm]; exact hmul_num)
  rw [hnum, pochHalfNat_eq_choose (j + 1)]
  have h2j2 : 2 * (j + 1) = 2 * j + 2 := by omega
  rw [h2j2]
  have hch : (((j + 1).choose k : ℕ) : ℚ) * (k.factorial : ℚ) * ((j + 1 - k).factorial : ℚ) =
      ((j + 1).factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkj
  have hfk : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
  have hf1 : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((j + 1 - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : (4 : ℚ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hs1 : (-1 : ℚ) ^ (j + 1 - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsign : (-1 : ℚ) ^ (j + 1) = -((-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (j + 1 - k)) := by
    rw [← pow_add, show (k - 1) + (j + 1 - k) = j by omega, pow_succ]
    ring
  rw [← hch, hfk, hsign, show (1 / 2 : ℚ) - (k : ℚ) = -(2 * (k : ℚ) - 1) / 2 by ring]
  field_simp [hf1, hf2, h4, hs1, h2k]

noncomputable def hPoly (j : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.Icc 1 (j + 1), Polynomial.C (hVal j k) * lagrangeBasis j k

lemma hPoly_natDegree_le (j : ℕ) : (hPoly j).natDegree ≤ j := by
  unfold hPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro k hk
  calc
    (Polynomial.C (hVal j k) * lagrangeBasis j k).natDegree
        ≤ (Polynomial.C (hVal j k)).natDegree + (lagrangeBasis j k).natDegree :=
          Polynomial.natDegree_mul_le
    _ = 0 + (lagrangeBasis j k).natDegree := by rw [Polynomial.natDegree_C]
    _ ≤ j := by simpa using lagrangeBasis_natDegree_le j k hk

private lemma hPoly_eval_nat (j k : ℕ) (hk : k ∈ Finset.Icc 1 (j + 1)) :
    (hPoly j).eval (k : ℚ) = hVal j k := by
  unfold hPoly
  rw [Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single k]
  · simp [lagrangeBasis_eval_self]
  · intro m hm hmk
    simp [lagrangeBasis_eval_other j m k hk hmk.symm]
  · intro hnot
    exact absurd hk hnot

private noncomputable def QPoly (j : ℕ) : Polynomial ℚ :=
  -(Polynomial.X + Polynomial.C ((j : ℚ) + 1)) * (Polynomial.C (2 * (j : ℚ) + 1) - Polynomial.X) *
      (hPoly j).comp (Polynomial.X + 1) -
    Polynomial.X ^ 2 * hPoly j - Polynomial.C (1 / 4 : ℚ)

private lemma QPoly_monomial_coeff_zero (j d n : ℕ) (hd : d ≤ j) (hn : j < n) :
    ((-(Polynomial.X + Polynomial.C ((j : ℚ) + 1)) *
        (Polynomial.C (2 * (j : ℚ) + 1) - Polynomial.X) *
        (Polynomial.X + 1) ^ d - Polynomial.X ^ 2 * Polynomial.X ^ d)).coeff n = 0 := by
  have hpoly :
      -(Polynomial.X + Polynomial.C ((j : ℚ) + 1)) *
          (Polynomial.C (2 * (j : ℚ) + 1) - Polynomial.X) * (Polynomial.X + 1) ^ d -
        Polynomial.X ^ 2 * Polynomial.X ^ d =
      Polynomial.X ^ 2 * ((Polynomial.X + 1) ^ d - Polynomial.X ^ d) -
        Polynomial.C (j : ℚ) * (Polynomial.X * (Polynomial.X + 1) ^ d) -
        Polynomial.C (((j : ℚ) + 1) * (2 * (j : ℚ) + 1)) * (Polynomial.X + 1) ^ d := by
    simp only [map_mul, map_add, map_one, map_ofNat]
    ring
  rw [hpoly, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul]
  have h3 : ((Polynomial.X + 1 : Polynomial ℚ) ^ d).coeff n = 0 := by
    rw [Polynomial.coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [h3, mul_zero, sub_zero]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_add_one_pow]
  by_cases hn' : n' = 0
  · subst hn'
    have hj0 : j = 0 := by omega
    have hd0 : d = 0 := by omega
    subst hj0 hd0
    simp
  · obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
    have hX2 : (Polynomial.X ^ 2 * ((Polynomial.X + 1 : Polynomial ℚ) ^ d - Polynomial.X ^ d)).coeff
        (m + 1 + 1) = ((Polynomial.X + 1 : Polynomial ℚ) ^ d - Polynomial.X ^ d).coeff m := by
      rw [show m + 1 + 1 = m + 2 by omega, Polynomial.coeff_X_pow_mul']
      simp
    rw [hX2, Polynomial.coeff_sub, Polynomial.coeff_X_add_one_pow, Polynomial.coeff_X_pow]
    by_cases hdm : d = m + 1
    · subst hdm
      have hjeq : j = m + 1 := by omega
      subst hjeq
      have hne : m ≠ m + 1 := by omega
      simp only [hne, ↓reduceIte, sub_zero, Nat.choose_self, Nat.cast_one, mul_one]
      have hch : (m + 1).choose m = m + 1 := by
        rw [← Nat.choose_symm (by omega), show m + 1 - m = 1 by omega, Nat.choose_one_right]
      rw [hch]
      push_cast; ring
    · have hlt1 : d < m + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt1, Nat.cast_zero, mul_zero, sub_zero]
      by_cases hdm0 : d = m
      · subst hdm0
        simp
      · have hlt2 : d < m := by omega
        have hne : m ≠ d := by omega
        simp [Nat.choose_eq_zero_of_lt hlt2, hne]

private lemma QPoly_natDegree_le (j : ℕ) : (QPoly j).natDegree ≤ j := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have hsum : hPoly j =
      ∑ d ∈ Finset.range (j + 1), Polynomial.C ((hPoly j).coeff d) * Polynomial.X ^ d :=
    Polynomial.as_sum_range_C_mul_X_pow' (hPoly j) (Nat.lt_succ_of_le (hPoly_natDegree_le j))
  have hcomp : (hPoly j).comp (Polynomial.X + 1) =
      ∑ d ∈ Finset.range (j + 1), Polynomial.C ((hPoly j).coeff d) * (Polynomial.X + 1) ^ d := by
    conv_lhs => rw [hsum]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl ?_
    intro d _
    simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp]
  unfold QPoly
  have hC : (Polynomial.C (1 / 4 : ℚ)).coeff n = 0 := by
    rw [Polynomial.coeff_C]
    have : n ≠ 0 := by omega
    simp [this]
  rw [Polynomial.coeff_sub, hC, sub_zero]
  have hrew :
      -(Polynomial.X + Polynomial.C ((j : ℚ) + 1)) * (Polynomial.C (2 * (j : ℚ) + 1) - Polynomial.X) *
          (hPoly j).comp (Polynomial.X + 1) -
        Polynomial.X ^ 2 * hPoly j =
      -(Polynomial.X + Polynomial.C ((j : ℚ) + 1)) * (Polynomial.C (2 * (j : ℚ) + 1) - Polynomial.X) *
          (∑ d ∈ Finset.range (j + 1), Polynomial.C ((hPoly j).coeff d) * (Polynomial.X + 1) ^ d) -
        Polynomial.X ^ 2 *
          (∑ d ∈ Finset.range (j + 1), Polynomial.C ((hPoly j).coeff d) * Polynomial.X ^ d) := by
    congr 1
    · rw [hcomp]
    · exact congrArg (Polynomial.X ^ 2 * ·) hsum
  rw [hrew]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro d hd
  have hdj : d ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have hfac :
      -(Polynomial.X + Polynomial.C ((j : ℚ) + 1)) *
          (Polynomial.C (2 * (j : ℚ) + 1) - Polynomial.X) *
          (Polynomial.C ((hPoly j).coeff d) * (Polynomial.X + 1) ^ d) -
        Polynomial.X ^ 2 * (Polynomial.C ((hPoly j).coeff d) * Polynomial.X ^ d) =
      Polynomial.C ((hPoly j).coeff d) *
        (-(Polynomial.X + Polynomial.C ((j : ℚ) + 1)) *
          (Polynomial.C (2 * (j : ℚ) + 1) - Polynomial.X) * (Polynomial.X + 1) ^ d -
          Polynomial.X ^ 2 * Polynomial.X ^ d) := by ring
  rw [hfac, Polynomial.coeff_C_mul, QPoly_monomial_coeff_zero j d n hdj hn, mul_zero]

private lemma QPoly_eq_zero (j : ℕ) : QPoly j = 0 := by
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (QPoly j)
    ((Finset.range (j + 1)).image (fun k : ℕ => (k : ℚ)))
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    unfold QPoly
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_comp,
      Polynomial.eval_one]
    have hk1_mem : k + 1 ∈ Finset.Icc 1 (j + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hev1 : (hPoly j).eval ((k : ℚ) + 1) = hVal j (k + 1) := by
      have := hPoly_eval_nat j (k + 1) hk1_mem
      push_cast at this
      exact this
    rw [hev1]
    rcases k with _ | k'
    · simp only [Nat.cast_zero, zero_add, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
      rw [hVal_one]
      have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
      have hj2 : 2 * (j : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hj1, hj2]
      ring
    · have hk_mem : k' + 1 ∈ Finset.Icc 1 (j + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hPoly_eval_nat j (k' + 1) hk_mem]
      have hrec := hVal_rec j (k' + 1) (by omega) hkj
      linarith
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (QPoly_natDegree_le j)

lemma hPoly_eval_rec (j : ℕ) (y : ℚ) :
    -(y + (j : ℚ) + 1) * (2 * (j : ℚ) + 1 - y) * (hPoly j).eval (y + 1) -
      y ^ 2 * (hPoly j).eval y = 1 / 4 := by
  have h := congrArg (Polynomial.eval y) (QPoly_eq_zero j)
  unfold QPoly at h
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_comp,
    Polynomial.eval_one, Polynomial.eval_zero] at h
  linarith


end Oeis179524Conj4
