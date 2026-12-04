module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Elementary proof of OEIS A179537 `conjecture3`

We prove that for every $n \ge 1$,
$$n \mid \sum_{k=0}^{n-1} (42k + 37) (-1)^k a(k),$$
where $a(k) = \sum_{j=0}^k \binom{k}{j}^2 \binom{k-j}{j}^2 (-16)^j$.

The proof is completely elementary and consists of three exact algebraic identities:
1. Using $\binom{k}{j}\binom{k-j}{j} = \binom{k}{2j}\binom{2j}{j}$ and splitting
   $42k + 37 = 21(2k + 1 - 2j) + 2(21j + 8)$, we decompose the sum into $S_1(n) + S_2(n)$.
2. Every $j$-term of $S_1(n)$ is an explicit integer multiple of $n$ via the double
   Chu–Vandermonde identity and alternating telescoping.
3. For $S_2(n)$, we sum by parts using the exact WZ telescoping difference
   $(21j + 8)\binom{2j}{j}^3 = H(j + 1) - H(j)$ where
   $H(j) = 8j \binom{2j-1}{j-1} \sum_{r=0}^{j-1} \binom{j-1+r}{r}^2$:
   the boundary term is manifestly divisible by $n$ for both even and odd $n$, and each
   interior term reduces to $(2j-1) T_2(n, j-1) + 8j T_2(n, j)$, which has an exact
   closed-form telescoping evaluation divisible by $n$.
-/

namespace Oeis179537Conj3

/-! ### Basic binomial identities -/

private lemma mul_choose_succ (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  have h := Nat.add_one_mul_choose_eq n k
  linarith

private lemma add_choose_eq_sum_range (m n k : ℕ) :
    (m + n).choose k = ∑ j ∈ Finset.range (k + 1), m.choose j * n.choose (k - j) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * n.choose j) k]

private lemma choose_mul_choose_sub (k j : ℕ) :
    k.choose j * (k - j).choose j = k.choose (2 * j) * (2 * j).choose j := by
  by_cases h : 2 * j ≤ k
  · have hmul := Nat.choose_mul (n := k) (k := 2 * j) (s := j) (by omega)
    have hsub : 2 * j - j = j := by omega
    rw [hsub] at hmul
    rw [hmul]
  · have h1 : k.choose (2 * j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : (k - j).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h1, h2]
    ring

/-! ### Part 1: Exact $n$-factor for $S_1(n)$ -/

private lemma double_vandermonde_choose (j n : ℕ) :
    (2 * j).choose j * (2 * j + n).choose (2 * j) =
      ∑ r ∈ Finset.range (j + 1),
        (2 * j).choose (j - r) * n.choose r * (2 * j + n + r).choose (2 * j + n) := by
  have hexpand : ∀ r ∈ Finset.range (j + 1),
      (2 * j).choose (j - r) * n.choose r * (2 * j + n + r).choose (2 * j + n) =
        ∑ a ∈ Finset.range (j + 1),
          (2 * j).choose (j - r) * n.choose r * ((2 * j + n).choose a * r.choose a) := by
    intro r hr
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Nat.choose_symm_add, add_choose_eq_sum_range]
    have hsym : ∀ a ∈ Finset.range (r + 1),
        (2 * j + n).choose a * r.choose (r - a) = (2 * j + n).choose a * r.choose a := by
      intro a ha
      rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
    rw [Finset.sum_congr rfl hsym]
    have hsub : Finset.range (r + 1) ⊆ Finset.range (j + 1) := Finset.range_mono (by omega)
    have hpad : ∑ a ∈ Finset.range (r + 1), (2 * j + n).choose a * r.choose a =
        ∑ a ∈ Finset.range (j + 1), (2 * j + n).choose a * r.choose a := by
      refine Finset.sum_subset hsub ?_
      intro a _ ha
      simp only [Finset.mem_range] at ha
      rw [Nat.choose_eq_zero_of_lt (show r < a by omega), mul_zero]
    rw [hpad, Finset.mul_sum]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  have hinner : ∀ a ∈ Finset.range (j + 1),
      ∑ r ∈ Finset.range (j + 1),
        (2 * j).choose (j - r) * n.choose r * ((2 * j + n).choose a * r.choose a) =
      (2 * j + n).choose j * (n.choose a * j.choose (j - a)) := by
    intro a ha
    have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hsplit : j + 1 = a + (j - a + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hzero : ∑ r ∈ Finset.range a,
        (2 * j).choose (j - r) * n.choose r * ((2 * j + n).choose a * r.choose a) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr)]
      ring
    rw [hzero, zero_add]
    have hshift : ∑ s ∈ Finset.range (j - a + 1),
        (2 * j).choose (j - (a + s)) * n.choose (a + s) *
          ((2 * j + n).choose a * (a + s).choose a) =
        (2 * j + n).choose a * n.choose a *
          ∑ s ∈ Finset.range (j - a + 1), (n - a).choose s * (2 * j).choose (j - a - s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro s _
      have hmul : n.choose (a + s) * (a + s).choose a = n.choose a * (n - a).choose (a + s - a) :=
        Nat.choose_mul (Nat.le_add_right a s)
      have hsub1 : a + s - a = s := by omega
      have hsub2 : j - (a + s) = j - a - s := by omega
      rw [hsub1] at hmul
      rw [hsub2]
      calc (2 * j).choose (j - a - s) * n.choose (a + s) *
              ((2 * j + n).choose a * (a + s).choose a)
          = (2 * j + n).choose a * (n.choose (a + s) * (a + s).choose a) *
              (2 * j).choose (j - a - s) := by ring
        _ = (2 * j + n).choose a * (n.choose a * (n - a).choose s) *
              (2 * j).choose (j - a - s) := by rw [hmul]
        _ = (2 * j + n).choose a * n.choose a *
              ((n - a).choose s * (2 * j).choose (j - a - s)) := by ring
    rw [hshift, ← add_choose_eq_sum_range (n - a) (2 * j) (j - a), Nat.choose_symm haj]
    by_cases han : a ≤ n
    · have heq : n - a + 2 * j = 2 * j + n - a := by omega
      rw [heq]
      have hcomb : (2 * j + n).choose j * j.choose a =
          (2 * j + n).choose a * (2 * j + n - a).choose (j - a) :=
        Nat.choose_mul haj
      calc (2 * j + n).choose a * n.choose a * (2 * j + n - a).choose (j - a)
          = ((2 * j + n).choose a * (2 * j + n - a).choose (j - a)) * n.choose a := by ring
        _ = ((2 * j + n).choose j * j.choose a) * n.choose a := by rw [← hcomb]
        _ = (2 * j + n).choose j * (n.choose a * j.choose a) := by ring
    · rw [Nat.choose_eq_zero_of_lt (show n < a by omega)]
      ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← add_choose_eq_sum_range n j j]
  have hfin : (2 * j + n).choose (2 * j) * (2 * j).choose j =
      (2 * j + n).choose j * (2 * j + n - j).choose (2 * j - j) :=
    Nat.choose_mul (show j ≤ 2 * j by omega)
  have hsub : 2 * j + n - j = n + j := by omega
  have hsub2 : 2 * j - j = j := by omega
  rw [hsub, hsub2] at hfin
  linarith

private lemma choose_sq_mul_central_eq_sum (j k : ℕ) :
    (2 * j).choose j * (k.choose (2 * j)) ^ 2 =
      ∑ r ∈ Finset.range (j + 1),
        (2 * j + 2 * r).choose r * (2 * j + r).choose j * j.choose r *
          (k + r).choose (2 * j + 2 * r) := by
  by_cases hk : k < 2 * j
  · rw [Nat.choose_eq_zero_of_lt hk]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro r _
    rw [Nat.choose_eq_zero_of_lt (show k + r < 2 * j + 2 * r by omega), mul_zero]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * j ≤ k by omega)
    have hdv := double_vandermonde_choose j n
    have hmul_lhs : (2 * j).choose j * ((2 * j + n).choose (2 * j)) ^ 2 =
        (2 * j + n).choose (2 * j) * ((2 * j).choose j * (2 * j + n).choose (2 * j)) := by ring
    rw [hmul_lhs, hdv, Finset.mul_sum]
    symm
    refine Finset.sum_congr rfl ?_
    intro r hr
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases hrn : r ≤ n
    · set D := r.factorial * (2 * j + r).factorial * j.factorial * (j + r).factorial *
          r.factorial * (j - r).factorial * (2 * j + 2 * r).factorial * (n - r).factorial *
          (2 * j).factorial * n.factorial * (2 * j + n).factorial
      have hpos : 0 < D := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      have f1 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * j + 2 * r by omega)
      have f2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j + r by omega)
      have f3 := Nat.choose_mul_factorial_mul_factorial hrj
      have f4 := Nat.choose_mul_factorial_mul_factorial (show 2 * j + 2 * r ≤ 2 * j + n + r by omega)
      have f5 := Nat.choose_mul_factorial_mul_factorial (show 2 * j ≤ 2 * j + n by omega)
      have f6 := Nat.choose_mul_factorial_mul_factorial (show j - r ≤ 2 * j by omega)
      have f7 := Nat.choose_mul_factorial_mul_factorial hrn
      have f8 := Nat.choose_mul_factorial_mul_factorial (show 2 * j + n ≤ 2 * j + n + r by omega)
      have s1 : 2 * j + 2 * r - r = 2 * j + r := by omega
      have s2 : 2 * j + r - j = j + r := by omega
      have s4 : 2 * j + n + r - (2 * j + 2 * r) = n - r := by omega
      have s5 : 2 * j + n - 2 * j = n := by omega
      have s6 : 2 * j - (j - r) = j + r := by omega
      have s8 : 2 * j + n + r - (2 * j + n) = r := by omega
      rw [s1] at f1; rw [s2] at f2; rw [s4] at f4; rw [s5] at f5; rw [s6] at f6; rw [s8] at f8
      calc (2 * j + 2 * r).choose r * (2 * j + r).choose j * j.choose r *
              (2 * j + n + r).choose (2 * j + 2 * r) * D
          = ((2 * j + 2 * r).choose r * r.factorial * (2 * j + r).factorial) *
            ((2 * j + r).choose j * j.factorial * (j + r).factorial) *
            (j.choose r * r.factorial * (j - r).factorial) *
            ((2 * j + n + r).choose (2 * j + 2 * r) * (2 * j + 2 * r).factorial * (n - r).factorial) *
            ((2 * j).factorial * n.factorial * (2 * j + n).factorial) := by dsimp [D]; ring
        _ = (2 * j + 2 * r).factorial * (2 * j + r).factorial * j.factorial *
            (2 * j + n + r).factorial * ((2 * j).factorial * n.factorial * (2 * j + n).factorial) := by
            rw [f1, f2, f3, f4]
        _ = ((2 * j + n).choose (2 * j) * (2 * j).factorial * n.factorial) *
            ((2 * j).choose (j - r) * (j - r).factorial * (j + r).factorial) *
            (n.choose r * r.factorial * (n - r).factorial) *
            ((2 * j + n + r).choose (2 * j + n) * (2 * j + n).factorial * r.factorial) *
            ((2 * j + 2 * r).factorial * (2 * j + r).factorial * j.factorial) := by
            rw [f5, f6, f7, f8]; ring
        _ = (2 * j + n).choose (2 * j) *
              ((2 * j).choose (j - r) * n.choose r * (2 * j + n + r).choose (2 * j + n)) * D := by
            dsimp [D]; ring
    · have h1 : n.choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : (2 * j + n + r).choose (2 * j + 2 * r) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h1, h2]
      ring

private lemma mul_choose_eq_choose_add_choose (j r k : ℕ) :
    (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) * ((k + r).choose (2 * j + 2 * r) : ℤ) =
      (2 * (j : ℤ) + 2 * (r : ℤ) + 1) *
        (((k + r + 1).choose (2 * j + 2 * r + 1) : ℤ) +
          ((k + r).choose (2 * j + 2 * r + 1) : ℤ)) := by
  by_cases hkr : k + r < 2 * j + 2 * r
  · rw [Nat.choose_eq_zero_of_lt hkr,
      Nat.choose_eq_zero_of_lt (show k + r + 1 < 2 * j + 2 * r + 1 by omega),
      Nat.choose_eq_zero_of_lt (show k + r < 2 * j + 2 * r + 1 by omega)]
    simp
  · have hle : 2 * j + 2 * r ≤ k + r := by omega
    have h1 : (2 * j + 2 * r + 1) * (k + r + 1).choose (2 * j + 2 * r + 1) =
        (k + r + 1) * (k + r).choose (2 * j + 2 * r) :=
      mul_choose_succ (k + r) (2 * j + 2 * r)
    have h2 : (k + r).choose (2 * j + 2 * r + 1) * (2 * j + 2 * r + 1) =
        (k + r).choose (2 * j + 2 * r) * (k + r - (2 * j + 2 * r)) :=
      Nat.choose_succ_right_eq (k + r) (2 * j + 2 * r)
    have h1z : ((2 * j + 2 * r + 1 : ℕ) : ℤ) * ((k + r + 1).choose (2 * j + 2 * r + 1) : ℤ) =
        ((k + r + 1 : ℕ) : ℤ) * ((k + r).choose (2 * j + 2 * r) : ℤ) := by
      exact_mod_cast h1
    have h2z : ((k + r).choose (2 * j + 2 * r + 1) : ℤ) * ((2 * j + 2 * r + 1 : ℕ) : ℤ) =
        ((k + r).choose (2 * j + 2 * r) : ℤ) * ((k + r - (2 * j + 2 * r) : ℕ) : ℤ) := by
      exact_mod_cast h2
    rw [Nat.cast_sub hle] at h2z
    push_cast at h1z h2z
    linarith

private lemma choose_mul_succ_choose_eq_mul_choose_choose (n j r : ℕ) (hn : 1 ≤ n) :
    (2 * j + 2 * r + 1) * (2 * j + 2 * r).choose r * (n + r).choose (2 * j + 2 * r + 1) =
      n * (n + r).choose r * (n - 1).choose (2 * j + r) := by
  by_cases hlt : n ≤ 2 * j + r
  · rw [Nat.choose_eq_zero_of_lt (show n + r < 2 * j + 2 * r + 1 by omega),
      Nat.choose_eq_zero_of_lt (show n - 1 < 2 * j + r by omega)]
    ring
  · have hle : 2 * j + r ≤ n - 1 := by omega
    set D := r.factorial * (2 * j + r).factorial * (2 * j + 2 * r + 1).factorial *
        (n - 1 - (2 * j + r)).factorial * n.factorial
    have hpos : 0 < D := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have f1 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * j + 2 * r by omega)
    have f2 := Nat.choose_mul_factorial_mul_factorial (show 2 * j + 2 * r + 1 ≤ n + r by omega)
    have f3 := Nat.choose_mul_factorial_mul_factorial (show r ≤ n + r by omega)
    have f4 := Nat.choose_mul_factorial_mul_factorial hle
    have s1 : 2 * j + 2 * r - r = 2 * j + r := by omega
    have s2 : n + r - (2 * j + 2 * r + 1) = n - 1 - (2 * j + r) := by omega
    have s3 : n + r - r = n := by omega
    rw [s1] at f1; rw [s2] at f2; rw [s3] at f3
    have hfac1 : (2 * j + 2 * r + 1) * (2 * j + 2 * r).factorial = (2 * j + 2 * r + 1).factorial :=
      (Nat.factorial_succ (2 * j + 2 * r)).symm
    have hfac2 : n * (n - 1).factorial = n.factorial := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp [Nat.factorial_succ]
    calc (2 * j + 2 * r + 1) * (2 * j + 2 * r).choose r * (n + r).choose (2 * j + 2 * r + 1) * D
        = (2 * j + 2 * r + 1) * ((2 * j + 2 * r).choose r * r.factorial * (2 * j + r).factorial) *
          ((n + r).choose (2 * j + 2 * r + 1) * (2 * j + 2 * r + 1).factorial *
            (n - 1 - (2 * j + r)).factorial) * n.factorial := by dsimp [D]; ring
      _ = ((2 * j + 2 * r + 1) * (2 * j + 2 * r).factorial) * (n + r).factorial * n.factorial := by
          rw [f1, f2]
      _ = (2 * j + 2 * r + 1).factorial * (n + r).factorial * (n * (n - 1).factorial) := by
          rw [hfac1, ← hfac2]
      _ = n * ((n + r).choose r * r.factorial * n.factorial) *
          ((n - 1).choose (2 * j + r) * (2 * j + r).factorial * (n - 1 - (2 * j + r)).factorial) *
          (2 * j + 2 * r + 1).factorial := by
          rw [f3, f4]; ring
      _ = n * (n + r).choose r * (n - 1).choose (2 * j + r) * D := by dsimp [D]; ring

private lemma sum_alt_telescoping (f : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (f (k + 1) + f k) =
      f 0 - (-1 : ℤ) ^ n * f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_alt_linear_choose_sq_exact (n j : ℕ) (hn : 1 ≤ n) :
    ((2 * j).choose j : ℤ) *
      ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) *
        (k.choose (2 * j) : ℤ) ^ 2 =
    -(-1 : ℤ) ^ n * (n : ℤ) * ∑ r ∈ Finset.range (j + 1),
      ((2 * j + r).choose j : ℤ) * (j.choose r : ℤ) * ((n + r).choose r : ℤ) *
        ((n - 1).choose (2 * j + r) : ℤ) := by
  rw [Finset.mul_sum]
  have hexp : ∀ k ∈ Finset.range n,
      ((2 * j).choose j : ℤ) *
        ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) * (k.choose (2 * j) : ℤ) ^ 2) =
      ∑ r ∈ Finset.range (j + 1),
        ((2 * j + 2 * r + 1 : ℤ) * ((2 * j + 2 * r).choose r : ℤ) *
          ((2 * j + r).choose j : ℤ) * (j.choose r : ℤ)) *
        ((-1 : ℤ) ^ k * (((k + 1 + r).choose (2 * j + 2 * r + 1) : ℤ) +
          ((k + r).choose (2 * j + 2 * r + 1) : ℤ))) := by
    intro k _
    have hsq : (((2 * j).choose j * (k.choose (2 * j)) ^ 2 : ℕ) : ℤ) =
        ((∑ r ∈ Finset.range (j + 1),
          (2 * j + 2 * r).choose r * (2 * j + r).choose j * j.choose r *
            (k + r).choose (2 * j + 2 * r) : ℕ) : ℤ) := by
      exact_mod_cast choose_sq_mul_central_eq_sum j k
    push_cast at hsq
    calc ((2 * j).choose j : ℤ) *
            ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) * (k.choose (2 * j) : ℤ) ^ 2)
        = (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) *
            (((2 * j).choose j : ℤ) * (k.choose (2 * j) : ℤ) ^ 2) := by ring
      _ = (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) *
            ∑ r ∈ Finset.range (j + 1),
              ((2 * j + 2 * r).choose r : ℤ) * ((2 * j + r).choose j : ℤ) * (j.choose r : ℤ) *
                ((k + r).choose (2 * j + 2 * r) : ℤ) := by rw [hsq]
      _ = ∑ r ∈ Finset.range (j + 1),
            (-1 : ℤ) ^ k * (((2 * j + 2 * r).choose r : ℤ) * ((2 * j + r).choose j : ℤ) *
              (j.choose r : ℤ)) *
            ((2 * (k : ℤ) + 1 - 2 * (j : ℤ)) * ((k + r).choose (2 * j + 2 * r) : ℤ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro r _; ring
      _ = _ := by
          refine Finset.sum_congr rfl ?_
          intro r _
          rw [mul_choose_eq_choose_add_choose j r k, show k + 1 + r = k + r + 1 by omega]
          ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [← Finset.mul_sum, sum_alt_telescoping (fun k => ((k + r).choose (2 * j + 2 * r + 1) : ℤ)) n]
  have h0 : (0 + r).choose (2 * j + 2 * r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [h0, Nat.cast_zero]
  have hm : (((2 * j + 2 * r + 1) * (2 * j + 2 * r).choose r *
      (n + r).choose (2 * j + 2 * r + 1) : ℕ) : ℤ) =
      ((n * (n + r).choose r * (n - 1).choose (2 * j + r) : ℕ) : ℤ) := by
    exact_mod_cast choose_mul_succ_choose_eq_mul_choose_choose n j r hn
  push_cast at hm
  calc ((2 * (j : ℤ) + 2 * (r : ℤ) + 1) * ((2 * j + 2 * r).choose r : ℤ) *
          ((2 * j + r).choose j : ℤ) * (j.choose r : ℤ)) *
        (0 - (-1 : ℤ) ^ n * ((n + r).choose (2 * j + 2 * r + 1) : ℤ))
      = -(-1 : ℤ) ^ n *
          ((2 * (j : ℤ) + 2 * (r : ℤ) + 1) * ((2 * j + 2 * r).choose r : ℤ) *
            ((n + r).choose (2 * j + 2 * r + 1) : ℤ)) *
        (((2 * j + r).choose j : ℤ) * (j.choose r : ℤ)) := by ring
    _ = -(-1 : ℤ) ^ n *
          ((n : ℤ) * ((n + r).choose r : ℤ) * ((n - 1).choose (2 * j + r) : ℤ)) *
        (((2 * j + r).choose j : ℤ) * (j.choose r : ℤ)) := by rw [hm]
    _ = -(-1 : ℤ) ^ n * (n : ℤ) *
          (((2 * j + r).choose j : ℤ) * (j.choose r : ℤ) * ((n + r).choose r : ℤ) *
            ((n - 1).choose (2 * j + r) : ℤ)) := by ring

/-! ### Part 2: WZ recurrence for $(21j + 8)\binom{2j}{j}^2$ -/

private def B (m : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (m + 1), ((m + r).choose r) ^ 2

private def teleG (m k : ℕ) : ℕ :=
  if k = 0 then 0 else (12 * m + 8 * k) * ((m - 1 + k).choose (k - 1)) ^ 2

private lemma teleG_step (m k : ℕ) (hm : 1 ≤ m) :
    teleG m (k + 1) + 4 * m * ((m - 1 + k).choose k) ^ 2 =
      teleG m k + 8 * (2 * m + 1) * ((m + k).choose k) ^ 2 := by
  cases k with
  | zero =>
    simp [teleG]
    ring
  | succ k =>
    have hpos : 0 < (m + (k + 1)) ^ 2 := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    simp only [teleG, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : (m - 1 + (k + 1)) = m + k := by omega
    have h2 : (m - 1 + (k + 1 + 1)) = m + k + 1 := by omega
    rw [h1, h2]
    have hc1 : (m + k + 1) * (m + k).choose k = (m + k + 1).choose (k + 1) * (k + 1) := by
      have := mul_choose_succ (m + k) k; linarith
    have hc2 : (m + k + 1) * (m + k).choose (k + 1) = (m + k + 1).choose (k + 1) * m := by
      have hsym1 : (m + k + 1).choose (k + 1) = (m + k + 1).choose m :=
        Nat.choose_symm_of_eq_add (by omega)
      have hsym2 : (m + k).choose (k + 1) = (m + k).choose (m - 1) :=
        Nat.choose_symm_of_eq_add (by omega)
      rw [hsym1, hsym2]
      have hsucc := mul_choose_succ (m + k) (m - 1)
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1] at hsucc
      linarith
    have hmk : m + (k + 1) = m + k + 1 := by omega
    rw [hmk]
    have hsq1 : ((m + k).choose k * (m + k + 1)) ^ 2 =
        ((m + k + 1).choose (k + 1) * (k + 1)) ^ 2 := by rw [mul_comm, hc1]
    have hsq2 : ((m + k).choose (k + 1) * (m + k + 1)) ^ 2 =
        ((m + k + 1).choose (k + 1) * m) ^ 2 := by rw [mul_comm, hc2]
    calc ((12 * m + 8 * (k + 1 + 1)) * (m + k + 1).choose (k + 1) ^ 2 +
            4 * m * (m + k).choose (k + 1) ^ 2) * (m + k + 1) ^ 2
        = (12 * m + 8 * (k + 1 + 1)) * (m + k + 1).choose (k + 1) ^ 2 * (m + k + 1) ^ 2 +
            4 * m * ((m + k).choose (k + 1) * (m + k + 1)) ^ 2 := by ring
      _ = (12 * m + 8 * (k + 1 + 1)) * (m + k + 1).choose (k + 1) ^ 2 * (m + k + 1) ^ 2 +
            4 * m * ((m + k + 1).choose (k + 1) * m) ^ 2 := by rw [hsq2]
      _ = (12 * m + 8 * (k + 1)) * ((m + k + 1).choose (k + 1) * (k + 1)) ^ 2 +
            8 * (2 * m + 1) * (m + k + 1).choose (k + 1) ^ 2 * (m + k + 1) ^ 2 := by ring
      _ = (12 * m + 8 * (k + 1)) * ((m + k).choose k * (m + k + 1)) ^ 2 +
            8 * (2 * m + 1) * (m + k + 1).choose (k + 1) ^ 2 * (m + k + 1) ^ 2 := by rw [← hsq1]
      _ = ((12 * m + 8 * (k + 1)) * (m + k).choose k ^ 2 +
            8 * (2 * m + 1) * (m + k + 1).choose (k + 1) ^ 2) * (m + k + 1) ^ 2 := by ring

private lemma sum_teleG_step (m K : ℕ) (hm : 1 ≤ m) :
    teleG m K + 4 * m * ∑ k ∈ Finset.range K, ((m - 1 + k).choose k) ^ 2 =
      8 * (2 * m + 1) * ∑ k ∈ Finset.range K, ((m + k).choose k) ^ 2 := by
  induction K with
  | zero => simp [teleG]
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
    have hstep := teleG_step m K hm
    linarith

private lemma two_mul_choose_pred (m : ℕ) (hm : 1 ≤ m) :
    2 * (2 * m - 1).choose (m - 1) = (2 * m).choose m := by
  have h := mul_choose_succ (2 * m - 1) (m - 1)
  have h1 : 2 * m - 1 + 1 = 2 * m := by omega
  have h2 : m - 1 + 1 = m := by omega
  rw [h1, h2] at h
  have hpos : 0 < m := by omega
  apply Nat.eq_of_mul_eq_mul_right hpos
  linarith

private lemma B_rec (j : ℕ) (hj : 1 ≤ j) :
    8 * (2 * j + 1) * B j =
      4 * j * B (j - 1) + (21 * j + 8) * ((2 * j).choose j) ^ 2 := by
  have hrec := sum_teleG_step j j hj
  have hGjj : teleG j j = 5 * j * ((2 * j).choose j) ^ 2 := by
    have hjne : j ≠ 0 := by omega
    simp only [teleG, hjne, ↓reduceIte]
    have hsub : j - 1 + j = 2 * j - 1 := by omega
    rw [hsub]
    have h2c := two_mul_choose_pred j hj
    calc (12 * j + 8 * j) * (2 * j - 1).choose (j - 1) ^ 2
        = 5 * j * (2 * (2 * j - 1).choose (j - 1)) ^ 2 := by ring
      _ = 5 * j * (2 * j).choose j ^ 2 := by rw [h2c]
  have hBj : B j = (∑ r ∈ Finset.range j, ((j + r).choose r) ^ 2) + ((2 * j).choose j) ^ 2 := by
    unfold B
    rw [Finset.sum_range_succ, show j + j = 2 * j by omega]
  have hBjm1 : B (j - 1) = ∑ r ∈ Finset.range j, ((j - 1 + r).choose r) ^ 2 := by
    unfold B
    have h1 : j - 1 + 1 = j := by omega
    rw [h1]
  rw [hBj, mul_add, hBjm1]
  rw [hGjj] at hrec
  linarith

/-! ### Part 3: Exact telescoping for $(2j-1) T_2(n, j-1) + 8j T_2(n, j)$ -/

private def T2 (n j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2

private lemma choose_succ_right_int (n r : ℕ) :
    ((r + 1 : ℕ) : ℤ) * (n.choose (r + 1) : ℤ) = ((n : ℤ) - (r : ℤ)) * (n.choose r : ℤ) := by
  by_cases h : n < r
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < r + 1), Nat.choose_eq_zero_of_lt h]
    simp
  · have hle : r ≤ n := by omega
    have hnat : n.choose (r + 1) * (r + 1) = n.choose r * (n - r) := Nat.choose_succ_right_eq n r
    have hz : ((n.choose (r + 1) * (r + 1) : ℕ) : ℤ) = ((n.choose r * (n - r) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub hle] at hz ⊢
    linarith

private lemma T2_comb_step (n j : ℕ) (hj : 1 ≤ j) :
    (j : ℤ) * ((2 * (j : ℤ) - 1) * (n.choose (2 * j - 2) : ℤ) ^ 2 +
      8 * (j : ℤ) * (n.choose (2 * j) : ℤ) ^ 2) =
    (((n : ℤ) + 2 - 3 * (j : ℤ)) ^ 2 + (j : ℤ) * ((j : ℤ) - 1)) * ((n + 1).choose (2 * j - 1) : ℤ) ^ 2 +
    (((n : ℤ) + 1 - 3 * (j : ℤ)) ^ 2 + (j : ℤ) * ((j : ℤ) - 1)) * (n.choose (2 * j - 1) : ℤ) ^ 2 := by
  have hpascal : ((n + 1).choose (2 * j - 1) : ℤ) =
      (n.choose (2 * j - 2) : ℤ) + (n.choose (2 * j - 1) : ℤ) := by
    have h1 : 2 * j - 1 = (2 * j - 2) + 1 := by omega
    rw [h1, Nat.choose_succ_succ]
    push_cast
    ring
  have hrel1 : (2 * (j : ℤ) - 1) * (n.choose (2 * j - 1) : ℤ) =
      ((n : ℤ) - (2 * (j : ℤ) - 2)) * (n.choose (2 * j - 2) : ℤ) := by
    have h := choose_succ_right_int n (2 * j - 2)
    have h1 : (2 * j - 2) + 1 = 2 * j - 1 := by omega
    rw [h1] at h
    have h2 : ((2 * j - 2 : ℕ) : ℤ) = 2 * (j : ℤ) - 2 := by omega
    have h3 : ((2 * j - 1 : ℕ) : ℤ) = 2 * (j : ℤ) - 1 := by omega
    rw [h2, h3] at h
    exact h
  have hrel2 : 2 * (j : ℤ) * (n.choose (2 * j) : ℤ) =
      ((n : ℤ) - (2 * (j : ℤ) - 1)) * (n.choose (2 * j - 1) : ℤ) := by
    have h := choose_succ_right_int n (2 * j - 1)
    have h1 : (2 * j - 1) + 1 = 2 * j := by omega
    rw [h1] at h
    have h2 : ((2 * j - 1 : ℕ) : ℤ) = 2 * (j : ℤ) - 1 := by omega
    have h3 : ((2 * j : ℕ) : ℤ) = 2 * (j : ℤ) := by omega
    rw [h2, h3] at h
    exact h
  rw [hpascal]
  set c0 : ℤ := (n.choose (2 * j - 2) : ℤ)
  set c1 : ℤ := (n.choose (2 * j - 1) : ℤ)
  set c2 : ℤ := (n.choose (2 * j) : ℤ)
  have h8 : 8 * (j : ℤ) ^ 2 * c2 ^ 2 = 2 * (2 * (j : ℤ) * c2) ^ 2 := by ring
  have hgoal : (j : ℤ) * ((2 * (j : ℤ) - 1) * c0 ^ 2 + 8 * (j : ℤ) * c2 ^ 2) =
      (j : ℤ) * (2 * (j : ℤ) - 1) * c0 ^ 2 + 2 * (2 * (j : ℤ) * c2) ^ 2 := by ring
  rw [hgoal, hrel2]
  have hlin : (2 * (j : ℤ) - 1) * c1 - ((n : ℤ) - (2 * (j : ℤ) - 2)) * c0 = 0 := by linarith
  linear_combination (((n : ℤ) - 4 * (j : ℤ) + 2) * c0 + (2 * (n : ℤ) - 6 * (j : ℤ) + 3) * c1) * hlin

private lemma j_mul_T2_comb_eq (n j : ℕ) (hj : 1 ≤ j) :
    (j : ℤ) * ((2 * (j : ℤ) - 1) * T2 n (j - 1) + 8 * (j : ℤ) * T2 n j) =
      -(-1 : ℤ) ^ n * (((n : ℤ) + 1 - 3 * (j : ℤ)) ^ 2 + (j : ℤ) * ((j : ℤ) - 1)) *
        (n.choose (2 * j - 1) : ℤ) ^ 2 := by
  have h2j : 2 * (j - 1) = 2 * j - 2 := by omega
  induction n with
  | zero =>
    simp only [T2, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    rw [Nat.choose_eq_zero_of_lt (show 0 < 2 * j - 1 by omega)]
    simp
  | succ n ih =>
    unfold T2 at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h2j]
    rw [h2j] at ih
    have hstep := T2_comb_step n j hj
    have hpow : (-1 : ℤ) ^ (n + 1) = -(-1 : ℤ) ^ n := by rw [pow_succ]; ring
    rw [hpow]
    push_cast
    linear_combination ih + (-1 : ℤ) ^ n * hstep

private lemma dvd_T2_comb (n j : ℕ) (hn : 1 ≤ n) (hj : 1 ≤ j) :
    (n : ℤ) ∣ ((2 * (j : ℤ) - 1) * T2 n (j - 1) + 8 * (j : ℤ) * T2 n j) := by
  have hmain := j_mul_T2_comb_eq n j hj
  have h1 : (2 * (j : ℤ) - 1) * (n.choose (2 * j - 1) : ℤ) =
      (n : ℤ) * ((n - 1).choose (2 * j - 2) : ℤ) := by
    have hnat := mul_choose_succ (n - 1) (2 * j - 2)
    have hn1 : n - 1 + 1 = n := by omega
    have hj1 : 2 * j - 2 + 1 = 2 * j - 1 := by omega
    rw [hn1, hj1] at hnat
    have hz : (((2 * j - 1) * n.choose (2 * j - 1) : ℕ) : ℤ) =
        ((n * (n - 1).choose (2 * j - 2) : ℕ) : ℤ) := by exact_mod_cast hnat
    have hjz : ((2 * j - 1 : ℕ) : ℤ) = 2 * (j : ℤ) - 1 := by omega
    push_cast at hz
    rw [hjz] at hz
    exact hz
  have h2 : 2 * (j : ℤ) * (n.choose (2 * j) : ℤ) =
      (n : ℤ) * ((n - 1).choose (2 * j - 1) : ℤ) := by
    have hnat := mul_choose_succ (n - 1) (2 * j - 1)
    have hn1 : n - 1 + 1 = n := by omega
    have hj1 : 2 * j - 1 + 1 = 2 * j := by omega
    rw [hn1, hj1] at hnat
    have hz : (((2 * j) * n.choose (2 * j) : ℕ) : ℤ) =
        ((n * (n - 1).choose (2 * j - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hz
    exact hz
  have h3 : 2 * (j : ℤ) * (n.choose (2 * j) : ℤ) =
      ((n : ℤ) - (2 * (j : ℤ) - 1)) * (n.choose (2 * j - 1) : ℤ) := by
    have h := choose_succ_right_int n (2 * j - 1)
    have hj1 : (2 * j - 1) + 1 = 2 * j := by omega
    rw [hj1] at h
    have hjz : ((2 * j - 1 : ℕ) : ℤ) = 2 * (j : ℤ) - 1 := by omega
    have h2jz : ((2 * j : ℕ) : ℤ) = 2 * (j : ℤ) := by omega
    rw [hjz, h2jz] at h
    exact h
  have hpascal : (n.choose (2 * j - 1) : ℤ) =
      ((n - 1).choose (2 * j - 2) : ℤ) + ((n - 1).choose (2 * j - 1) : ℤ) := by
    have hn1 : n = (n - 1) + 1 := by omega
    have hj1 : 2 * j - 1 = (2 * j - 2).succ := by omega
    conv_lhs => rw [hn1, hj1]
    rw [Nat.choose_succ_succ, ← hj1]
    push_cast
    ring
  set A : ℤ := (n.choose (2 * j - 1) : ℤ)
  set C : ℤ := (n.choose (2 * j) : ℤ)
  set P : ℤ := ((n - 1).choose (2 * j - 2) : ℤ)
  set Q : ℤ := ((n - 1).choose (2 * j - 1) : ℤ)
  have hfactor :
      (((n : ℤ) + 1 - 3 * (j : ℤ)) ^ 2 + (j : ℤ) * ((j : ℤ) - 1)) * A ^ 2 =
      (j : ℤ) * (n : ℤ) *
        (A * (2 * C - 4 * A + 5 * P + 2 * Q) - 2 * C * P) := by
    have hstep1 :
        (((n : ℤ) + 1 - 3 * (j : ℤ)) ^ 2 + (j : ℤ) * ((j : ℤ) - 1)) * A ^ 2 =
        (n : ℤ) * A * (((n : ℤ) - 6 * (j : ℤ) + 2) * A + (5 * (j : ℤ) - 1) * P) := by
      linear_combination (5 * (j : ℤ) - 1) * A * h1
    have hstep2 :
        ((n : ℤ) - 6 * (j : ℤ) + 2) * A + (5 * (j : ℤ) - 1) * P =
        (j : ℤ) * (2 * C - 4 * A + 5 * P) + Q := by
      linear_combination -h3 + hpascal
    have hstep3 : (n : ℤ) * (A * Q) = 2 * (j : ℤ) * (C * A) := by
      linear_combination -A * h2
    have hstep4 : 2 * (C * A) = (n : ℤ) * (2 * A * Q - 2 * C * P) := by
      linear_combination 2 * A * h2 - 2 * C * h1
    rw [hstep1, hstep2]
    linear_combination hstep3 + (j : ℤ) * hstep4
  have hjne : (j : ℤ) ≠ 0 := by omega
  have heq : (2 * (j : ℤ) - 1) * T2 n (j - 1) + 8 * (j : ℤ) * T2 n j =
      (n : ℤ) * (-(-1 : ℤ) ^ n * (A * (2 * C - 4 * A + 5 * P + 2 * Q) - 2 * C * P)) := by
    apply mul_left_cancel₀ hjne
    linear_combination hmain - (-1 : ℤ) ^ n * hfactor
  exact ⟨-(-1 : ℤ) ^ n * (A * (2 * C - 4 * A + 5 * P + 2 * Q) - 2 * C * P), heq⟩

/-! ### Part 4: Summation by parts for $S_2(n)$ -/

private lemma S2_sum_by_parts (n M : ℕ) :
    ∑ j ∈ Finset.range (M + 1),
      2 * (21 * (j : ℤ) + 8) * (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * T2 n j =
    16 * (2 * (M : ℤ) + 1) * (-16 : ℤ) ^ M * (B M : ℤ) * T2 n M +
    ∑ j ∈ Finset.range M,
      16 * (-16 : ℤ) ^ j * (B j : ℤ) *
        ((2 * ((j + 1 : ℕ) : ℤ) - 1) * T2 n j + 8 * ((j + 1 : ℕ) : ℤ) * T2 n (j + 1)) := by
  induction M with
  | zero =>
    simp [B]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hB : (8 * (2 * (M + 1) + 1) * B (M + 1) : ℤ) =
        4 * ((M + 1 : ℕ) : ℤ) * (B M : ℤ) +
          (21 * ((M + 1 : ℕ) : ℤ) + 8) * ((2 * (M + 1)).choose (M + 1) : ℤ) ^ 2 := by
      exact_mod_cast B_rec (M + 1) (by omega)
    have hpow : (-16 : ℤ) ^ (M + 1) = (-16 : ℤ) * (-16 : ℤ) ^ M := by rw [pow_succ]; ring
    rw [hpow]
    push_cast at hB ⊢
    linear_combination -2 * (-16 : ℤ) ^ (M + 1) * T2 n (M + 1) * hB

private lemma dvd_S2_boundary (n : ℕ) (hn : 1 ≤ n) :
    let M := (n - 1) / 2
    (n : ℤ) ∣ (16 * (2 * (M : ℤ) + 1) * (-16 : ℤ) ^ M * (B M : ℤ) * T2 n M) := by
  intro M
  by_cases hodd : n % 2 = 1
  · have h2M : 2 * M + 1 = n := by omega
    have h2Mz : (2 * (M : ℤ) + 1) = (n : ℤ) := by exact_mod_cast h2M
    rw [h2Mz]
    exact ⟨16 * (-16 : ℤ) ^ M * (B M : ℤ) * T2 n M, by ring⟩
  · have h2M : n = 2 * M + 2 := by omega
    have hT2 : T2 n M = -2 * (M : ℤ) * (n : ℤ) := by
      unfold T2
      rw [h2M, Finset.sum_range_succ, Finset.sum_range_succ]
      have hzero : ∑ k ∈ Finset.range (2 * M), (-1 : ℤ) ^ k * (k.choose (2 * M) : ℤ) ^ 2 = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
        simp
      rw [hzero, zero_add]
      have hpow1 : (-1 : ℤ) ^ (2 * M) = 1 := by
        rw [pow_mul]
        norm_num
      have hpow2 : (-1 : ℤ) ^ (2 * M + 1) = -1 := by
        rw [pow_succ, hpow1]
        norm_num
      have hc1 : (2 * M).choose (2 * M) = 1 := Nat.choose_self (2 * M)
      have hc2 : (2 * M + 1).choose (2 * M) = 2 * M + 1 := by
        rw [Nat.choose_symm_of_eq_add (show 2 * M + 1 = 2 * M + 1 by rfl), Nat.choose_one_right]
      rw [hpow1, hpow2, hc1, hc2]
      push_cast
      ring
    rw [hT2]
    exact ⟨16 * (2 * (M : ℤ) + 1) * (-16 : ℤ) ^ M * (B M : ℤ) * (-2 * (M : ℤ)), by ring⟩

/-! ### Part 5: Putting $S_1(n)$ and $S_2(n)$ together -/

/-- Main theorem: for all $n \ge 1$,
$n \mid \sum_{k=0}^{n-1} (42k + 37)(-1)^k \sum_{j=0}^k \binom{k}{j}^2 \binom{k-j}{j}^2 (-16)^j$. -/
theorem sum_42k_add_37_alt_a_dvd (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) ∣ ∑ k ∈ Finset.range n,
      ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k *
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) := by
  set M := (n - 1) / 2
  have hrewrite :
      ∑ k ∈ Finset.range n,
        ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) =
      ∑ j ∈ Finset.range (M + 1),
        ∑ k ∈ Finset.range n,
          (42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k *
            ((k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [Finset.mul_sum]
    have hinner_eq :
        ∑ j ∈ Finset.range (k + 1),
          (42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k *
            ((k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) =
        ∑ j ∈ Finset.range (k + 1),
          (42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k *
            ((k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      have hc : ((k.choose j * (k - j).choose j : ℕ) : ℤ) =
          ((k.choose (2 * j) * (2 * j).choose j : ℕ) : ℤ) := by
        exact_mod_cast choose_mul_choose_sub k j
      push_cast at hc
      have hcsq : ((k.choose j : ℤ) * ((k - j).choose j : ℤ)) ^ 2 =
          ((k.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ)) ^ 2 := by rw [hc]
      linear_combination (42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * (-16 : ℤ) ^ j * hcsq
    rw [hinner_eq]
    by_cases hkm : k ≤ M
    · refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro j _ hj
      simp only [Finset.mem_range] at hj
      have hlt : k < 2 * j := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    · symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro j _ hj
      simp only [Finset.mem_range] at hj
      have hlt : k < 2 * j := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
  rw [hrewrite]
  have hsplit :
      ∑ j ∈ Finset.range (M + 1),
        ∑ k ∈ Finset.range n,
          (42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k *
            ((k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) =
      (∑ j ∈ Finset.range (M + 1),
        21 * (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) *
          (((2 * j).choose j : ℤ) *
            ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) *
              (k.choose (2 * j) : ℤ) ^ 2)) +
      (∑ j ∈ Finset.range (M + 1),
        2 * (21 * (j : ℤ) + 8) * (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * T2 n j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    unfold T2
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  rw [hsplit]
  apply dvd_add
  · apply Finset.dvd_sum
    intro j _
    rw [sum_alt_linear_choose_sq_exact n j hn]
    exact ⟨21 * (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) * (-(-1 : ℤ) ^ n) *
      ∑ r ∈ Finset.range (j + 1),
        ((2 * j + r).choose j : ℤ) * (j.choose r : ℤ) * ((n + r).choose r : ℤ) *
          ((n - 1).choose (2 * j + r) : ℤ), by ring⟩
  · rw [S2_sum_by_parts n M]
    apply dvd_add
    · exact dvd_S2_boundary n hn
    · apply Finset.dvd_sum
      intro j _
      have hd := dvd_T2_comb n (j + 1) hn (by omega)
      have hsub : j + 1 - 1 = j := by omega
      rw [hsub] at hd
      exact dvd_mul_of_dvd_right hd _

end Oeis179537Conj3
