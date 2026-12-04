module

public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.PSeries

public section

open MeasureTheory Set Filter
open scoped Interval Topology

theorem norm_fourierCoeffOn_le_integral {a b : ℝ} (hab : a < b) (input : ℝ → ℂ) (index : ℤ) :
    ‖fourierCoeffOn hab input index‖ ≤ (b - a)⁻¹ * ∫ x in a..b, ‖input x‖ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [fourierCoeffOn_eq_integral, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hba.le),
    one_div]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hba.le)
  calc
    ‖∫ x in a..b, fourier (-index) (x : AddCircle (b - a)) • input x‖
        ≤ ∫ x in a..b, ‖fourier (-index) (x : AddCircle (b - a)) • input x‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab.le
    _ = ∫ x in a..b, ‖input x‖ := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]

theorem norm_fourierCoeffOn_le_of_norm_le {a b bound : ℝ} (hab : a < b) {input : ℝ → ℂ}
    (hnorm : ∀ x ∈ Set.Ioc a b, ‖input x‖ ≤ bound) (index : ℤ) :
    ‖fourierCoeffOn hab input index‖ ≤ bound := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [fourierCoeffOn_eq_integral, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hba.le),
    one_div]
  have hint : ‖∫ x in a..b, fourier (-index) (x : AddCircle (b - a)) • input x‖ ≤
      bound * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [Set.uIoc_of_le hab.le] at hx
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact hnorm x hx
  calc
    (b - a)⁻¹ * ‖∫ x in a..b, fourier (-index) (x : AddCircle (b - a)) • input x‖
        ≤ (b - a)⁻¹ * (bound * |b - a|) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hba.le)
    _ = bound := by
          rw [abs_of_pos hba, mul_left_comm, inv_mul_cancel₀ hba.ne', mul_one]

theorem fourierCoeffOn_eq_mul_of_hasDerivAt {a b : ℝ} (hab : a < b) {input derivative : ℝ → ℂ}
    (hinput : ∀ x ∈ Set.Icc a b, HasDerivAt input (derivative x) x)
    (hderivative : IntervalIntegrable derivative volume a b)
    (hperiodic : input a = input b) {index : ℤ} (hindex : index ≠ 0) :
    fourierCoeffOn hab input index =
      ((b - a : ℂ) / (2 * Real.pi * Complex.I * index)) * fourierCoeffOn hab derivative index := by
  have hderiv : ∀ x ∈ [[a, b]], HasDerivAt input (derivative x) x := by
    simpa only [Set.uIcc_of_le hab.le] using hinput
  rw [fourierCoeffOn_of_hasDerivAt hab hindex hderiv hderivative, hperiodic, sub_self, mul_zero,
    zero_sub]
  ring

theorem fourierCoeffOn_eq_sq_mul_of_hasDerivAt {a b : ℝ} (hab : a < b)
    {input derivative secondDerivative : ℝ → ℂ}
    (hinput : ∀ x ∈ Set.Icc a b, HasDerivAt input (derivative x) x)
    (hderivative : ∀ x ∈ Set.Icc a b, HasDerivAt derivative (secondDerivative x) x)
    (hsecond : IntervalIntegrable secondDerivative volume a b)
    (hperiodic : input a = input b) (hperiodic' : derivative a = derivative b)
    {index : ℤ} (hindex : index ≠ 0) :
    fourierCoeffOn hab input index =
      ((b - a : ℂ) / (2 * Real.pi * Complex.I * index)) ^ 2 *
        fourierCoeffOn hab secondDerivative index := by
  have hcont : ContinuousOn derivative (Set.Icc a b) :=
    fun x hx ↦ (hderivative x hx).continuousAt.continuousWithinAt
  have hderiv_int : IntervalIntegrable derivative volume a b := by
    rw [← Set.uIcc_of_le hab.le] at hcont
    exact hcont.intervalIntegrable
  rw [fourierCoeffOn_eq_mul_of_hasDerivAt hab hinput hderiv_int hperiodic hindex,
    fourierCoeffOn_eq_mul_of_hasDerivAt hab hderivative hsecond hperiodic' hindex]
  ring

private lemma norm_sq_period_div_two_pi_I_mul {a b : ℝ} (hab : a < b) (index : ℤ) :
    ‖((b - a : ℂ) / (2 * Real.pi * Complex.I * index)) ^ 2‖ =
      (b - a) ^ 2 / (4 * Real.pi ^ 2 * (index : ℝ) ^ 2) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [norm_pow, norm_div]
  have hnum : ‖(b - a : ℂ)‖ = b - a := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hba.le]
  have hden : ‖(2 * Real.pi * Complex.I * index : ℂ)‖ = 2 * Real.pi * |(index : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
  rw [hnum, hden, div_pow, mul_pow, mul_pow, sq_abs]
  ring

theorem norm_fourierCoeffOn_le_of_hasDerivAt_of_ne_zero_integral {a b : ℝ} (hab : a < b)
    {input derivative secondDerivative : ℝ → ℂ}
    (hinput : ∀ x ∈ Set.Icc a b, HasDerivAt input (derivative x) x)
    (hderivative : ∀ x ∈ Set.Icc a b, HasDerivAt derivative (secondDerivative x) x)
    (hsecond : IntervalIntegrable secondDerivative volume a b)
    (hperiodic : input a = input b) (hperiodic' : derivative a = derivative b)
    {index : ℤ} (hindex : index ≠ 0) :
    ‖fourierCoeffOn hab input index‖ ≤
      ((b - a) / (4 * Real.pi ^ 2 * (index : ℝ) ^ 2)) * ∫ x in a..b, ‖secondDerivative x‖ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [fourierCoeffOn_eq_sq_mul_of_hasDerivAt hab hinput hderivative hsecond hperiodic hperiodic'
    hindex, norm_mul, norm_sq_period_div_two_pi_I_mul hab index]
  calc
    (b - a) ^ 2 / (4 * Real.pi ^ 2 * (index : ℝ) ^ 2) *
        ‖fourierCoeffOn hab secondDerivative index‖
        ≤ (b - a) ^ 2 / (4 * Real.pi ^ 2 * (index : ℝ) ^ 2) *
            ((b - a)⁻¹ * ∫ x in a..b, ‖secondDerivative x‖) :=
          mul_le_mul_of_nonneg_left
            (norm_fourierCoeffOn_le_integral hab secondDerivative index) (by positivity)
    _ = ((b - a) / (4 * Real.pi ^ 2 * (index : ℝ) ^ 2)) * ∫ x in a..b, ‖secondDerivative x‖ := by
          field_simp [hba.ne']

theorem norm_fourierCoeffOn_le_of_hasDerivAt_of_ne_zero {a b bound : ℝ} (hab : a < b)
    {input derivative secondDerivative : ℝ → ℂ}
    (hinput : ∀ x ∈ Set.Icc a b, HasDerivAt input (derivative x) x)
    (hderivative : ∀ x ∈ Set.Icc a b, HasDerivAt derivative (secondDerivative x) x)
    (hsecond : IntervalIntegrable secondDerivative volume a b)
    (hperiodic : input a = input b) (hperiodic' : derivative a = derivative b)
    (hnorm'' : ∀ x ∈ Set.Ioc a b, ‖secondDerivative x‖ ≤ bound)
    {index : ℤ} (hindex : index ≠ 0) :
    ‖fourierCoeffOn hab input index‖ ≤
      ((b - a) ^ 2 / (4 * Real.pi ^ 2 * (index : ℝ) ^ 2)) * bound := by
  rw [fourierCoeffOn_eq_sq_mul_of_hasDerivAt hab hinput hderivative hsecond hperiodic hperiodic'
    hindex, norm_mul, norm_sq_period_div_two_pi_I_mul hab index]
  exact mul_le_mul_of_nonneg_left (norm_fourierCoeffOn_le_of_norm_le hab hnorm'' index)
    (by positivity)

theorem norm_fourierCoeffOn_le_of_hasDerivAt {a b bound : ℝ} (hab : a < b)
    {input derivative secondDerivative : ℝ → ℂ}
    (hinput : ∀ x ∈ Set.Icc a b, HasDerivAt input (derivative x) x)
    (hderivative : ∀ x ∈ Set.Icc a b, HasDerivAt derivative (secondDerivative x) x)
    (hsecond : IntervalIntegrable secondDerivative volume a b)
    (hperiodic : input a = input b) (hperiodic' : derivative a = derivative b)
    (hnorm : ∀ x ∈ Set.Icc a b, ‖input x‖ ≤ bound)
    (hnorm'' : ∀ x ∈ Set.Icc a b, ‖secondDerivative x‖ ≤ bound) (index : ℤ) :
    ‖fourierCoeffOn hab input index‖ ≤
      (4 * (1 + (b - a) ^ 2) * bound) / (1 + |(index : ℝ)|) ^ 2 := by
  have hbound : 0 ≤ bound := (norm_nonneg (input a)).trans (hnorm a (Set.left_mem_Icc.mpr hab.le))
  by_cases hindex : index = 0
  · subst hindex
    calc
      ‖fourierCoeffOn hab input 0‖ ≤ bound :=
        norm_fourierCoeffOn_le_of_norm_le hab (fun x hx ↦ hnorm x (Set.Ioc_subset_Icc_self hx)) 0
      _ ≤ (4 * (1 + (b - a) ^ 2) * bound) / (1 + |((0 : ℤ) : ℝ)|) ^ 2 := by
        simp only [Int.cast_zero, abs_zero, add_zero, one_pow, div_one]
        nlinarith [sq_nonneg (b - a)]
  · have hsharp := norm_fourierCoeffOn_le_of_hasDerivAt_of_ne_zero hab hinput hderivative hsecond
      hperiodic hperiodic' (fun x hx ↦ hnorm'' x (Set.Ioc_subset_Icc_self hx)) hindex
    have habs : (1 : ℝ) ≤ |(index : ℝ)| := by
      exact_mod_cast Int.one_le_abs hindex
    have hsq_idx : (1 + |(index : ℝ)|) ^ 2 ≤ 4 * (index : ℝ) ^ 2 := by
      nlinarith [sq_abs (index : ℝ)]
    have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by
      nlinarith [Real.two_le_pi]
    have hrhs : ((b - a) ^ 2 / (4 * Real.pi ^ 2 * (index : ℝ) ^ 2)) * bound ≤
        (4 * (1 + (b - a) ^ 2) * bound) / (1 + |(index : ℝ)|) ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        (b - a) ^ 2 * bound * (1 + |(index : ℝ)|) ^ 2
            ≤ (1 + (b - a) ^ 2) * bound * (4 * (index : ℝ) ^ 2) := by
              gcongr
              linarith
        _ = 4 * (1 + (b - a) ^ 2) * bound * ((index : ℝ) ^ 2 * 1) := by ring
        _ ≤ 4 * (1 + (b - a) ^ 2) * bound * ((index : ℝ) ^ 2 * (4 * Real.pi ^ 2)) := by
              gcongr
        _ = 4 * (1 + (b - a) ^ 2) * bound * (4 * Real.pi ^ 2 * (index : ℝ) ^ 2) := by ring
    exact hsharp.trans hrhs

private lemma summable_one_div_one_add_nat_sq :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (1 + (n : ℝ)) ^ 2) := by
  have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (_root_.summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine hbase.congr fun n ↦ ?_
  simp [add_comm]

theorem summable_one_div_one_add_abs_sq :
    Summable (fun index : ℤ ↦ (1 : ℝ) / (1 + |(index : ℝ)|) ^ 2) := by
  refine Summable.of_nat_of_neg ?_ ?_
  · refine summable_one_div_one_add_nat_sq.congr fun n ↦ ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
  · refine summable_one_div_one_add_nat_sq.congr fun n ↦ ?_
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]

private lemma hasSum_one_div_succ_mul_add_two :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum (n : ℕ) :
        (∑ i ∈ Finset.range n, ((1 : ℝ) / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2))) =
          (1 : ℝ) - 1 / ((n : ℝ) + 1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    simp_rw [hsum]
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

private lemma tsum_one_div_one_add_nat_succ_sq_le :
    (∑' n : ℕ, (1 : ℝ) / (1 + ((n : ℝ) + 1)) ^ 2) ≤ 1 := by
  have hpos_succ : Summable (fun n : ℕ ↦ (1 : ℝ) / (1 + ((n : ℝ) + 1)) ^ 2) :=
    ((_root_.summable_nat_add_iff 1).mpr summable_one_div_one_add_nat_sq).congr fun n ↦ by
      simp only [Nat.cast_add, Nat.cast_one]
  refine (hpos_succ.tsum_le_tsum (fun n ↦ ?_) hasSum_one_div_succ_mul_add_two.summable).trans_eq
    hasSum_one_div_succ_mul_add_two.tsum_eq
  have hle : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ (1 + ((n : ℝ) + 1)) ^ 2 := by nlinarith
  calc
    (1 : ℝ) / (1 + ((n : ℝ) + 1)) ^ 2
        ≤ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) hle
    _ = 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
          field_simp
          ring

theorem tsum_one_div_one_add_abs_sq_le :
    (∑' index : ℤ, (1 : ℝ) / (1 + |(index : ℝ)|) ^ 2) ≤ 3 := by
  let f : ℤ → ℝ := fun index ↦ (1 : ℝ) / (1 + |(index : ℝ)|) ^ 2
  have hnat_abs (n : ℕ) : |((n : ℤ) : ℝ)| = (n : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
  have hneg_abs (n : ℕ) : |((-(n + 1 : ℤ) : ℤ) : ℝ)| = (n : ℝ) + 1 := by
    have hnonneg : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_neg, abs_of_nonneg hnonneg]
  have hpos : Summable (fun n : ℕ ↦ f n) :=
    summable_one_div_one_add_nat_sq.congr fun n ↦ by simp only [f, hnat_abs]
  have hpos_succ : Summable (fun n : ℕ ↦ (1 : ℝ) / (1 + ((n : ℝ) + 1)) ^ 2) :=
    ((_root_.summable_nat_add_iff 1).mpr summable_one_div_one_add_nat_sq).congr fun n ↦ by
      simp only [Nat.cast_add, Nat.cast_one]
  have hneg : Summable (fun n : ℕ ↦ f (-(n + 1))) :=
    hpos_succ.congr fun n ↦ by simp only [f, hneg_abs]
  have hpos_eq : (∑' n : ℕ, f n) = 1 + ∑' n : ℕ, (1 : ℝ) / (1 + ((n : ℝ) + 1)) ^ 2 := by
    have h0 : (∑' n : ℕ, f n) = ∑' n : ℕ, (1 : ℝ) / (1 + (n : ℝ)) ^ 2 :=
      tsum_congr fun n ↦ by simp only [f, hnat_abs]
    rw [h0, summable_one_div_one_add_nat_sq.tsum_eq_zero_add]
    have hz : (1 : ℝ) / (1 + ((0 : ℕ) : ℝ)) ^ 2 = 1 := by norm_num
    rw [hz]
    refine congrArg (1 + ·) (tsum_congr fun n ↦ ?_)
    simp only [Nat.cast_add, Nat.cast_one]
  have hneg_eq : (∑' n : ℕ, f (-(n + 1))) = ∑' n : ℕ, (1 : ℝ) / (1 + ((n : ℝ) + 1)) ^ 2 :=
    tsum_congr fun n ↦ by simp only [f, hneg_abs]
  change (∑' index : ℤ, f index) ≤ 3
  rw [tsum_of_nat_of_neg_add_one hpos hneg, hpos_eq, hneg_eq]
  calc
    (1 + ∑' n : ℕ, (1 : ℝ) / (1 + ((n : ℝ) + 1)) ^ 2) +
        ∑' n : ℕ, (1 : ℝ) / (1 + ((n : ℝ) + 1)) ^ 2
        ≤ (1 + 1) + 1 := by
          gcongr <;> exact tsum_one_div_one_add_nat_succ_sq_le
    _ = 3 := by norm_num

theorem summable_norm_fourierCoeffOn_of_hasDerivAt {a b : ℝ} (hab : a < b)
    {input derivative secondDerivative : ℝ → ℂ}
    (hinput : ∀ x ∈ Set.Icc a b, HasDerivAt input (derivative x) x)
    (hderivative : ∀ x ∈ Set.Icc a b, HasDerivAt derivative (secondDerivative x) x)
    (hsecond : IntervalIntegrable secondDerivative volume a b)
    (hperiodic : input a = input b) (hperiodic' : derivative a = derivative b) :
    Summable (fun index : ℤ ↦ ‖fourierCoeffOn hab input index‖) := by
  let coeff : ℝ := ((b - a) / (4 * Real.pi ^ 2)) * ∫ x in a..b, ‖secondDerivative x‖
  have hnat_succ : Summable (fun n : ℕ ↦ coeff / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using
      ((_root_.summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left coeff
  have hpos : Summable (fun n : ℕ ↦ ‖fourierCoeffOn hab input n‖) := by
    rw [← _root_.summable_nat_add_iff 1]
    refine hnat_succ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    refine (norm_fourierCoeffOn_le_of_hasDerivAt_of_ne_zero_integral hab hinput hderivative hsecond
      hperiodic hperiodic' hne).trans_eq ?_
    simp only [coeff, Int.cast_natCast]
    field_simp
  have hneg : Summable (fun n : ℕ ↦ ‖fourierCoeffOn hab input (-((n : ℤ) + 1))‖) := by
    refine hnat_succ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hne : -((n : ℤ) + 1) ≠ 0 := by omega
    refine (norm_fourierCoeffOn_le_of_hasDerivAt_of_ne_zero_integral hab hinput hderivative hsecond
      hperiodic hperiodic' hne).trans_eq ?_
    simp only [coeff, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add,
      Nat.cast_one]
    field_simp
  exact Summable.of_nat_of_neg_add_one hpos hneg

theorem summable_fourierCoeffOn_of_hasDerivAt {a b : ℝ} (hab : a < b)
    {input derivative secondDerivative : ℝ → ℂ}
    (hinput : ∀ x ∈ Set.Icc a b, HasDerivAt input (derivative x) x)
    (hderivative : ∀ x ∈ Set.Icc a b, HasDerivAt derivative (secondDerivative x) x)
    (hsecond : IntervalIntegrable secondDerivative volume a b)
    (hperiodic : input a = input b) (hperiodic' : derivative a = derivative b) :
    Summable (fourierCoeffOn hab input) :=
  (summable_norm_fourierCoeffOn_of_hasDerivAt hab hinput hderivative hsecond hperiodic
    hperiodic').of_norm

theorem tsum_norm_fourierCoeffOn_le_of_hasDerivAt {a b bound : ℝ} (hab : a < b)
    {input derivative secondDerivative : ℝ → ℂ}
    (hinput : ∀ x ∈ Set.Icc a b, HasDerivAt input (derivative x) x)
    (hderivative : ∀ x ∈ Set.Icc a b, HasDerivAt derivative (secondDerivative x) x)
    (hsecond : IntervalIntegrable secondDerivative volume a b)
    (hperiodic : input a = input b) (hperiodic' : derivative a = derivative b)
    (hnorm : ∀ x ∈ Set.Icc a b, ‖input x‖ ≤ bound)
    (hnorm'' : ∀ x ∈ Set.Icc a b, ‖secondDerivative x‖ ≤ bound) :
    (∑' index : ℤ, ‖fourierCoeffOn hab input index‖) ≤ 12 * (1 + (b - a) ^ 2) * bound := by
  have hbound : 0 ≤ bound := (norm_nonneg (input a)).trans (hnorm a (Set.left_mem_Icc.mpr hab.le))
  have hsum_lhs := summable_norm_fourierCoeffOn_of_hasDerivAt hab hinput hderivative hsecond
    hperiodic hperiodic'
  have hsum_rhs : Summable (fun index : ℤ ↦
      (4 * (1 + (b - a) ^ 2) * bound) * ((1 : ℝ) / (1 + |(index : ℝ)|) ^ 2)) :=
    summable_one_div_one_add_abs_sq.mul_left _
  calc
    (∑' index : ℤ, ‖fourierCoeffOn hab input index‖)
        ≤ ∑' index : ℤ, (4 * (1 + (b - a) ^ 2) * bound) * ((1 : ℝ) / (1 + |(index : ℝ)|) ^ 2) :=
          hsum_lhs.tsum_le_tsum (fun index ↦ by
            simpa only [mul_one_div] using norm_fourierCoeffOn_le_of_hasDerivAt hab hinput
              hderivative hsecond hperiodic hperiodic' hnorm hnorm'' index) hsum_rhs
    _ = (4 * (1 + (b - a) ^ 2) * bound) * ∑' index : ℤ, (1 : ℝ) / (1 + |(index : ℝ)|) ^ 2 :=
          tsum_mul_left
    _ ≤ (4 * (1 + (b - a) ^ 2) * bound) * 3 :=
          mul_le_mul_of_nonneg_left tsum_one_div_one_add_abs_sq_le (by positivity)
    _ = 12 * (1 + (b - a) ^ 2) * bound := by ring
