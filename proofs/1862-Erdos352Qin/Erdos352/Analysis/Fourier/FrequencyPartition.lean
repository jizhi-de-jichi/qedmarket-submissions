/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Set

namespace Erdos352

@[expose] noncomputable def unitTranslateBump (value : ℝ) : ℝ :=
  Real.smoothTransition (value + 1) - Real.smoothTransition value

theorem unitTranslateBump_nonneg (value : ℝ) : 0 ≤ unitTranslateBump value :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

theorem unitTranslateBump_le_one (value : ℝ) : unitTranslateBump value ≤ 1 := by
  have hle : Real.smoothTransition (value + 1) ≤ 1 := Real.smoothTransition.le_one _
  have hnonneg : 0 ≤ Real.smoothTransition value := Real.smoothTransition.nonneg _
  dsimp only [unitTranslateBump]
  linarith

theorem contDiff_unitTranslateBump {order : ℕ∞} : ContDiff ℝ order unitTranslateBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

theorem continuous_unitTranslateBump : Continuous unitTranslateBump :=
  (contDiff_unitTranslateBump (order := 0)).continuous

theorem unitTranslateBump_eq_zero_of_le_neg_one {value : ℝ} (hvalue : value ≤ -1) :
    unitTranslateBump value = 0 := by
  have hleft : value + 1 ≤ 0 := by linarith
  have hright : value ≤ 0 := by linarith
  simp only [unitTranslateBump, Real.smoothTransition.zero_of_nonpos hleft,
    Real.smoothTransition.zero_of_nonpos hright, sub_zero]

theorem unitTranslateBump_eq_zero_of_one_le {value : ℝ} (hvalue : 1 ≤ value) :
    unitTranslateBump value = 0 := by
  have hleft : 1 ≤ value + 1 := by linarith
  simp only [unitTranslateBump, Real.smoothTransition.one_of_one_le hleft,
    Real.smoothTransition.one_of_one_le hvalue, sub_self]

theorem support_unitTranslateBump_subset_Ioo :
    Function.support unitTranslateBump ⊆ Ioo (-1) 1 := by
  intro value hvalue
  refine ⟨lt_of_not_ge fun hle ↦ hvalue (unitTranslateBump_eq_zero_of_le_neg_one hle),
    lt_of_not_ge fun hge ↦ hvalue (unitTranslateBump_eq_zero_of_one_le hge)⟩

theorem support_unitTranslateBump_subset :
    Function.support unitTranslateBump ⊆ Icc (-1) 1 :=
  support_unitTranslateBump_subset_Ioo.trans Ioo_subset_Icc_self

theorem tsupport_unitTranslateBump_subset :
    tsupport unitTranslateBump ⊆ Icc (-1) 1 :=
  closure_minimal support_unitTranslateBump_subset isClosed_Icc

theorem sum_Icc_unitTranslateBump (frequency : ℝ) {lower upper : ℤ} (hbound : lower ≤ upper) :
    ∑ carrier ∈ Finset.Icc lower upper, unitTranslateBump (frequency - (carrier : ℝ)) =
      Real.smoothTransition (frequency - (lower : ℝ) + 1) -
        Real.smoothTransition (frequency - (upper : ℝ)) := by
  obtain ⟨length, hlength⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hbound)
  have hupper : upper = lower + (length : ℤ) := by omega
  subst hupper
  clear hbound hlength
  induction length with
  | zero => simp [unitTranslateBump]
  | succ length ih =>
    have hsplit : Finset.Icc lower (lower + ((length + 1 : ℕ) : ℤ)) =
        insert (lower + ((length + 1 : ℕ) : ℤ)) (Finset.Icc lower (lower + (length : ℤ))) := by
      ext carrier
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : lower + ((length + 1 : ℕ) : ℤ) ∉
        Finset.Icc lower (lower + (length : ℤ)) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot, ih]
    have hshift : frequency - ((lower + ((length + 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1 =
        frequency - ((lower + (length : ℤ) : ℤ) : ℝ) := by
      push_cast
      ring
    simp only [unitTranslateBump, hshift]
    ring

theorem unitTranslateBump_sub_floor_add_succ (frequency : ℝ) :
    unitTranslateBump (frequency - (⌊frequency⌋ : ℝ)) +
      unitTranslateBump (frequency - ((⌊frequency⌋ + 1 : ℤ) : ℝ)) = 1 := by
  have hlow : (⌊frequency⌋ : ℝ) ≤ frequency := Int.floor_le frequency
  have hhigh : frequency < (⌊frequency⌋ : ℝ) + 1 := Int.lt_floor_add_one frequency
  have hleft : 1 ≤ frequency - (⌊frequency⌋ : ℝ) + 1 := by linarith
  have hright : frequency - ((⌊frequency⌋ + 1 : ℤ) : ℝ) ≤ 0 := by
    push_cast
    linarith
  have hshift : frequency - ((⌊frequency⌋ + 1 : ℤ) : ℝ) + 1 = frequency - (⌊frequency⌋ : ℝ) := by
    push_cast
    ring
  simp only [unitTranslateBump, Real.smoothTransition.one_of_one_le hleft,
    Real.smoothTransition.zero_of_nonpos hright, hshift, sub_zero]
  ring

theorem unitTranslateBump_sub_eq_zero_of_ne_floor {frequency : ℝ} {carrier : ℤ}
    (hfloor : carrier ≠ ⌊frequency⌋) (hsucc : carrier ≠ ⌊frequency⌋ + 1) :
    unitTranslateBump (frequency - (carrier : ℝ)) = 0 := by
  rcases Int.lt_or_lt_of_ne hfloor with hlt | hgt
  · have hle : carrier ≤ ⌊frequency⌋ - 1 := by omega
    have hcast : (carrier : ℝ) ≤ (⌊frequency⌋ : ℝ) - 1 := by exact_mod_cast hle
    have hge : 1 ≤ frequency - (carrier : ℝ) := by
      linarith [Int.floor_le frequency]
    exact unitTranslateBump_eq_zero_of_one_le hge
  · have hge : ⌊frequency⌋ + 2 ≤ carrier := by omega
    have hcast : (⌊frequency⌋ : ℝ) + 2 ≤ (carrier : ℝ) := by exact_mod_cast hge
    have hle : frequency - (carrier : ℝ) ≤ -1 := by
      linarith [Int.lt_floor_add_one frequency]
    exact unitTranslateBump_eq_zero_of_le_neg_one hle

theorem sum_unitTranslateBump_eq_one_of_mem {frequency : ℝ} {carriers : Finset ℤ}
    (hfloor : ⌊frequency⌋ ∈ carriers) (hsucc : ⌊frequency⌋ + 1 ∈ carriers) :
    ∑ carrier ∈ carriers, unitTranslateBump (frequency - (carrier : ℝ)) = 1 := by
  let pair : Finset ℤ := {⌊frequency⌋, ⌊frequency⌋ + 1}
  have hsub : pair ⊆ carriers := by
    intro carrier hcarrier
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hcarrier
    rcases hcarrier with rfl | rfl <;> assumption
  have hzero : ∀ carrier ∈ carriers, carrier ∉ pair →
      unitTranslateBump (frequency - (carrier : ℝ)) = 0 := by
    intro carrier _ hnot
    simp only [pair, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact unitTranslateBump_sub_eq_zero_of_ne_floor hnot.1 hnot.2
  rw [← Finset.sum_subset hsub hzero, Finset.sum_pair (by omega)]
  exact unitTranslateBump_sub_floor_add_succ frequency

theorem sum_Icc_unitTranslateBump_eq_one {frequency : ℝ} {lower upper : ℤ}
    (hlower : lower ≤ ⌊frequency⌋) (hupper : ⌊frequency⌋ + 1 ≤ upper) :
    ∑ carrier ∈ Finset.Icc lower upper, unitTranslateBump (frequency - (carrier : ℝ)) = 1 :=
  sum_unitTranslateBump_eq_one_of_mem
    (Finset.mem_Icc.mpr ⟨hlower, by omega⟩)
    (Finset.mem_Icc.mpr ⟨by omega, hupper⟩)

theorem mem_Icc_floor_iff_abs_le (bound : ℝ) (carrier : ℤ) :
    carrier ∈ Finset.Icc (-⌊bound⌋) ⌊bound⌋ ↔ |(carrier : ℝ)| ≤ bound := by
  rw [Finset.mem_Icc, abs_le, Int.le_floor, neg_le, Int.le_floor, Int.cast_neg, neg_le]

theorem sum_Icc_floor_unitTranslateBump_eq_one {coarse frequency : ℝ}
    (hfreq : frequency ∈ Icc (-(2 * coarse)) (2 * coarse)) :
    ∑ carrier ∈ Finset.Icc (-⌊2 * coarse + 1⌋) ⌊2 * coarse + 1⌋,
      unitTranslateBump (frequency - (carrier : ℝ)) = 1 := by
  have hlower : -⌊2 * coarse + 1⌋ ≤ ⌊frequency⌋ := by
    refine Int.le_floor.mpr ?_
    have hlt : 2 * coarse < (⌊2 * coarse⌋ : ℝ) + 1 := Int.lt_floor_add_one (2 * coarse)
    rw [Int.floor_add_one, Int.cast_neg, Int.cast_add, Int.cast_one]
    linarith [hfreq.1]
  have hupper : ⌊frequency⌋ + 1 ≤ ⌊2 * coarse + 1⌋ := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith [hfreq.2])
  exact sum_Icc_unitTranslateBump_eq_one hlower hupper

theorem card_Icc_floor_le {bound : ℝ} (hbound : 0 ≤ bound) :
    ((Finset.Icc (-⌊bound⌋) ⌊bound⌋).card : ℝ) ≤ 2 * bound + 1 := by
  have hnonneg : 0 ≤ ⌊bound⌋ := Int.floor_nonneg.mpr hbound
  have hcard : (Finset.Icc (-⌊bound⌋) ⌊bound⌋).card = (2 * ⌊bound⌋ + 1).toNat := by
    rw [Int.card_Icc]
    ring_nf
  have hpos : 0 ≤ 2 * ⌊bound⌋ + 1 := by omega
  have hcast : ((Finset.Icc (-⌊bound⌋) ⌊bound⌋).card : ℝ) = 2 * (⌊bound⌋ : ℝ) + 1 := by
    rw [hcard]
    exact_mod_cast Int.toNat_of_nonneg hpos
  rw [hcast]
  linarith [Int.floor_le bound]

theorem card_Icc_floor_two_mul_add_one_le {coarse : ℝ} (hcoarse : 1 ≤ coarse) :
    ((Finset.Icc (-⌊2 * coarse + 1⌋) ⌊2 * coarse + 1⌋).card : ℝ) ≤ 7 * coarse := by
  have hle := card_Icc_floor_le (by linarith : 0 ≤ 2 * coarse + 1)
  linarith

theorem abs_cast_le_three_mul_of_mem_Icc_floor {coarse : ℝ} (hcoarse : 1 ≤ coarse)
    {carrier : ℤ} (hcarrier : carrier ∈ Finset.Icc (-⌊2 * coarse + 1⌋) ⌊2 * coarse + 1⌋) :
    |(carrier : ℝ)| ≤ 3 * coarse := by
  have habs := (mem_Icc_floor_iff_abs_le (2 * coarse + 1) carrier).mp hcarrier
  linarith

theorem sum_Icc_floor_cutoff_mul_unitTranslateBump_eq {cutoff : ℝ → ℝ}
    (hsupp : Function.support cutoff ⊆ Icc (-2) 2) {coarse : ℝ} (hcoarse : 0 < coarse)
    (frequency : ℝ) :
    ∑ carrier ∈ Finset.Icc (-⌊2 * coarse + 1⌋) ⌊2 * coarse + 1⌋,
      cutoff (frequency / coarse) * unitTranslateBump (frequency - (carrier : ℝ)) =
      cutoff (frequency / coarse) := by
  rw [← Finset.mul_sum]
  by_cases hmem : frequency ∈ Icc (-(2 * coarse)) (2 * coarse)
  · rw [sum_Icc_floor_unitTranslateBump_eq_one hmem, mul_one]
  · have hnot : frequency / coarse ∉ Icc (-2) 2 := by
      intro hdiv
      apply hmem
      refine ⟨?_, (div_le_iff₀ hcoarse).mp hdiv.2⟩
      have hleft := (le_div_iff₀ hcoarse).mp hdiv.1
      linarith
    have hzero : cutoff (frequency / coarse) = 0 :=
      Function.notMem_support.mp fun hsup ↦ hnot (hsupp hsup)
    rw [hzero, zero_mul]

theorem sum_Icc_floor_ofReal_cutoff_mul_unitTranslateBump_eq {cutoff : ℝ → ℝ}
    (hsupp : Function.support cutoff ⊆ Icc (-2) 2) {coarse : ℝ} (hcoarse : 0 < coarse)
    (frequency : ℝ) :
    ∑ carrier ∈ Finset.Icc (-⌊2 * coarse + 1⌋) ⌊2 * coarse + 1⌋,
      (cutoff (frequency / coarse) : ℂ) *
        (unitTranslateBump (frequency - (carrier : ℝ)) : ℂ) =
      (cutoff (frequency / coarse) : ℂ) := by
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  exact congrArg Complex.ofReal
    (sum_Icc_floor_cutoff_mul_unitTranslateBump_eq hsupp hcoarse frequency)

end Erdos352
