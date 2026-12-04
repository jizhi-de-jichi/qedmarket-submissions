/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real

import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Int.LeastGreatest
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

public section

open scoped Function
open Set

namespace Erdos352

@[expose] noncomputable def dyadicInterval (scale index : ℤ) : Set ℝ :=
  Ico ((index : ℝ) * 2 ^ scale) (((index : ℝ) + 1) * 2 ^ scale)

@[expose] def IsSeparatedDyadicPair (left right : ℤ) : Prop :=
  2 ≤ right - left ∧ right / 2 - left / 2 ≤ 1

@[expose] def IsSeparated (left right : Set ℝ) (lower upper : ℝ) : Prop :=
  ∀ ⦃first second⦄, first ∈ left → second ∈ right →
    lower ≤ second - first ∧ second - first ≤ upper

theorem IsSeparated.closure {left right : Set ℝ} {lower upper : ℝ}
    (hsep : IsSeparated left right lower upper) :
    IsSeparated (closure left) (closure right) lower upper := by
  have hclosedLeft (coord : ℝ) : IsClosed {abscissa : ℝ | coord - abscissa ∈ Icc lower upper} :=
    isClosed_Icc.preimage (continuous_const.sub continuous_id)
  have hclosedRight (abscissa : ℝ) : IsClosed {coord : ℝ | coord - abscissa ∈ Icc lower upper} :=
    isClosed_Icc.preimage (continuous_id.sub continuous_const)
  intro abscissa coord habscissa hcoord
  exact closure_minimal (fun pos hpos ↦
    closure_minimal (fun _ hx ↦ hsep hx hpos) (hclosedLeft pos) habscissa)
    (hclosedRight abscissa) hcoord

private lemma mem_dyadicInterval_iff {point : ℝ} {scale index : ℤ} :
    point ∈ dyadicInterval scale index ↔ index = ⌊point / (2 : ℝ) ^ scale⌋ := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ scale := zpow_pos two_pos scale
  simp only [dyadicInterval, mem_Ico, ← le_div_iff₀ hpos, ← div_lt_iff₀ hpos]
  rw [eq_comm, Int.floor_eq_iff]

theorem measurableSet_dyadicInterval (scale index : ℤ) :
    MeasurableSet (dyadicInterval scale index) :=
  measurableSet_Ico

theorem pairwise_disjoint_dyadicInterval (scale : ℤ) :
    Pairwise (Disjoint on dyadicInterval scale) := by
  intro first second hne
  refine disjoint_left.mpr fun point hfirst hsecond ↦ hne ?_
  rw [mem_dyadicInterval_iff] at hfirst hsecond
  exact hfirst.trans hsecond.symm

theorem iUnion_dyadicInterval (scale : ℤ) :
    (⋃ index : ℤ, dyadicInterval scale index) = univ := by
  refine eq_univ_iff_forall.mpr fun point ↦ mem_iUnion.mpr ?_
  exact ⟨⌊point / (2 : ℝ) ^ scale⌋, mem_dyadicInterval_iff.mpr rfl⟩

private lemma floor_dyadic_succ (point : ℝ) (scale : ℤ) :
    ⌊point / (2 : ℝ) ^ (scale + 1)⌋ = ⌊point / (2 : ℝ) ^ scale⌋ / 2 := by
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), ← div_div]
  simpa using Int.floor_div_natCast (point / (2 : ℝ) ^ scale) 2

private lemma floor_dyadic_sub_le_one_add_nat (first second : ℝ) (scale : ℤ)
    (hsmall : ⌊second / (2 : ℝ) ^ scale⌋ - ⌊first / (2 : ℝ) ^ scale⌋ ≤ 1) :
    ∀ n : ℕ, ⌊second / (2 : ℝ) ^ (scale + n)⌋ - ⌊first / (2 : ℝ) ^ (scale + n)⌋ ≤ 1
  | 0 => by simpa using hsmall
  | n + 1 => by
    have ih := floor_dyadic_sub_le_one_add_nat first second scale hsmall n
    have hsucc : scale + ((n + 1 : ℕ) : ℤ) = (scale + (n : ℤ)) + 1 := by
      push_cast
      ring
    rw [hsucc, floor_dyadic_succ, floor_dyadic_succ]
    omega

private lemma two_le_floor_dyadic_sub_of_lt {first second : ℝ} {scale : ℤ}
    (hgap : 2 < (second - first) / (2 : ℝ) ^ scale) :
    2 ≤ ⌊second / (2 : ℝ) ^ scale⌋ - ⌊first / (2 : ℝ) ^ scale⌋ := by
  have h1 := Int.floor_le (first / (2 : ℝ) ^ scale)
  have h2 := Int.lt_floor_add_one (second / (2 : ℝ) ^ scale)
  rw [sub_div] at hgap
  have hcast :
      ((1 : ℤ) : ℝ) < ((⌊second / (2 : ℝ) ^ scale⌋ - ⌊first / (2 : ℝ) ^ scale⌋ : ℤ) : ℝ) := by
    push_cast
    linarith
  have hlt := Int.cast_lt.mp hcast
  omega

private lemma floor_dyadic_sub_lt_two_of_lt {first second : ℝ} {scale : ℤ}
    (hgap : (second - first) / (2 : ℝ) ^ scale < 1) :
    ⌊second / (2 : ℝ) ^ scale⌋ - ⌊first / (2 : ℝ) ^ scale⌋ < 2 := by
  have h1 := Int.lt_floor_add_one (first / (2 : ℝ) ^ scale)
  have h2 := Int.floor_le (second / (2 : ℝ) ^ scale)
  rw [sub_div] at hgap
  have hcast :
      ((⌊second / (2 : ℝ) ^ scale⌋ - ⌊first / (2 : ℝ) ^ scale⌋ : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by
    push_cast
    linarith
  exact Int.cast_lt.mp hcast

theorem existsUnique_mem_dyadicInterval_pair {first second : ℝ} (horder : first < second) :
    ∃! indices : ℤ × ℤ × ℤ,
      IsSeparatedDyadicPair indices.2.1 indices.2.2 ∧
        first ∈ dyadicInterval indices.1 indices.2.1 ∧
        second ∈ dyadicInterval indices.1 indices.2.2 := by
  have hdiff : 0 < second - first := sub_pos.mpr horder
  let separated : ℤ → Prop := fun s ↦
    2 ≤ ⌊second / (2 : ℝ) ^ s⌋ - ⌊first / (2 : ℝ) ^ s⌋
  have hnonempty : ∃ s : ℤ, separated s := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / (second - first)) one_lt_two
    refine ⟨-(n : ℤ), two_le_floor_dyadic_sub_of_lt ?_⟩
    rw [zpow_neg, zpow_natCast, div_inv_eq_mul]
    exact (div_lt_iff₀' hdiff).mp hn
  have hbdd : ∃ b : ℤ, ∀ s : ℤ, separated s → s ≤ b := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (second - first) one_lt_two
    refine ⟨(m : ℤ), fun s hs ↦ ?_⟩
    by_contra! hgt
    have hpow : second - first < (2 : ℝ) ^ s := by
      calc
        second - first < (2 : ℝ) ^ m := hm
        _ = (2 : ℝ) ^ (m : ℤ) := (zpow_natCast (2 : ℝ) m).symm
        _ ≤ (2 : ℝ) ^ s := zpow_le_zpow_right₀ one_le_two hgt.le
    have hlt := floor_dyadic_sub_lt_two_of_lt ((div_lt_one (zpow_pos two_pos s)).mpr hpow)
    exact absurd hs (not_le_of_gt hlt)
  obtain ⟨scale, hscale, hmax⟩ := Int.exists_greatest_of_bdd hbdd hnonempty
  have hnext : ⌊second / (2 : ℝ) ^ (scale + 1)⌋ - ⌊first / (2 : ℝ) ^ (scale + 1)⌋ ≤ 1 := by
    by_contra! hgt
    have hsep : separated (scale + 1) := by omega
    have := hmax (scale + 1) hsep
    omega
  have hpair : IsSeparatedDyadicPair ⌊first / (2 : ℝ) ^ scale⌋ ⌊second / (2 : ℝ) ^ scale⌋ := by
    refine ⟨hscale, ?_⟩
    rwa [← floor_dyadic_succ, ← floor_dyadic_succ]
  refine ⟨(scale, ⌊first / (2 : ℝ) ^ scale⌋, ⌊second / (2 : ℝ) ^ scale⌋),
    ⟨hpair, mem_dyadicInterval_iff.mpr rfl, mem_dyadicInterval_iff.mpr rfl⟩, ?_⟩
  rintro ⟨s', l', r'⟩ ⟨hpair', hfirst', hsecond'⟩
  dsimp only at hpair' hfirst' hsecond'
  rw [mem_dyadicInterval_iff] at hfirst' hsecond'
  subst l' r'
  have hs'_succ :
      ⌊second / (2 : ℝ) ^ (s' + 1)⌋ - ⌊first / (2 : ℝ) ^ (s' + 1)⌋ ≤ 1 := by
    rw [floor_dyadic_succ, floor_dyadic_succ]
    exact hpair'.2
  have hs_eq : s' = scale := by
    rcases lt_trichotomy s' scale with hlt | heq | hgt
    · have hcast : scale = (s' + 1) + ((scale - (s' + 1)).toNat : ℤ) := by omega
      have hbad : ⌊second / (2 : ℝ) ^ scale⌋ - ⌊first / (2 : ℝ) ^ scale⌋ ≤ 1 := by
        rw [hcast]
        exact floor_dyadic_sub_le_one_add_nat first second (s' + 1) hs'_succ _
      omega
    · exact heq
    · have hcast : s' = (scale + 1) + ((s' - (scale + 1)).toNat : ℤ) := by omega
      have hbad : ⌊second / (2 : ℝ) ^ s'⌋ - ⌊first / (2 : ℝ) ^ s'⌋ ≤ 1 := by
        rw [hcast]
        exact floor_dyadic_sub_le_one_add_nat first second (scale + 1) hnext _
      have := hpair'.1
      omega
  subst hs_eq
  rfl

theorem isSeparated_dyadicInterval_pair {left right : ℤ} (hpair : IsSeparatedDyadicPair left right)
    (scale : ℤ) :
    IsSeparated (dyadicInterval scale left) (dyadicInterval scale right) (2 ^ scale)
      (4 * 2 ^ scale) := by
  intro first second hfirst hsecond
  obtain ⟨hlow, hhigh⟩ := hpair
  have hle : right - left ≤ 3 := by omega
  have hlowR : (2 : ℝ) ≤ (right : ℝ) - (left : ℝ) := by exact_mod_cast hlow
  have hleR : (right : ℝ) - (left : ℝ) ≤ 3 := by exact_mod_cast hle
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ scale := (zpow_pos two_pos scale).le
  simp only [dyadicInterval, mem_Ico] at hfirst hsecond
  constructor
  · calc
      (2 : ℝ) ^ scale = (1 : ℝ) * (2 : ℝ) ^ scale := (one_mul _).symm
      _ ≤ ((right : ℝ) - (left : ℝ) - 1) * (2 : ℝ) ^ scale :=
        mul_le_mul_of_nonneg_right (by linarith) hpos
      _ = (right : ℝ) * (2 : ℝ) ^ scale - ((left : ℝ) + 1) * (2 : ℝ) ^ scale := by ring
      _ ≤ second - first := by linarith [hsecond.1, hfirst.2]
  · calc
      second - first ≤ ((right : ℝ) + 1) * (2 : ℝ) ^ scale - (left : ℝ) * (2 : ℝ) ^ scale := by
        linarith [hsecond.2, hfirst.1]
      _ = ((right : ℝ) - (left : ℝ) + 1) * (2 : ℝ) ^ scale := by ring
      _ ≤ 4 * (2 : ℝ) ^ scale := mul_le_mul_of_nonneg_right (by linarith) hpos

theorem IsSeparated.neg_swap {leftWindow rightWindow : Set ℝ} {lower upper : ℝ}
    (hsep : IsSeparated leftWindow rightWindow lower upper) :
    IsSeparated {coord | -coord ∈ rightWindow} {coord | -coord ∈ leftWindow} lower upper := by
  intro first second hfirst hsecond
  simpa only [sub_neg_eq_add, neg_add_eq_sub] using hsep hsecond hfirst

theorem IsSeparated.preimage_affine {leftWindow rightWindow : Set ℝ}
    {origin scale lower upper : ℝ} (hscale : 0 < scale)
    (hsep : IsSeparated leftWindow rightWindow (lower * scale) (upper * scale)) :
    IsSeparated ((fun coord ↦ origin + scale * coord) ⁻¹' leftWindow)
      ((fun coord ↦ origin + scale * coord) ⁻¹' rightWindow) lower upper := by
  intro first second hfirst hsecond
  obtain ⟨hlow, hhigh⟩ := hsep hfirst hsecond
  have hdiff : origin + scale * second - (origin + scale * first) =
      (second - first) * scale := by
    ring
  rw [hdiff] at hlow hhigh
  exact ⟨le_of_mul_le_mul_right hlow hscale, le_of_mul_le_mul_right hhigh hscale⟩

open ENNReal

instance (left right : ℤ) : Decidable (IsSeparatedDyadicPair left right) :=
  inferInstanceAs (Decidable (2 ≤ right - left ∧ right / 2 - left / 2 ≤ 1))

theorem tsum_add_of_isSeparatedDyadicPair_le (weight : ℤ → ℝ≥0∞) :
    (∑' pair : ℤ × ℤ, if IsSeparatedDyadicPair pair.1 pair.2 then
      weight pair.1 + weight pair.2 else 0) ≤ 4 * ∑' index, weight index := by
  classical
  have h2 : (∑' left : ℤ, weight (left + 2)) = ∑' index, weight index := by
    simpa [Equiv.coe_addRight] using (Equiv.addRight (2 : ℤ)).tsum_eq weight
  have h3 : (∑' left : ℤ, weight (left + 3)) = ∑' index, weight index := by
    simpa [Equiv.coe_addRight] using (Equiv.addRight (3 : ℤ)).tsum_eq weight
  calc
    (∑' pair : ℤ × ℤ, if IsSeparatedDyadicPair pair.1 pair.2 then
        weight pair.1 + weight pair.2 else 0)
        ≤ ∑' pair : ℤ × ℤ,
            ((if pair.2 = pair.1 + 2 then weight pair.1 + weight pair.2 else 0) +
              (if pair.2 = pair.1 + 3 then weight pair.1 + weight pair.2 else 0)) := by
          refine ENNReal.tsum_le_tsum fun pair ↦ ?_
          by_cases hpair : IsSeparatedDyadicPair pair.1 pair.2
          · rw [ite_eq_left hpair]
            obtain ⟨hlow, hhigh⟩ := hpair
            have hcases : pair.2 = pair.1 + 2 ∨ pair.2 = pair.1 + 3 := by omega
            rcases hcases with hleft | hright
            · rw [ite_eq_left hleft]
              exact le_self_add
            · rw [ite_eq_left hright]
              exact le_add_self
          · rw [ite_eq_right hpair]
            exact zero_le
    _ = ∑' left : ℤ, ∑' right : ℤ,
          ((if right = left + 2 then weight left + weight right else 0) +
            (if right = left + 3 then weight left + weight right else 0)) := by
        rw [ENNReal.tsum_prod (f := fun left right ↦
          (if right = left + 2 then weight left + weight right else 0) +
            (if right = left + 3 then weight left + weight right else 0))]
    _ = ∑' left : ℤ,
          ((weight left + weight (left + 2)) + (weight left + weight (left + 3))) := by
        refine tsum_congr fun left ↦ ?_
        rw [ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq]
    _ = (∑' left : ℤ, weight left + ∑' left : ℤ, weight (left + 2)) +
          (∑' left : ℤ, weight left + ∑' left : ℤ, weight (left + 3)) := by
        simp_rw [ENNReal.tsum_add]
    _ = 4 * ∑' index, weight index := by
        rw [h2, h3]
        ring

theorem tsum_ite_rpow_mul_rpow_of_isSeparatedDyadicPair_le (weight : ℤ → ℝ≥0∞) :
    (∑' pair : ℤ × ℤ, if IsSeparatedDyadicPair pair.1 pair.2 then
      (weight pair.1).rpow (1 / 2) * (weight pair.2).rpow (1 / 2) else 0) ≤
      2 * ∑' index, weight index := by
  have hconj : Real.HolderConjugate 2 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  calc
    (∑' pair : ℤ × ℤ, if IsSeparatedDyadicPair pair.1 pair.2 then
        (weight pair.1).rpow (1 / 2) * (weight pair.2).rpow (1 / 2) else 0)
        ≤ ∑' pair : ℤ × ℤ, (2 : ℝ≥0∞)⁻¹ * (if IsSeparatedDyadicPair pair.1 pair.2 then
            weight pair.1 + weight pair.2 else 0) := by
          refine ENNReal.tsum_le_tsum fun pair ↦ ?_
          split_ifs with hpair
          · calc
              (weight pair.1).rpow (1 / 2) * (weight pair.2).rpow (1 / 2)
                  ≤ ((weight pair.1).rpow (1 / 2)) ^ (2 : ℝ) / ENNReal.ofReal 2 +
                      ((weight pair.2).rpow (1 / 2)) ^ (2 : ℝ) / ENNReal.ofReal 2 :=
                    ENNReal.young_inequality _ _ hconj
              _ = weight pair.1 / 2 + weight pair.2 / 2 := by
                  change (weight pair.1 ^ (1 / 2 : ℝ)) ^ (2 : ℝ) / ENNReal.ofReal 2 +
                      (weight pair.2 ^ (1 / 2 : ℝ)) ^ (2 : ℝ) / ENNReal.ofReal 2 = _
                  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
                    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one,
                    show ENNReal.ofReal 2 = 2 by norm_num]
              _ = (2 : ℝ≥0∞)⁻¹ * (weight pair.1 + weight pair.2) := by
                  simp only [ENNReal.div_eq_inv_mul, mul_add]
          · simp only [mul_zero, le_refl]
    _ = (2 : ℝ≥0∞)⁻¹ * ∑' pair : ℤ × ℤ, (if IsSeparatedDyadicPair pair.1 pair.2 then
          weight pair.1 + weight pair.2 else 0) := ENNReal.tsum_mul_left
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (4 * ∑' index, weight index) := by
          gcongr
          exact tsum_add_of_isSeparatedDyadicPair_le weight
    _ = 2 * ∑' index, weight index := by
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc (2 : ℝ≥0∞) 2,
            ← mul_assoc (2 : ℝ≥0∞)⁻¹ 2, ENNReal.inv_mul_cancel two_ne_zero ofNat_ne_top, one_mul]

end Erdos352
