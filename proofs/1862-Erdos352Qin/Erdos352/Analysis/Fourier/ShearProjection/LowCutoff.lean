module

public import Erdos352.Analysis.Fourier.ShearProjection.Defs
public import Erdos352.Analysis.Fourier.VerticalCutoff
public import Erdos352.Analysis.Integration.DyadicIntervals

import Erdos352.Analysis.FiniteSum.IntervalSums
import Erdos352.Analysis.Fourier.DyadicFrequency
import Erdos352.Analysis.Fourier.ShearProjection.Bilinearity
import Erdos352.Analysis.Fourier.ShearProjection.Convergence
import Erdos352.Analysis.Fourier.ShearProjection.LowBands
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Ring

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Erdos352

private lemma tendsto_neg_natCast_sub_one_atBot :
    Tendsto (fun n : ℕ ↦ -(n : ℤ) - 1) atTop atBot := by
  rw [tendsto_atTop_atBot]
  intro bound
  refine ⟨(-bound).toNat, fun n hn ↦ ?_⟩
  omega

private lemma eLpNorm_verticalFrequencyCutoff_sub_le {cutoff : ℝ → ℝ} {cW7 : ℝ≥0∞}
    (hW7 : ∀ input : ℝ × ℝ → ℂ, MemLp input 1 volume → MemLp input 2 volume →
      (∑' index : ℤ, ENNReal.ofReal (verticalFrequencyWeight ((2 : ℝ) ^ index)) *
        eLpNorm (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ index) input -
          verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (index - 1)) input) 2 volume ^ 2) ≤
        cW7 * verticalEnergy 1 1 input)
    {input : ℝ × ℝ → ℂ} (hinput1 : MemLp input 1 volume) (hinput2 : MemLp input 2 volume)
    (index : ℤ) :
    eLpNorm (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ index) input -
        verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (index - 1)) input) 2 volume ≤
      cW7.rpow (1 / 2) * (verticalEnergy 1 1 input).rpow (1 / 2) /
        ENNReal.ofReal (Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ index))) := by
  have hsingle : ENNReal.ofReal (verticalFrequencyWeight ((2 : ℝ) ^ index)) *
      eLpNorm (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ index) input -
        verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (index - 1)) input) 2 volume ^ 2 ≤
      cW7 * verticalEnergy 1 1 input :=
    (ENNReal.le_tsum index).trans (hW7 input hinput1 hinput2)
  have hwPos : 0 < ENNReal.ofReal (verticalFrequencyWeight ((2 : ℝ) ^ index)) :=
    ENNReal.ofReal_pos.mpr (verticalFrequencyWeight_zpow_pos index)
  have hle := le_rpow_div_rpow_of_mul_sq_le hwPos ENNReal.ofReal_lt_top hsingle
  simp only [ENNReal.rpow_eq_pow] at hle ⊢
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (verticalFrequencyWeight_zpow_pos index).le (by norm_num),
    ← Real.sqrt_eq_rpow] at hle
  exact hle

private lemma tendsto_eLpNorm_verticalFrequencyCutoff_unit_sub_atBot {cutoff : ℝ → ℝ}
    (hcont : Continuous cutoff) (hcutoff : Function.support cutoff ⊆ Icc (-2) 2)
    {input : ℝ × ℝ → ℂ} (hinput1 : MemLp input 1 volume) (hinput2 : MemLp input 2 volume) :
    Tendsto (fun n : ℕ ↦
      eLpNorm ((verticalFrequencyCutoff cutoff 1 input -
        verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (-(n : ℤ) - 1)) input) -
        verticalFrequencyCutoff cutoff 1 input) 2 volume) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦
      eLpNorm ((verticalFrequencyCutoff cutoff 1 input -
        verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (-(n : ℤ) - 1)) input) -
        verticalFrequencyCutoff cutoff 1 input) 2 volume) =
      fun n : ℕ ↦
        eLpNorm (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (-(n : ℤ) - 1)) input) 2 volume := by
    ext n
    rw [sub_sub_cancel_left, eLpNorm_neg]
  rw [heq]
  exact (tendsto_eLpNorm_verticalFrequencyCutoff_atBot hcont hcutoff hinput1 hinput2).comp
    tendsto_neg_natCast_sub_one_atBot

theorem lintegral_norm_shearProjectionDoubleDifference_verticalFrequencyCutoff_le
    (upper : ℝ) (cutoff : ℝ → ℝ) (hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cutoff)
    (hcutoff : Function.support cutoff ⊆ Icc (-2) 2)
    (hone : Set.EqOn cutoff (fun _ ↦ 1) (Icc (-1) 1)) :
    ∃ constant : ℝ≥0∞, constant < ∞ ∧
      ∀ {leftWindow rightWindow : Set ℝ},
        Bornology.IsBounded leftWindow → Bornology.IsBounded rightWindow →
        IsSeparated leftWindow rightWindow 1 upper →
        ∀ {left right : ℝ × ℝ → ℂ},
          HorizontallySupported left leftWindow → HorizontallySupported right rightWindow →
          MemLp left 1 volume → MemLp left 2 volume →
          MemLp right 1 volume → MemLp right 2 volume →
          (∫⁻ line : ℝ × ℝ, ‖shearProjectionDoubleDifference 1
              (verticalFrequencyCutoff cutoff 1 left)
              (verticalFrequencyCutoff cutoff 1 right) line‖ₑ) ≤
            constant * (verticalEnergy 1 1 left).rpow (1 / 2) *
              (verticalEnergy 1 1 right).rpow (1 / 2) := by
  obtain ⟨cW2, hcW2_lt, hW2⟩ := lintegral_norm_shearProjectionDoubleDifference_le_of_low_bands upper
  obtain ⟨cW7, hcW7_lt, hW7⟩ :=
    tsum_eLpNorm_verticalFrequencyCutoff_sub_sq_mul_weight_le cutoff hsmooth hcutoff hone
  let coeff (pair : ℤ × ℤ) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ pair.1 * (2 : ℝ) ^ pair.2) /
      Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ pair.1) *
        verticalFrequencyWeight ((2 : ℝ) ^ pair.2)))
  let seriesBound : ℝ≥0∞ := ∑' pair : {pair : ℤ × ℤ // pair.1 ≤ 0 ∧ pair.2 ≤ 0}, coeff pair.1
  have hseries_lt : seriesBound < ∞ :=
    tsum_ofReal_sqrt_zpow_mul_div_sqrt_verticalFrequencyWeight_lt_top
  refine ⟨cW2 * cW7 * seriesBound,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hcW2_lt hcW7_lt) hseries_lt, ?_⟩
  intro leftWindow rightWindow hleftBounded hrightBounded hsep left right
    hleftSupport hrightSupport hleft1 hleft2 hright1 hright2
  let leftBand (j : ℤ) : ℝ × ℝ → ℂ :=
    verticalFrequencyCutoff cutoff ((2 : ℝ) ^ j) left -
      verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (j - 1)) left
  let rightBand (k : ℤ) : ℝ × ℝ → ℂ :=
    verticalFrequencyCutoff cutoff ((2 : ℝ) ^ k) right -
      verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (k - 1)) right
  let leftApprox (n : ℕ) : ℝ × ℝ → ℂ :=
    verticalFrequencyCutoff cutoff 1 left -
      verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (-(n : ℤ) - 1)) left
  let rightApprox (n : ℕ) : ℝ × ℝ → ℂ :=
    verticalFrequencyCutoff cutoff 1 right -
      verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (-(n : ℤ) - 1)) right
  have hleftBandMem (j : ℤ) : MemLp (leftBand j) 2 volume :=
    (memLp_verticalFrequencyCutoff hsmooth.continuous hcutoff (zpow_pos two_pos j)
      hleft1 hleft2).sub
      (memLp_verticalFrequencyCutoff hsmooth.continuous hcutoff (zpow_pos two_pos (j - 1))
        hleft1 hleft2)
  have hrightBandMem (k : ℤ) : MemLp (rightBand k) 2 volume :=
    (memLp_verticalFrequencyCutoff hsmooth.continuous hcutoff (zpow_pos two_pos k)
      hright1 hright2).sub
      (memLp_verticalFrequencyCutoff hsmooth.continuous hcutoff (zpow_pos two_pos (k - 1))
        hright1 hright2)
  have hleftBandSupp (j : ℤ) : HorizontallySupported (leftBand j) leftWindow :=
    horizontallySupported_verticalFrequencyCutoff_sub cutoff j hleftSupport
  have hrightBandSupp (k : ℤ) : HorizontallySupported (rightBand k) rightWindow :=
    horizontallySupported_verticalFrequencyCutoff_sub cutoff k hrightSupport
  have hcW7_sq : cW7.rpow (1 / 2) * cW7.rpow (1 / 2) = cW7 := by
    simp only [ENNReal.rpow_eq_pow]
    rw [← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
    norm_num
  have hpairBound {j k : ℤ} (hj : j ≤ 0) (hk : k ≤ 0) :
      (∫⁻ line : ℝ × ℝ, ‖shearProjectionDoubleDifference 1 (leftBand j) (rightBand k) line‖ₑ) ≤
        cW2 * cW7 * (verticalEnergy 1 1 left).rpow (1 / 2) *
          (verticalEnergy 1 1 right).rpow (1 / 2) * coeff (j, k) := by
    have hlow := hW2 hsep (hleftBandSupp j) (hrightBandSupp k)
      (hleftBandMem j) (hrightBandMem k) (zpow_pos two_pos j) (zpow_le_one_of_nonpos₀ one_le_two hj)
      (zpow_pos two_pos k) (zpow_le_one_of_nonpos₀ one_le_two hk)
      (verticallyBandLimited_verticalFrequencyCutoff_sub hsmooth.continuous hcutoff hone
        hleft1 hleft2 j)
      (verticallyBandLimited_verticalFrequencyCutoff_sub hsmooth.continuous hcutoff hone
        hright1 hright2 k)
    have hL := eLpNorm_verticalFrequencyCutoff_sub_le hW7 hleft1 hleft2 j
    have hR := eLpNorm_verticalFrequencyCutoff_sub_le hW7 hright1 hright2 k
    have hratio : ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ j * (2 : ℝ) ^ k)) *
        (ENNReal.ofReal (Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ j))))⁻¹ *
        (ENNReal.ofReal (Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ k))))⁻¹ =
        coeff (j, k) := by
      have hwj : 0 < Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ j)) :=
        Real.sqrt_pos.mpr (verticalFrequencyWeight_zpow_pos j)
      have hwk : 0 < Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ k)) :=
        Real.sqrt_pos.mpr (verticalFrequencyWeight_zpow_pos k)
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hwj,
        ← ENNReal.ofReal_div_of_pos hwk, div_div,
        ← Real.sqrt_mul (verticalFrequencyWeight_zpow_pos j).le]
    calc
      (∫⁻ line : ℝ × ℝ, ‖shearProjectionDoubleDifference 1 (leftBand j) (rightBand k) line‖ₑ)
        ≤ cW2 * ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ j * (2 : ℝ) ^ k)) *
            eLpNorm (leftBand j) 2 volume * eLpNorm (rightBand k) 2 volume := hlow
      _ ≤ cW2 * ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ j * (2 : ℝ) ^ k)) *
            (cW7.rpow (1 / 2) * (verticalEnergy 1 1 left).rpow (1 / 2) /
              ENNReal.ofReal (Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ j)))) *
            (cW7.rpow (1 / 2) * (verticalEnergy 1 1 right).rpow (1 / 2) /
              ENNReal.ofReal (Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ k)))) := by
          gcongr
      _ = cW2 * (cW7.rpow (1 / 2) * cW7.rpow (1 / 2)) *
            (verticalEnergy 1 1 left).rpow (1 / 2) *
            (verticalEnergy 1 1 right).rpow (1 / 2) *
            (ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ j * (2 : ℝ) ^ k)) *
              (ENNReal.ofReal (Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ j))))⁻¹ *
              (ENNReal.ofReal (Real.sqrt (verticalFrequencyWeight ((2 : ℝ) ^ k))))⁻¹) := by
          simp only [div_eq_mul_inv]
          ring
      _ = cW2 * cW7 * (verticalEnergy 1 1 left).rpow (1 / 2) *
            (verticalEnergy 1 1 right).rpow (1 / 2) * coeff (j, k) := by
          rw [hcW7_sq, hratio]
  have htruncBound (n : ℕ) :
      (∫⁻ line in Set.univ,
          ‖shearProjectionDoubleDifference 1 (leftApprox n) (rightApprox n) line‖ₑ) ≤
        cW2 * cW7 * seriesBound * (verticalEnergy 1 1 left).rpow (1 / 2) *
          (verticalEnergy 1 1 right).rpow (1 / 2) := by
    let idx : Finset ℤ := Finset.Icc (-(n : ℤ)) 0
    have hidx : -(n : ℤ) ≤ (0 : ℤ) + 1 := by omega
    have hteleL : (∑ j ∈ idx, leftBand j) = leftApprox n := by
      simpa only [leftBand, leftApprox, zpow_zero] using
        Finset.sum_Icc_int_sub (fun j ↦ verticalFrequencyCutoff cutoff ((2 : ℝ) ^ j) left) hidx
    have hteleR : (∑ k ∈ idx, rightBand k) = rightApprox n := by
      simpa only [rightBand, rightApprox, zpow_zero] using
        Finset.sum_Icc_int_sub (fun k ↦ verticalFrequencyCutoff cutoff ((2 : ℝ) ^ k) right) hidx
    have hbilin := lintegral_enorm_shearProjectionDoubleDifference_sum_sum_restrict_le
      (1 : ℝ) idx idx (fun j _ ↦ hleftBandMem j) (fun k _ ↦ hrightBandMem k)
      hleftBounded hrightBounded (fun j _ ↦ hleftBandSupp j) (fun k _ ↦ hrightBandSupp k)
      Set.univ
    rw [hteleL, hteleR] at hbilin
    have hsumLe :
        (∑ j ∈ idx, ∑ k ∈ idx, ∫⁻ line in Set.univ,
            ‖shearProjectionDoubleDifference 1 (leftBand j) (rightBand k) line‖ₑ) ≤
          ∑ j ∈ idx, ∑ k ∈ idx,
            cW2 * cW7 * (verticalEnergy 1 1 left).rpow (1 / 2) *
              (verticalEnergy 1 1 right).rpow (1 / 2) * coeff (j, k) := by
      refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ ?_
      rw [Measure.restrict_univ]
      exact hpairBound (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hk).2
    have hsumSeries :
        (∑ j ∈ idx, ∑ k ∈ idx,
            cW2 * cW7 * (verticalEnergy 1 1 left).rpow (1 / 2) *
              (verticalEnergy 1 1 right).rpow (1 / 2) * coeff (j, k)) ≤
          cW2 * cW7 * seriesBound * (verticalEnergy 1 1 left).rpow (1 / 2) *
            (verticalEnergy 1 1 right).rpow (1 / 2) := by
      rw [← Finset.sum_product', ← Finset.mul_sum]
      let sub : Set (ℤ × ℤ) := {pair : ℤ × ℤ | pair.1 ≤ 0 ∧ pair.2 ≤ 0}
      have hsub : ∀ pair ∈ idx ×ˢ idx, coeff pair = sub.indicator coeff pair := by
        intro pair hpair
        obtain ⟨hj, hk⟩ := Finset.mem_product.mp hpair
        exact (Set.indicator_of_mem (show pair ∈ sub from
          ⟨(Finset.mem_Icc.mp hj).2, (Finset.mem_Icc.mp hk).2⟩) coeff).symm
      have hle_tsum : (∑ pair ∈ idx ×ˢ idx, coeff pair) ≤ seriesBound := by
        rw [Finset.sum_congr rfl hsub]
        refine (ENNReal.sum_le_tsum (idx ×ˢ idx)).trans_eq ?_
        exact (tsum_subtype sub coeff).symm
      calc
        cW2 * cW7 * (verticalEnergy 1 1 left).rpow (1 / 2) *
            (verticalEnergy 1 1 right).rpow (1 / 2) * ∑ pair ∈ idx ×ˢ idx, coeff pair
          ≤ cW2 * cW7 * (verticalEnergy 1 1 left).rpow (1 / 2) *
              (verticalEnergy 1 1 right).rpow (1 / 2) * seriesBound := by
            gcongr
        _ = cW2 * cW7 * seriesBound * (verticalEnergy 1 1 left).rpow (1 / 2) *
              (verticalEnergy 1 1 right).rpow (1 / 2) := by
            ring
    exact hbilin.trans (hsumLe.trans hsumSeries)
  have hleftApproxMem (n : ℕ) : MemLp (leftApprox n) 2 volume :=
    (memLp_verticalFrequencyCutoff hsmooth.continuous hcutoff one_pos hleft1 hleft2).sub
      (memLp_verticalFrequencyCutoff hsmooth.continuous hcutoff (zpow_pos two_pos _) hleft1 hleft2)
  have hrightApproxMem (n : ℕ) : MemLp (rightApprox n) 2 volume :=
    (memLp_verticalFrequencyCutoff hsmooth.continuous hcutoff one_pos hright1 hright2).sub
      (memLp_verticalFrequencyCutoff hsmooth.continuous hcutoff (zpow_pos two_pos _)
        hright1 hright2)
  have hleftCutMem : MemLp (verticalFrequencyCutoff cutoff 1 left) 2 volume :=
    memLp_verticalFrequencyCutoff hsmooth.continuous hcutoff one_pos hleft1 hleft2
  have hrightCutMem : MemLp (verticalFrequencyCutoff cutoff 1 right) 2 volume :=
    memLp_verticalFrequencyCutoff hsmooth.continuous hcutoff one_pos hright1 hright2
  have hleftApproxSupp (n : ℕ) : HorizontallySupported (leftApprox n) leftWindow :=
    (horizontallySupported_verticalFrequencyCutoff cutoff 1 hleftSupport).sub
      (horizontallySupported_verticalFrequencyCutoff cutoff _ hleftSupport)
  have hrightApproxSupp (n : ℕ) : HorizontallySupported (rightApprox n) rightWindow :=
    (horizontallySupported_verticalFrequencyCutoff cutoff 1 hrightSupport).sub
      (horizontallySupported_verticalFrequencyCutoff cutoff _ hrightSupport)
  have hleftCutSupp : HorizontallySupported (verticalFrequencyCutoff cutoff 1 left) leftWindow :=
    horizontallySupported_verticalFrequencyCutoff cutoff 1 hleftSupport
  have hrightCutSupp :
      HorizontallySupported (verticalFrequencyCutoff cutoff 1 right) rightWindow :=
    horizontallySupported_verticalFrequencyCutoff cutoff 1 hrightSupport
  have hleftTendsto :
      Tendsto (fun n : ℕ ↦
        eLpNorm (leftApprox n - verticalFrequencyCutoff cutoff 1 left) 2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_verticalFrequencyCutoff_unit_sub_atBot hsmooth.continuous hcutoff hleft1 hleft2
  have hrightTendsto :
      Tendsto (fun n : ℕ ↦
        eLpNorm (rightApprox n - verticalFrequencyCutoff cutoff 1 right) 2 volume)
        atTop (𝓝 0) :=
    tendsto_eLpNorm_verticalFrequencyCutoff_unit_sub_atBot hsmooth.continuous hcutoff
      hright1 hright2
  have hlim := lintegral_enorm_shearProjectionDoubleDifference_restrict_le_of_tendsto
    hleftApproxMem hrightApproxMem hleftCutMem hrightCutMem hleftBounded hrightBounded
    hleftApproxSupp hrightApproxSupp hleftCutSupp hrightCutSupp hleftTendsto hrightTendsto
    htruncBound
  rwa [Measure.restrict_univ] at hlim

end Erdos352
