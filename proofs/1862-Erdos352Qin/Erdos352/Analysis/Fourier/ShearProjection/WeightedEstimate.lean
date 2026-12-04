/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.ShearProjection.Defs
public import Erdos352.Analysis.Fourier.VerticalEnergy
public import Erdos352.Analysis.Fourier.VerticalSpectrum
public import Erdos352.Analysis.Integration.DyadicIntervals
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Order.Bornology

import Erdos352.Analysis.Fourier.DyadicFrequency
import Erdos352.Analysis.Fourier.ShearProjection.CoarseBands
import Erdos352.Analysis.Fourier.ShearProjection.Congruence
import Erdos352.Analysis.Fourier.ShearProjection.Convergence
import Erdos352.Analysis.Fourier.ShearProjection.CutoffExpansion
import Erdos352.Analysis.Fourier.ShearProjection.HighBands
import Erdos352.Analysis.Fourier.ShearProjection.LowCutoff
import Erdos352.Analysis.Fourier.ShearProjection.Reflection
import Erdos352.Analysis.Fourier.ShearProjection.Scaling
import Erdos352.Analysis.Fourier.VerticalCutoff
import Erdos352.Analysis.Fourier.VerticalReflection
import Erdos352.Analysis.Fourier.VerticalScaling
import Erdos352.Analysis.Integration.AffineMaps
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Erdos352

private noncomputable abbrev dyadicRadius (index : ℤ) : ℝ := (2 : ℝ) ^ index

private noncomputable abbrev band (cutoff : ℝ → ℝ) (input : ℝ × ℝ → ℂ) (index : ℤ) :=
  verticalFrequencyCutoff cutoff (dyadicRadius index) input -
    verticalFrequencyCutoff cutoff (dyadicRadius (index - 1)) input

private noncomputable abbrev weightRoot (index : ℤ) : ℝ :=
  Real.sqrt (verticalFrequencyWeight (dyadicRadius index))

private lemma weightRoot_pos (index : ℤ) : 0 < weightRoot index :=
  Real.sqrt_pos.mpr (verticalFrequencyWeight_zpow_pos index)

private noncomputable abbrev coarseRate (high : ℤ) : ℝ :=
  dyadicRadius (high / 3) * dyadicRadius high ^ (-1 / 2 : ℝ)

private noncomputable abbrev highRate (low : ℤ) : ℝ := dyadicRadius low ^ (-1 / 10 : ℝ)

private noncomputable abbrev coarseCoeff (high : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (coarseRate high / weightRoot high)

private noncomputable abbrev highCoeff (high low : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (highRate low /
    Real.sqrt (verticalFrequencyWeight (dyadicRadius high) *
      verticalFrequencyWeight (dyadicRadius low)))

private noncomputable abbrev coarseSeries : ℝ≥0∞ :=
  ∑' high : {high : ℤ // 0 < high}, coarseCoeff high.1

private noncomputable abbrev highSeries : ℝ≥0∞ :=
  ∑' pair : {pair : ℤ × ℤ // 0 < pair.1 ∧ pair.1 / 3 < pair.2 ∧ pair.2 ≤ pair.1},
    highCoeff pair.1.1 pair.1.2

private noncomputable abbrev energyRoot (input : ℝ × ℝ → ℂ) : ℝ≥0∞ :=
  (verticalEnergy 1 1 input).rpow (1 / 2)

private lemma eLpNorm_band_le {cutoff : ℝ → ℝ} {constant : ℝ≥0∞}
    {input : ℝ × ℝ → ℂ}
    (hbound : (∑' index : ℤ, ENNReal.ofReal (verticalFrequencyWeight (dyadicRadius index)) *
      eLpNorm (band cutoff input index) 2 volume ^ 2) ≤ constant * verticalEnergy 1 1 input)
    (index : ℤ) :
    eLpNorm (band cutoff input index) 2 volume ≤
      constant.rpow (1 / 2) * energyRoot input * (ENNReal.ofReal (weightRoot index))⁻¹ := by
  have hpos := verticalFrequencyWeight_zpow_pos index
  have hle := le_rpow_div_rpow_of_mul_sq_le (ENNReal.ofReal_pos.mpr hpos) ENNReal.ofReal_lt_top
    ((ENNReal.le_tsum index).trans hbound)
  simp only [ENNReal.rpow_eq_pow] at hle ⊢
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hpos.le (by norm_num), ← Real.sqrt_eq_rpow,
    div_eq_mul_inv] at hle
  exact hle

private lemma ofReal_coarseRate_mul_inv (high : ℤ) :
    ENNReal.ofReal (coarseRate high) * (ENNReal.ofReal (weightRoot high))⁻¹ =
      coarseCoeff high := by
  rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (weightRoot_pos high)]

private lemma ofReal_highRate_mul_inv_mul_inv (high low : ℤ) :
    ENNReal.ofReal (highRate low) * (ENNReal.ofReal (weightRoot high))⁻¹ *
      (ENNReal.ofReal (weightRoot low))⁻¹ = highCoeff high low := by
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (weightRoot_pos high),
    ← ENNReal.ofReal_div_of_pos (weightRoot_pos low), div_div,
    ← Real.sqrt_mul (verticalFrequencyWeight_zpow_pos high).le]

private lemma sum_coarseCoeff_le (last : ℤ) :
    ∑ high ∈ Finset.Icc 1 last, coarseCoeff high ≤ coarseSeries := by
  let positive : Set ℤ := {high | 0 < high}
  calc
    _ = ∑ high ∈ Finset.Icc 1 last, positive.indicator coarseCoeff high :=
      Finset.sum_congr rfl fun high hhigh ↦
        (Set.indicator_of_mem (show high ∈ positive from
          Int.lt_of_add_one_le (Finset.mem_Icc.mp hhigh).1) coarseCoeff).symm
    _ ≤ ∑' high, positive.indicator coarseCoeff high := ENNReal.sum_le_tsum _
    _ = _ := (tsum_subtype positive coarseCoeff).symm

private lemma sum_highCoeff_le (last offset : ℤ) (hoffset : 0 ≤ offset) :
    (∑ high ∈ Finset.Icc 1 last,
      ∑ low ∈ Finset.Icc (high / 3 + 1) (high - offset), highCoeff high low) ≤ highSeries := by
  let pairs : Set (ℤ × ℤ) := {pair | 0 < pair.1 ∧ pair.1 / 3 < pair.2 ∧ pair.2 ≤ pair.1}
  let coeff : ℤ × ℤ → ℝ≥0∞ := fun pair ↦ highCoeff pair.1 pair.2
  calc
    _ = ∑ high ∈ Finset.Icc 1 last, ∑ low ∈ Finset.Icc (high / 3 + 1) (high - offset),
        pairs.indicator coeff (high, low) := by
      refine Finset.sum_congr rfl fun high hhigh ↦ Finset.sum_congr rfl fun low hlow ↦ ?_
      have hh := Finset.mem_Icc.mp hhigh
      have hl := Finset.mem_Icc.mp hlow
      exact (Set.indicator_of_mem (show (high, low) ∈ pairs from
        ⟨by omega, by omega, by omega⟩) coeff).symm
    _ ≤ ∑' high : ℤ, ∑' low : ℤ, pairs.indicator coeff (high, low) :=
      (Finset.sum_le_sum fun _ _ ↦ ENNReal.sum_le_tsum _).trans (ENNReal.sum_le_tsum _)
    _ = _ := by rw [← ENNReal.tsum_prod, ← tsum_subtype]; rfl

private lemma isBounded_preimage_neg {window : Set ℝ} (hwindow : Bornology.IsBounded window) :
    Bornology.IsBounded {coord : ℝ | -coord ∈ window} := by
  obtain ⟨diam, hdiam⟩ := Metric.isBounded_iff.mp hwindow
  exact Metric.isBounded_iff.mpr ⟨diam, fun first hfirst second hsecond ↦
    (dist_neg_neg first second).symm.trans_le (hdiam hfirst hsecond)⟩

private abbrev complexify (input : ℝ × ℝ → ℝ) : ℝ × ℝ → ℂ := fun point ↦ input point

private noncomputable abbrev commonZeros (left right : ℝ × ℝ → ℂ) : Set (ℝ × ℝ) :=
  {line | shearProjection left line = 0 ∧ shearProjection right line = 0}

private lemma memLp_complexify {input : ℝ × ℝ → ℝ} {exponent : ℝ≥0∞}
    (hinput : MemLp input exponent volume) : MemLp (complexify input) exponent volume :=
  hinput.continuousLinearMap_comp (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)

private lemma lintegral_commonZeros_congr {left right left' right' : ℝ × ℝ → ℂ}
    (shift : ℝ) (hleft : left =ᵐ[volume] left') (hright : right =ᵐ[volume] right') :
    (∫⁻ line in commonZeros left right,
      ‖shearProjectionDoubleDifference shift left right line‖ₑ) =
    ∫⁻ line in commonZeros left' right',
      ‖shearProjectionDoubleDifference shift left' right' line‖ₑ := by
  have hset : commonZeros left right =ᵐ[volume] commonZeros left' right' := by
    filter_upwards [shearProjection_congr_ae hleft, shearProjection_congr_ae hright]
      with line hl hr
    change (shearProjection left line = 0 ∧ shearProjection right line = 0) =
      (shearProjection left' line = 0 ∧ shearProjection right' line = 0)
    rw [hl, hr]
  rw [Measure.restrict_congr_set hset]
  exact lintegral_congr_ae (ae_restrict_of_ae
    ((shearProjectionDoubleDifference_congr_ae shift hleft hright).mono
      fun _ h ↦ congrArg (fun value : ℂ ↦ ‖value‖ₑ) h))

private lemma lintegral_commonZeros_le_of_unit {upper : ℝ} {constant : ℝ≥0∞}
    (hunit : ∀ {leftWindow rightWindow : Set ℝ},
      Bornology.IsBounded leftWindow → Bornology.IsBounded rightWindow →
      IsSeparated leftWindow rightWindow 1 upper →
      ∀ {left right : ℝ × ℝ → ℝ},
        MemLp left 1 volume → MemLp left 2 volume →
        MemLp right 1 volume → MemLp right 2 volume →
        (∀ᵐ point ∂volume, 0 ≤ left point) → (∀ᵐ point ∂volume, 0 ≤ right point) →
        HorizontallySupported (complexify left) leftWindow →
        HorizontallySupported (complexify right) rightWindow →
        (∫⁻ line in commonZeros (complexify left) (complexify right),
          ‖shearProjectionDoubleDifference 1 (complexify left) (complexify right) line‖ₑ) ≤
          constant * energyRoot (complexify left) * energyRoot (complexify right))
    {leftWindow rightWindow : Set ℝ} (hleftBounded : Bornology.IsBounded leftWindow)
    (hrightBounded : Bornology.IsBounded rightWindow) {shift scale : ℝ}
    (hshift : 0 < shift) (hscale : 0 < scale)
    (hsep : IsSeparated leftWindow rightWindow scale (upper * scale))
    {left right : ℝ × ℝ → ℝ} (hleft1 : MemLp left 1 volume) (hleft2 : MemLp left 2 volume)
    (hright1 : MemLp right 1 volume) (hright2 : MemLp right 2 volume)
    (hleftNonneg : ∀ᵐ point ∂volume, 0 ≤ left point)
    (hrightNonneg : ∀ᵐ point ∂volume, 0 ≤ right point)
    (hleftSupp : HorizontallySupported (complexify left) leftWindow)
    (hrightSupp : HorizontallySupported (complexify right) rightWindow) :
    (∫⁻ line in commonZeros (complexify left) (complexify right),
      ‖shearProjectionDoubleDifference shift (complexify left) (complexify right) line‖ₑ) ≤
      constant * ENNReal.ofReal shift *
        (verticalEnergy shift scale (complexify left)).rpow (1 / 2) *
        (verticalEnergy shift scale (complexify right)).rpow (1 / 2) := by
  let leftRep := hleft1.aestronglyMeasurable.mk left
  let rightRep := hright1.aestronglyMeasurable.mk right
  have hleftEq : left =ᵐ[volume] leftRep := hleft1.aestronglyMeasurable.ae_eq_mk
  have hrightEq : right =ᵐ[volume] rightRep := hright1.aestronglyMeasurable.ae_eq_mk
  have hleftComplexEq : complexify left =ᵐ[volume] complexify leftRep :=
    hleftEq.mono fun _ h ↦ congrArg Complex.ofReal h
  have hrightComplexEq : complexify right =ᵐ[volume] complexify rightRep :=
    hrightEq.mono fun _ h ↦ congrArg Complex.ofReal h
  have hleftMeas : Measurable (complexify leftRep) := Complex.continuous_ofReal.measurable.comp
    hleft1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hrightMeas : Measurable (complexify rightRep) := Complex.continuous_ofReal.measurable.comp
    hright1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let rescale (point : ℝ × ℝ) := (scale * point.1 + 0, shift / scale * point.2 + 0)
  have hvertical (input : ℝ × ℝ → ℝ) :
      complexify (input ∘ rescale) = verticalRescale 0 scale shift (complexify input) := by
    funext point
    simp [complexify, rescale, verticalRescale]
  have hqmp : Measure.QuasiMeasurePreserving rescale volume volume :=
    Measure.quasiMeasurePreserving_volume_prod_affine hscale (div_pos hshift hscale) 0
      (measurable_const : Measurable fun _ : ℝ ↦ (0 : ℝ))
  have hmem {input : ℝ × ℝ → ℝ} {exponent : ℝ≥0∞} (hinput : MemLp input exponent volume) :
      MemLp (input ∘ rescale) exponent volume :=
    hinput.comp_volume_prod_affine hscale (div_pos hshift hscale) 0
      (measurable_const : Measurable fun _ : ℝ ↦ (0 : ℝ))
  have hbounded {window : Set ℝ} (hwindow : Bornology.IsBounded window) :
      Bornology.IsBounded ((fun coord ↦ 0 + scale * coord) ⁻¹' window) := by
    obtain ⟨diam, hdiam⟩ := Metric.isBounded_iff.mp hwindow
    refine Metric.isBounded_iff.mpr ⟨diam / scale, fun first hfirst second hsecond ↦ ?_⟩
    have hd : dist (0 + scale * first) (0 + scale * second) ≤ diam := hdiam hfirst hsecond
    rw [Real.dist_eq, show 0 + scale * first - (0 + scale * second) = scale * (first - second) by
      ring, abs_mul, abs_of_pos hscale] at hd
    simpa only [Real.dist_eq] using (le_div_iff₀' hscale).mpr hd
  have hleftRepSupp : HorizontallySupported (complexify leftRep) leftWindow := by
    filter_upwards [hleftSupp, hleftComplexEq] with point hs he
    simpa only [← he] using hs
  have hrightRepSupp : HorizontallySupported (complexify rightRep) rightWindow := by
    filter_upwards [hrightSupp, hrightComplexEq] with point hs he
    simpa only [← he] using hs
  have hleftRepNonneg : ∀ᵐ point ∂volume, 0 ≤ leftRep point := by
    filter_upwards [hleftNonneg, hleftEq] with point hn he
    simpa only [← he] using hn
  have hrightRepNonneg : ∀ᵐ point ∂volume, 0 ≤ rightRep point := by
    filter_upwards [hrightNonneg, hrightEq] with point hn he
    simpa only [← he] using hn
  have hbound := hunit (hbounded hleftBounded) (hbounded hrightBounded)
    (IsSeparated.preimage_affine hscale (by simpa only [one_mul] using hsep))
    (hmem (hleft1.ae_eq hleftEq)) (hmem (hleft2.ae_eq hleftEq))
    (hmem (hright1.ae_eq hrightEq)) (hmem (hright2.ae_eq hrightEq))
    (hqmp.ae hleftRepNonneg) (hqmp.ae hrightRepNonneg)
    (by rw [hvertical]; exact hleftRepSupp.rescale hscale hshift 0)
    (by rw [hvertical]; exact hrightRepSupp.rescale hscale hshift 0)
  rw [hvertical leftRep, hvertical rightRep] at hbound
  have henergyLeft := verticalEnergy_rescale hscale hshift 0 (complexify leftRep)
    (memLp_complexify (hleft1.ae_eq hleftEq))
  have henergyRight := verticalEnergy_rescale hscale hshift 0 (complexify rightRep)
    (memLp_complexify (hright1.ae_eq hrightEq))
  have hscaleFactor : ENNReal.ofReal (shift ^ 2) *
      (ENNReal.ofReal shift⁻¹).rpow (1 / 2) * (ENNReal.ofReal shift⁻¹).rpow (1 / 2) =
        ENNReal.ofReal shift := by
    simp only [ENNReal.rpow_eq_pow, mul_assoc]
    rw [← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
    norm_num only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    rw [← ENNReal.ofReal_mul (sq_nonneg shift)]
    congr 1
    field_simp
  rw [lintegral_commonZeros_congr shift hleftComplexEq hrightComplexEq,
    lintegral_enorm_shearProjectionDoubleDifference_rescale hscale hshift 0 hleftMeas hrightMeas]
  refine (mul_le_mul_right hbound _).trans_eq ?_
  simp only [energyRoot, henergyLeft, henergyRight, ENNReal.rpow_eq_pow,
    ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  rw [← verticalEnergy_congr_ae shift scale hleftComplexEq,
    ← verticalEnergy_congr_ae shift scale hrightComplexEq, ← hscaleFactor]
  simp only [ENNReal.rpow_eq_pow]
  ac_rfl

private theorem exists_lintegral_commonZeros_unit_le (upper : ℝ) :
    ∃ constant : ℝ≥0∞, constant < ⊤ ∧
      ∀ {leftWindow rightWindow : Set ℝ},
        Bornology.IsBounded leftWindow → Bornology.IsBounded rightWindow →
        IsSeparated leftWindow rightWindow 1 upper →
        ∀ {left right : ℝ × ℝ → ℝ},
          MemLp left 1 volume → MemLp left 2 volume →
          MemLp right 1 volume → MemLp right 2 volume →
          (∀ᵐ point ∂volume, 0 ≤ left point) → (∀ᵐ point ∂volume, 0 ≤ right point) →
          HorizontallySupported (complexify left) leftWindow →
          HorizontallySupported (complexify right) rightWindow →
          (∫⁻ line in commonZeros (complexify left) (complexify right),
            ‖shearProjectionDoubleDifference 1 (complexify left) (complexify right) line‖ₑ) ≤
            constant * energyRoot (complexify left) * energyRoot (complexify right) := by
  classical
  let bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let cutoff : ℝ → ℝ := bump
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cutoff := bump.contDiff
  have hsupp : Function.support cutoff ⊆ Icc (-2) 2 := by
    change Function.support bump ⊆ _
    rw [bump.support_eq]
    intro coord hcoord
    have hdist : |coord| < 2 := by simpa [Metric.mem_ball, Real.dist_eq, bump] using hcoord
    obtain ⟨hl, hr⟩ := abs_lt.mp hdist
    exact ⟨hl.le, hr.le⟩
  have hone : EqOn cutoff (fun _ ↦ 1) (Icc (-1) 1) := by
    intro coord hcoord
    exact bump.one_of_mem_closedBall (by
      simpa [Metric.mem_closedBall, Real.dist_eq, bump] using abs_le.mpr hcoord)
  obtain ⟨weightConst, hweightConst, hW7⟩ :=
    tsum_eLpNorm_verticalFrequencyCutoff_sub_sq_mul_weight_le cutoff hsmooth hsupp hone
  obtain ⟨lowConst, hlowConst, hlow⟩ :=
    lintegral_norm_shearProjectionDoubleDifference_verticalFrequencyCutoff_le
      upper cutoff hsmooth hsupp hone
  obtain ⟨coarseConst, hcoarseConst, hcoarse⟩ :=
    lintegral_norm_shearProjectionDoubleDifference_cutoff_le_of_shearProjection_eq_zero
      upper cutoff hsmooth hsupp hone
  obtain ⟨highConst, hhighConst, hhigh⟩ :=
    lintegral_norm_shearProjectionDoubleDifference_le_of_high_bands upper
  let rootConst := weightConst.rpow (1 / 2)
  have hrootConst : rootConst < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hweightConst.ne
  let coarseBound := coarseConst * rootConst * coarseSeries
  let highBound := highConst * rootConst * rootConst * highSeries
  have hcoarseBound : coarseBound < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top hcoarseConst hrootConst)
    tsum_ofReal_zpow_div_three_mul_rpow_div_sqrt_verticalFrequencyWeight_lt_top
  have hhighBound : highBound < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hhighConst hrootConst) hrootConst)
    tsum_ofReal_zpow_rpow_div_sqrt_verticalFrequencyWeight_mul_lt_top
  refine ⟨lowConst + (coarseBound + coarseBound + highBound + highBound),
    ENNReal.add_lt_top.mpr ⟨hlowConst, ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hcoarseBound, hcoarseBound⟩,
        hhighBound⟩, hhighBound⟩⟩, ?_⟩
  have hcutMem {input : ℝ × ℝ → ℂ} (hinput1 : MemLp input 1 volume)
      (hinput2 : MemLp input 2 volume) (index : ℤ) :
      MemLp (verticalFrequencyCutoff cutoff (dyadicRadius index) input) 2 volume :=
    memLp_verticalFrequencyCutoff hsmooth.continuous hsupp (zpow_pos two_pos _) hinput1 hinput2
  have hbandMem {input : ℝ × ℝ → ℂ} (hinput1 : MemLp input 1 volume)
      (hinput2 : MemLp input 2 volume) (index : ℤ) : MemLp (band cutoff input index) 2 volume :=
    (hcutMem hinput1 hinput2 index).sub (hcutMem hinput1 hinput2 (index - 1))
  have hcoarseTerm {leftWindow rightWindow : Set ℝ}
      (hlb : Bornology.IsBounded leftWindow) (hrb : Bornology.IsBounded rightWindow)
      (hsep : IsSeparated leftWindow rightWindow 1 upper) {left right : ℝ × ℝ → ℝ}
      (hl1 : MemLp left 1 volume) (hl2 : MemLp left 2 volume)
      (hr1 : MemLp right 1 volume) (hr2 : MemLp right 2 volume)
      (hn : ∀ᵐ point ∂volume, 0 ≤ right point)
      (hls : HorizontallySupported (complexify left) leftWindow)
      (hrs : HorizontallySupported (complexify right) rightWindow) (high : ℤ) (hh : 0 < high) :
      (∫⁻ line in commonZeros (complexify left) (complexify right),
        ‖shearProjectionDoubleDifference 1 (band cutoff (complexify left) high)
          (verticalFrequencyCutoff cutoff (dyadicRadius (high / 3)) (complexify right)) line‖ₑ) ≤
        (coarseConst * rootConst * energyRoot (complexify left) *
          energyRoot (complexify right)) * coarseCoeff high := by
    have hthird : 0 ≤ high / 3 := Int.ediv_nonneg hh.le (by norm_num)
    have hbound := hcoarse hlb hrb hsep
      (horizontallySupported_verticalFrequencyCutoff_sub cutoff high hls)
      hrs (hbandMem (memLp_complexify hl1) (memLp_complexify hl2) high) hr1 hr2 hn
      (one_le_zpow₀ one_le_two hthird)
      (zpow_le_zpow_right₀ one_le_two (show high / 3 ≤ high by omega))
      (verticallyBandLimited_verticalFrequencyCutoff_sub hsmooth.continuous hsupp hone
        (memLp_complexify hl1) (memLp_complexify hl2) high)
    refine (lintegral_mono_set (show commonZeros (complexify left) (complexify right) ⊆
      {line | shearProjection (complexify right) line = 0} from fun _ hline ↦ hline.2)).trans
      (hbound.trans ?_)
    calc
      _ ≤ coarseConst * ENNReal.ofReal (coarseRate high) *
          (rootConst * energyRoot (complexify left) * (ENNReal.ofReal (weightRoot high))⁻¹) *
          energyRoot (complexify right) := by
        gcongr
        exact eLpNorm_band_le (hW7 _ (memLp_complexify hl1) (memLp_complexify hl2)) high
      _ = _ := by rw [← ofReal_coarseRate_mul_inv]; ac_rfl
  have hhighTerm {leftWindow rightWindow : Set ℝ}
      (hrb : Bornology.IsBounded rightWindow)
      (hsep : IsSeparated leftWindow rightWindow 1 upper) {left right : ℝ × ℝ → ℝ}
      (hl1 : MemLp left 1 volume) (hl2 : MemLp left 2 volume)
      (hr1 : MemLp right 1 volume) (hr2 : MemLp right 2 volume)
      (hls : HorizontallySupported (complexify left) leftWindow)
      (hrs : HorizontallySupported (complexify right) rightWindow) {high low : ℤ}
      (hh : 0 < high) (hlo : high / 3 < low) (hlh : low ≤ high) :
      (∫⁻ line in commonZeros (complexify left) (complexify right),
        ‖shearProjectionDoubleDifference 1 (band cutoff (complexify left) high)
          (band cutoff (complexify right) low) line‖ₑ) ≤
        (highConst * rootConst * rootConst * energyRoot (complexify left) *
          energyRoot (complexify right)) * highCoeff high low := by
    have hthird : 0 ≤ high / 3 := Int.ediv_nonneg hh.le (by norm_num)
    have hlpos : 0 ≤ low := by omega
    have hcube : dyadicRadius high ≤ dyadicRadius low ^ 3 := by
      calc
        _ ≤ dyadicRadius (low * 3) := zpow_le_zpow_right₀ one_le_two (by omega)
        _ = _ := by
          change (2 : ℝ) ^ (low * ((3 : ℕ) : ℤ)) = ((2 : ℝ) ^ low) ^ 3
          rw [zpow_mul, zpow_natCast]
    have hbound := hhigh hrb hsep
      (horizontallySupported_verticalFrequencyCutoff_sub cutoff high hls)
      (horizontallySupported_verticalFrequencyCutoff_sub cutoff low hrs)
      (hbandMem (memLp_complexify hl1) (memLp_complexify hl2) high)
      (hbandMem (memLp_complexify hr1) (memLp_complexify hr2) low)
      (one_le_zpow₀ one_le_two hlpos) (zpow_le_zpow_right₀ one_le_two hlh) hcube
      (verticallyBandLimited_verticalFrequencyCutoff_sub hsmooth.continuous hsupp hone
        (memLp_complexify hl1) (memLp_complexify hl2) high)
      (verticallyBandLimited_verticalFrequencyCutoff_sub hsmooth.continuous hsupp hone
        (memLp_complexify hr1) (memLp_complexify hr2) low)
    refine (setLIntegral_le_lintegral _ _).trans (hbound.trans ?_)
    calc
      _ ≤ highConst * ENNReal.ofReal (highRate low) *
          (rootConst * energyRoot (complexify left) * (ENNReal.ofReal (weightRoot high))⁻¹) *
          (rootConst * energyRoot (complexify right) * (ENNReal.ofReal (weightRoot low))⁻¹) := by
        gcongr
        · exact eLpNorm_band_le (hW7 _ (memLp_complexify hl1) (memLp_complexify hl2)) high
        · exact eLpNorm_band_le (hW7 _ (memLp_complexify hr1) (memLp_complexify hr2)) low
      _ = _ := by rw [← ofReal_highRate_mul_inv_mul_inv]; ac_rfl
  intro leftWindow rightWindow hlb hrb hsep left right hl1 hl2 hr1 hr2 hln hrn hls hrs
  let lines := commonZeros (complexify left) (complexify right)
  let mass (first second : ℝ × ℝ → ℂ) : ℝ≥0∞ :=
    ∫⁻ line in lines, ‖shearProjectionDoubleDifference 1 first second line‖ₑ
  let leftBand := band cutoff (complexify left)
  let rightBand := band cutoff (complexify right)
  let leftCut (index : ℤ) := verticalFrequencyCutoff cutoff (dyadicRadius index) (complexify left)
  let rightCut (index : ℤ) := verticalFrequencyCutoff cutoff (dyadicRadius index) (complexify right)
  let energy := energyRoot (complexify left) * energyRoot (complexify right)
  let coarseWeight := coarseConst * rootConst * energy
  let highWeight := highConst * rootConst * rootConst * energy
  have hcoarse₁ (high : ℤ) (hh : 0 < high) :
      mass (leftBand high) (rightCut (high / 3)) ≤ coarseWeight * coarseCoeff high := by
    simpa only [coarseWeight, energy, mul_assoc] using hcoarseTerm hlb hrb hsep hl1 hl2 hr1 hr2 hrn
      hls hrs high hh
  have hhigh₁ (high low : ℤ) (hh : 0 < high) (hlo : high / 3 < low) (hlh : low ≤ high) :
      mass (leftBand high) (rightBand low) ≤ highWeight * highCoeff high low := by
    simpa only [highWeight, energy, mul_assoc] using
      hhighTerm hrb hsep hl1 hl2 hr1 hr2 hls hrs hh hlo hlh
  have hreflectCut (input : ℝ × ℝ → ℝ) (index : ℤ) :
      verticalFrequencyCutoff cutoff (dyadicRadius index)
          (complexify (input ∘ horizontalReflection)) =
        verticalFrequencyCutoff cutoff (dyadicRadius index) (complexify input) ∘
          horizontalReflection :=
    funext (verticalFrequencyCutoff_comp_horizontalReflection cutoff (dyadicRadius index)
      (complexify input))
  have hreflectBand (input : ℝ × ℝ → ℝ) (index : ℤ) :
      band cutoff (complexify (input ∘ horizontalReflection)) index =
        band cutoff (complexify input) index ∘ horizontalReflection := by
    change (verticalFrequencyCutoff cutoff (dyadicRadius index) _ -
      verticalFrequencyCutoff cutoff (dyadicRadius (index - 1)) _) = _
    rw [hreflectCut, hreflectCut]
    rfl
  have hreflectEnergy (input : ℝ × ℝ → ℝ) :
      energyRoot (complexify (input ∘ horizontalReflection)) = energyRoot (complexify input) := by
    change (verticalEnergy 1 1 (complexify input ∘ horizontalReflection)).rpow (1 / 2) = _
    rw [verticalEnergy_comp_horizontalReflection]
  have hcoarse₂ (high : ℤ) (hh : 0 < high) :
      mass (leftCut (high / 3)) (rightBand high) ≤ coarseWeight * coarseCoeff high := by
    have h := hcoarseTerm (isBounded_preimage_neg hrb) (isBounded_preimage_neg hlb) hsep.neg_swap
      (hr1.comp_measurePreserving measurePreserving_horizontalReflection)
      (hr2.comp_measurePreserving measurePreserving_horizontalReflection)
      (hl1.comp_measurePreserving measurePreserving_horizontalReflection)
      (hl2.comp_measurePreserving measurePreserving_horizontalReflection)
      (measurePreserving_horizontalReflection.quasiMeasurePreserving.ae hln)
      hrs.comp_horizontalReflection hls.comp_horizontalReflection high hh
    rw [hreflectBand, hreflectCut] at h
    change (∫⁻ line in commonZeros (complexify right ∘ horizontalReflection)
      (complexify left ∘ horizontalReflection), ‖shearProjectionDoubleDifference 1
        (rightBand high ∘ horizontalReflection)
        (leftCut (high / 3) ∘ horizontalReflection) line‖ₑ) ≤ _ at h
    rw [lintegral_enorm_shearProjectionDoubleDifference_comp_horizontalReflection] at h
    simpa only [coarseWeight, energy, hreflectEnergy,
      mul_left_comm, mul_comm, mul_assoc] using h
  have hhigh₂ (high low : ℤ) (hh : 0 < high) (hlo : high / 3 < low) (hlh : low ≤ high) :
      mass (leftBand low) (rightBand high) ≤ highWeight * highCoeff high low := by
    have h := hhighTerm (isBounded_preimage_neg hlb) hsep.neg_swap
      (hr1.comp_measurePreserving measurePreserving_horizontalReflection)
      (hr2.comp_measurePreserving measurePreserving_horizontalReflection)
      (hl1.comp_measurePreserving measurePreserving_horizontalReflection)
      (hl2.comp_measurePreserving measurePreserving_horizontalReflection)
      hrs.comp_horizontalReflection hls.comp_horizontalReflection hh hlo hlh
    rw [hreflectBand, hreflectBand] at h
    change (∫⁻ line in commonZeros (complexify right ∘ horizontalReflection)
      (complexify left ∘ horizontalReflection), ‖shearProjectionDoubleDifference 1
        (rightBand high ∘ horizontalReflection) (leftBand low ∘ horizontalReflection) line‖ₑ) ≤
          _ at h
    rw [lintegral_enorm_shearProjectionDoubleDifference_comp_horizontalReflection] at h
    simpa only [highWeight, energy, hreflectEnergy,
      mul_left_comm, mul_comm, mul_assoc] using h
  have hlow₀ : mass (leftCut 0) (rightCut 0) ≤ lowConst * energy := by
    have h := hlow hlb hrb hsep hls hrs (memLp_complexify hl1) (memLp_complexify hl2)
      (memLp_complexify hr1) (memLp_complexify hr2)
    calc
      mass (leftCut 0) (rightCut 0) ≤ ∫⁻ line : ℝ × ℝ,
          ‖shearProjectionDoubleDifference 1 (leftCut 0) (rightCut 0) line‖ₑ :=
        setLIntegral_le_lintegral lines _
      _ ≤ lowConst * energy := by
        simpa only [leftCut, rightCut, dyadicRadius, zpow_zero, energy, energyRoot, mul_assoc]
          using h
  have hfinite (last : ℕ) : mass (leftCut last) (rightCut last) ≤
      (lowConst + (coarseBound + coarseBound + highBound + highBound)) * energy := by
    let indices := Finset.Icc (1 : ℤ) (last : ℤ)
    have htel := lintegral_enorm_shearProjectionDoubleDifference_verticalFrequencyCutoff_restrict_le
      hsmooth.continuous hsupp 1 lines (memLp_complexify hl1) (memLp_complexify hl2)
      (memLp_complexify hr1) (memLp_complexify hr2) hlb hrb hls hrs last
    change mass (leftCut last) (rightCut last) ≤ mass (leftCut 0) (rightCut 0) +
      ∑ high ∈ indices,
        (mass (leftBand high) (rightCut (high / 3)) + mass (leftCut (high / 3)) (rightBand high) +
          (∑ low ∈ Finset.Icc (high / 3 + 1) high, mass (leftBand high) (rightBand low)) +
          (∑ low ∈ Finset.Icc (high / 3 + 1) (high - 1),
            mass (leftBand low) (rightBand high))) at htel
    have hsum : (∑ high ∈ indices,
        (mass (leftBand high) (rightCut (high / 3)) + mass (leftCut (high / 3)) (rightBand high) +
          (∑ low ∈ Finset.Icc (high / 3 + 1) high, mass (leftBand high) (rightBand low)) +
          (∑ low ∈ Finset.Icc (high / 3 + 1) (high - 1), mass (leftBand low) (rightBand high)))) ≤
        (coarseBound + coarseBound + highBound + highBound) * energy := by
      calc
        _ ≤ ∑ high ∈ indices,
            (coarseWeight * coarseCoeff high + coarseWeight * coarseCoeff high +
              (∑ low ∈ Finset.Icc (high / 3 + 1) high, highWeight * highCoeff high low) +
              (∑ low ∈ Finset.Icc (high / 3 + 1) (high - 1), highWeight * highCoeff high low)) := by
          refine Finset.sum_le_sum fun high hindex ↦ ?_
          have hh : 0 < high := by linarith [(Finset.mem_Icc.mp hindex).1]
          have hfirst := hcoarse₁ high hh
          have hsecond := hcoarse₂ high hh
          refine add_le_add (add_le_add (add_le_add hfirst hsecond) (Finset.sum_le_sum ?_))
            (Finset.sum_le_sum ?_)
          · intro low hmem
            have hpair := Finset.mem_Icc.mp hmem
            exact hhigh₁ high low hh (by omega) hpair.2
          · intro low hmem
            have hpair := Finset.mem_Icc.mp hmem
            exact hhigh₂ high low hh (by omega) (by omega)
        _ ≤ coarseWeight * coarseSeries + coarseWeight * coarseSeries +
            highWeight * highSeries + highWeight * highSeries := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          exact add_le_add (add_le_add (add_le_add
            (mul_le_mul_right (sum_coarseCoeff_le last) _)
            (mul_le_mul_right (sum_coarseCoeff_le last) _))
            (mul_le_mul_right (by simpa only [sub_zero] using sum_highCoeff_le last 0 le_rfl) _))
            (mul_le_mul_right (sum_highCoeff_le last 1 zero_le_one) _)
        _ = _ := by dsimp only [coarseBound, highBound, coarseWeight, highWeight]; ring
    simpa only [add_mul] using htel.trans (add_le_add hlow₀ hsum)
  have hlimit := lintegral_enorm_shearProjectionDoubleDifference_restrict_le_of_tendsto
    (fun index : ℕ ↦ hcutMem (memLp_complexify hl1) (memLp_complexify hl2) index)
    (fun index : ℕ ↦ hcutMem (memLp_complexify hr1) (memLp_complexify hr2) index)
    (memLp_complexify hl2) (memLp_complexify hr2) hlb hrb
    (fun _ ↦ horizontallySupported_verticalFrequencyCutoff cutoff _ hls)
    (fun _ ↦ horizontallySupported_verticalFrequencyCutoff cutoff _ hrs) hls hrs
    ((tendsto_eLpNorm_verticalFrequencyCutoff_sub_atTop hsmooth.continuous hsupp hone
      (memLp_complexify hl1) (memLp_complexify hl2)).comp tendsto_natCast_atTop_atTop)
    ((tendsto_eLpNorm_verticalFrequencyCutoff_sub_atTop hsmooth.continuous hsupp hone
      (memLp_complexify hr1) (memLp_complexify hr2)).comp tendsto_natCast_atTop_atTop) hfinite
  simpa only [energy, mul_assoc] using hlimit

theorem lintegral_norm_shearProjectionDoubleDifference_le_of_shearProjection_eq_zero
    (upper : ℝ) : ∃ constant : ℝ≥0∞, constant < (∞ : ℝ≥0∞) ∧
      ∀ {leftWindow rightWindow : Set ℝ},
        Bornology.IsBounded leftWindow → Bornology.IsBounded rightWindow →
        ∀ {shift scale : ℝ}, 0 < shift → 0 < scale →
          IsSeparated leftWindow rightWindow scale (upper * scale) →
          ∀ {left right : ℝ × ℝ → ℝ},
            MemLp left 1 volume → MemLp left 2 volume →
            MemLp right 1 volume → MemLp right 2 volume →
            (∀ᵐ point : ℝ × ℝ ∂volume, 0 ≤ left point) →
            (∀ᵐ point : ℝ × ℝ ∂volume, 0 ≤ right point) →
            let complexLeft : ℝ × ℝ → ℂ := fun point ↦ left point
            let complexRight : ℝ × ℝ → ℂ := fun point ↦ right point
            HorizontallySupported complexLeft leftWindow →
            HorizontallySupported complexRight rightWindow →
            (∫⁻ line in {line | shearProjection complexLeft line = 0 ∧
                shearProjection complexRight line = 0},
              ‖shearProjectionDoubleDifference shift complexLeft complexRight line‖ₑ) ≤
              constant * ENNReal.ofReal shift *
                (verticalEnergy shift scale complexLeft).rpow (1 / 2) *
                (verticalEnergy shift scale complexRight).rpow (1 / 2) := by
  obtain ⟨constant, hconst, hunit⟩ := exists_lintegral_commonZeros_unit_le upper
  exact ⟨constant, hconst, lintegral_commonZeros_le_of_unit hunit⟩

end Erdos352
