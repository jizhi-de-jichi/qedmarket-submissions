/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.ShearProjection.Defs
public import Erdos352.Analysis.Fourier.VerticalSpectrum
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Erdos352.Analysis.Fourier.ShearProjection.Bilinearity
import Erdos352.Analysis.Fourier.ShearProjection.Congruence
import Erdos352.Analysis.Fourier.ShearProjection.LocalIntegrability
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Instances.ENNReal.Lemmas

public section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal

namespace Erdos352

theorem tendsto_lintegral_enorm_shearProjectionDoubleDifference_sub_restrict
    (shift : ℝ) {leftApprox rightApprox : ℕ → ℝ × ℝ → ℂ} {left right : ℝ × ℝ → ℂ}
    (hleftApprox : ∀ index, MemLp (leftApprox index) 2 volume)
    (hrightApprox : ∀ index, MemLp (rightApprox index) 2 volume)
    (hleft : MemLp left 2 volume) (hright : MemLp right 2 volume)
    {leftWindow rightWindow : Set ℝ}
    (hleftBounded : Bornology.IsBounded leftWindow)
    (hrightBounded : Bornology.IsBounded rightWindow)
    (hleftApproxSupp : ∀ index, HorizontallySupported (leftApprox index) leftWindow)
    (hrightApproxSupp : ∀ index, HorizontallySupported (rightApprox index) rightWindow)
    (hleftSupp : HorizontallySupported left leftWindow)
    (hrightSupp : HorizontallySupported right rightWindow)
    (hleftTendsto : Tendsto (fun index ↦ eLpNorm (leftApprox index - left) 2 volume)
      atTop (𝓝 0))
    (hrightTendsto : Tendsto (fun index ↦ eLpNorm (rightApprox index - right) 2 volume)
      atTop (𝓝 0))
    {slopes : Set ℝ} (hslopes : volume slopes ≠ ⊤) :
    Tendsto (fun index ↦ ∫⁻ line in Prod.fst ⁻¹' slopes,
      ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line -
        shearProjectionDoubleDifference shift left right line‖ₑ) atTop (𝓝 0) := by
  obtain ⟨radius, _, hleftSub, hrightSub⟩ :=
    exists_closedIcc_subset_pair hleftBounded hrightBounded
  let interval : Set ℝ := Icc (-radius) radius
  have hintervalMeas : MeasurableSet interval := measurableSet_Icc
  have hintervalFin : volume interval ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hgapBound : ∀ x ∈ interval, ∀ z ∈ interval, |z - x| ≤ 2 * radius := by
    intro x hx z hz
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hz.1, hz.2]
  let stripFactor : ℝ≥0∞ :=
    4 * volume slopes * ENNReal.ofReal (2 * radius) * (volume interval).rpow (1 / 2) *
      (volume interval).rpow (1 / 2)
  have hstripFactorLt : stripFactor < ⊤ := by
    have hslopesLt : volume slopes < ⊤ := hslopes.lt_top
    have hinterLt : (volume interval).rpow (1 / 2) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) hintervalFin
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hslopesLt) ENNReal.ofReal_lt_top)
        hinterLt)
      hinterLt
  have hstripLe {f g : ℝ × ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
      (hfSupp : HorizontallySupported f interval) (hgSupp : HorizontallySupported g interval) :
      (∫⁻ line in Prod.fst ⁻¹' slopes,
        ‖shearProjectionDoubleDifference shift f g line‖ₑ) ≤
        stripFactor * eLpNorm f 2 volume * eLpNorm g 2 volume := by
    let fRep : ℝ × ℝ → ℂ := (Prod.fst ⁻¹' interval).indicator f
    let gRep : ℝ × ℝ → ℂ := (Prod.fst ⁻¹' interval).indicator g
    have hfAe : f =ᵐ[volume] fRep := hfSupp.ae_eq_indicator
    have hgAe : g =ᵐ[volume] gRep := hgSupp.ae_eq_indicator
    have hcongr :
        (∫⁻ line in Prod.fst ⁻¹' slopes,
          ‖shearProjectionDoubleDifference shift f g line‖ₑ) =
        ∫⁻ line in Prod.fst ⁻¹' slopes,
          ‖shearProjectionDoubleDifference shift fRep gRep line‖ₑ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (shearProjectionDoubleDifference_congr_ae shift hfAe hgAe)]
        with line hline
      rw [hline]
    rw [hcongr]
    have hle := lintegral_enorm_shearProjectionDoubleDifference_restrict_le
      (hf.ae_eq hfAe) (hg.ae_eq hgAe) hintervalMeas hintervalMeas
      Set.support_indicator_subset Set.support_indicator_subset hgapBound shift slopes
    rwa [eLpNorm_congr_ae hfAe.symm, eLpNorm_congr_ae hgAe.symm] at hle
  have herrorBound (index : ℕ) :
      (∫⁻ line in Prod.fst ⁻¹' slopes,
        ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line -
          shearProjectionDoubleDifference shift left right line‖ₑ) ≤
        stripFactor * eLpNorm (leftApprox index) 2 volume *
            eLpNorm (rightApprox index - right) 2 volume +
          stripFactor * eLpNorm (leftApprox index - left) 2 volume *
            eLpNorm right 2 volume := by
    have hsubRight := shearProjectionDoubleDifference_sub_right_ae_of_horizontallySupported
      shift (hleftApprox index) (hrightApprox index) hright hleftBounded hrightBounded
      (hleftApproxSupp index) (hrightApproxSupp index) hrightSupp
    have hsubLeft := shearProjectionDoubleDifference_sub_left_ae_of_horizontallySupported
      shift (hleftApprox index) hleft hright hleftBounded hrightBounded
      (hleftApproxSupp index) hleftSupp hrightSupp
    have hpointAe :
        ∀ᵐ line ∂(volume : Measure (ℝ × ℝ)).restrict (Prod.fst ⁻¹' slopes),
          ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line -
            shearProjectionDoubleDifference shift left right line‖ₑ ≤
          ‖shearProjectionDoubleDifference shift (leftApprox index)
              (rightApprox index - right) line‖ₑ +
            ‖shearProjectionDoubleDifference shift (leftApprox index - left)
              right line‖ₑ := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hsubRight, hsubLeft] with line hsr hsl
      calc
        ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line -
            shearProjectionDoubleDifference shift left right line‖ₑ
          = ‖(shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index)
                line -
              shearProjectionDoubleDifference shift (leftApprox index) right line) +
              (shearProjectionDoubleDifference shift (leftApprox index) right line -
              shearProjectionDoubleDifference shift left right line)‖ₑ := by
            rw [sub_add_sub_cancel]
        _ ≤ ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index)
                line -
              shearProjectionDoubleDifference shift (leftApprox index) right line‖ₑ +
            ‖shearProjectionDoubleDifference shift (leftApprox index) right line -
              shearProjectionDoubleDifference shift left right line‖ₑ := enorm_add_le _ _
        _ = ‖shearProjectionDoubleDifference shift (leftApprox index)
                (rightApprox index - right) line‖ₑ +
            ‖shearProjectionDoubleDifference shift (leftApprox index - left)
                right line‖ₑ := by
            rw [← Pi.sub_apply, ← Pi.sub_apply, ← hsr, ← hsl]
    have hrightDiffMem : MemLp (rightApprox index - right) 2 volume :=
      (hrightApprox index).sub hright
    have hleftDiffMem : MemLp (leftApprox index - left) 2 volume :=
      (hleftApprox index).sub hleft
    have hmeasRightTerm :
        AEMeasurable (fun line ↦ ‖shearProjectionDoubleDifference shift (leftApprox index)
          (rightApprox index - right) line‖ₑ)
          ((volume : Measure (ℝ × ℝ)).restrict (Prod.fst ⁻¹' slopes)) :=
      (aestronglyMeasurable_shearProjectionDoubleDifference shift
        (hleftApprox index).aestronglyMeasurable
        hrightDiffMem.aestronglyMeasurable).enorm.restrict
    have hterm1 := hstripLe (hleftApprox index) hrightDiffMem
      ((hleftApproxSupp index).mono hleftSub)
      (((hrightApproxSupp index).sub hrightSupp).mono hrightSub)
    have hterm2 := hstripLe hleftDiffMem hright
      (((hleftApproxSupp index).sub hleftSupp).mono hleftSub)
      (hrightSupp.mono hrightSub)
    calc
      (∫⁻ line in Prod.fst ⁻¹' slopes,
        ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line -
          shearProjectionDoubleDifference shift left right line‖ₑ)
        ≤ ∫⁻ line in Prod.fst ⁻¹' slopes,
            (‖shearProjectionDoubleDifference shift (leftApprox index)
                (rightApprox index - right) line‖ₑ +
              ‖shearProjectionDoubleDifference shift (leftApprox index - left)
                right line‖ₑ) := lintegral_mono_ae hpointAe
      _ = (∫⁻ line in Prod.fst ⁻¹' slopes,
            ‖shearProjectionDoubleDifference shift (leftApprox index)
              (rightApprox index - right) line‖ₑ) +
          (∫⁻ line in Prod.fst ⁻¹' slopes,
            ‖shearProjectionDoubleDifference shift (leftApprox index - left)
              right line‖ₑ) := lintegral_add_left' hmeasRightTerm _
      _ ≤ stripFactor * eLpNorm (leftApprox index) 2 volume *
            eLpNorm (rightApprox index - right) 2 volume +
          stripFactor * eLpNorm (leftApprox index - left) 2 volume *
            eLpNorm right 2 volume := add_le_add hterm1 hterm2
  have hleftNormBound : ∀ᶠ index in atTop,
      eLpNorm (leftApprox index) 2 volume ≤ 1 + eLpNorm left 2 volume := by
    filter_upwards [hleftTendsto.eventually (eventually_le_nhds (by norm_num : (0 : ℝ≥0∞) < 1))]
      with index hsmall
    calc
      eLpNorm (leftApprox index) 2 volume
        = eLpNorm ((leftApprox index - left) + left) 2 volume := by
          simp only [sub_add_cancel]
      _ ≤ eLpNorm (leftApprox index - left) 2 volume + eLpNorm left 2 volume :=
          eLpNorm_add_le ((hleftApprox index).sub hleft).aestronglyMeasurable
            hleft.aestronglyMeasurable (by norm_num)
      _ ≤ 1 + eLpNorm left 2 volume := add_le_add hsmall le_rfl
  let leftBound : ℝ≥0∞ := stripFactor * (1 + eLpNorm left 2 volume)
  let rightBound : ℝ≥0∞ := stripFactor * eLpNorm right 2 volume
  have hleftBoundLt : leftBound < ⊤ :=
    ENNReal.mul_lt_top hstripFactorLt (ENNReal.add_lt_top.mpr ⟨by norm_num, hleft.eLpNorm_lt_top⟩)
  have hrightBoundLt : rightBound < ⊤ :=
    ENNReal.mul_lt_top hstripFactorLt hright.eLpNorm_lt_top
  have hboundTendsto :
      Tendsto (fun index ↦ leftBound * eLpNorm (rightApprox index - right) 2 volume +
        rightBound * eLpNorm (leftApprox index - left) 2 volume) atTop (𝓝 0) := by
    have h1 : Tendsto (fun index ↦ leftBound * eLpNorm (rightApprox index - right) 2 volume)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hrightTendsto (Or.inr hleftBoundLt.ne)
    have h2 : Tendsto (fun index ↦ rightBound * eLpNorm (leftApprox index - left) 2 volume)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hleftTendsto (Or.inr hrightBoundLt.ne)
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hboundTendsto
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hleftNormBound] with index hnorm
  refine (herrorBound index).trans (add_le_add ?_ ?_)
  · dsimp only [leftBound]
    gcongr
  · dsimp only [rightBound]
    rw [mul_assoc, mul_comm (eLpNorm (leftApprox index - left) 2 volume), ← mul_assoc]

theorem lintegral_enorm_shearProjectionDoubleDifference_restrict_le_of_tendsto
    {shift : ℝ} {leftApprox rightApprox : ℕ → ℝ × ℝ → ℂ} {left right : ℝ × ℝ → ℂ}
    (hleftApprox : ∀ index, MemLp (leftApprox index) 2 volume)
    (hrightApprox : ∀ index, MemLp (rightApprox index) 2 volume)
    (hleft : MemLp left 2 volume) (hright : MemLp right 2 volume)
    {leftWindow rightWindow : Set ℝ}
    (hleftBounded : Bornology.IsBounded leftWindow)
    (hrightBounded : Bornology.IsBounded rightWindow)
    (hleftApproxSupp : ∀ index, HorizontallySupported (leftApprox index) leftWindow)
    (hrightApproxSupp : ∀ index, HorizontallySupported (rightApprox index) rightWindow)
    (hleftSupp : HorizontallySupported left leftWindow)
    (hrightSupp : HorizontallySupported right rightWindow)
    (hleftTendsto : Tendsto (fun index ↦ eLpNorm (leftApprox index - left) 2 volume)
      atTop (𝓝 0))
    (hrightTendsto : Tendsto (fun index ↦ eLpNorm (rightApprox index - right) 2 volume)
      atTop (𝓝 0))
    {lines : Set (ℝ × ℝ)} {bound : ℝ≥0∞}
    (hbound : ∀ index, (∫⁻ line in lines,
      ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line‖ₑ) ≤
        bound) :
    (∫⁻ line in lines, ‖shearProjectionDoubleDifference shift left right line‖ₑ) ≤ bound := by
  let strip (stripIndex : ℕ) : Set (ℝ × ℝ) := Prod.fst ⁻¹' Icc (-(stripIndex : ℝ)) stripIndex
  have hstripMeas (stripIndex : ℕ) : MeasurableSet (strip stripIndex) :=
    measurable_fst measurableSet_Icc
  have hlimitMeas : AEMeasurable
      (fun line ↦ ‖shearProjectionDoubleDifference shift left right line‖ₑ)
      ((volume : Measure (ℝ × ℝ)).restrict lines) :=
    (aestronglyMeasurable_shearProjectionDoubleDifference shift
      hleft.aestronglyMeasurable hright.aestronglyMeasurable).enorm.restrict
  let trunc (stripIndex : ℕ) (line : ℝ × ℝ) : ℝ≥0∞ :=
    (strip stripIndex).indicator
      (fun l ↦ ‖shearProjectionDoubleDifference shift left right l‖ₑ) line
  have htruncMeas (stripIndex : ℕ) :
      AEMeasurable (trunc stripIndex) ((volume : Measure (ℝ × ℝ)).restrict lines) :=
    hlimitMeas.indicator (hstripMeas stripIndex)
  have htruncMono : Monotone trunc := by
    intro i j hij line
    dsimp only [trunc]
    refine indicator_le_indicator_of_subset (fun p hp ↦ ?_) (fun _ ↦ zero_le) line
    have hijR : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    exact ⟨(neg_le_neg hijR).trans hp.1, hp.2.trans hijR⟩
  have htruncSup (line : ℝ × ℝ) :
      (⨆ stripIndex : ℕ, trunc stripIndex line) =
        ‖shearProjectionDoubleDifference shift left right line‖ₑ := by
    refine le_antisymm (iSup_le fun stripIndex ↦ indicator_le_self _ _ _) ?_
    obtain ⟨stripIndex, hstripIndex⟩ := exists_nat_ge |line.1|
    have hmem : line ∈ strip stripIndex := abs_le.mp hstripIndex
    calc
      ‖shearProjectionDoubleDifference shift left right line‖ₑ
        = trunc stripIndex line := by
          dsimp only [trunc]
          rw [indicator_of_mem hmem]
      _ ≤ ⨆ k : ℕ, trunc k line := le_iSup (fun k ↦ trunc k line) stripIndex
  have hexhaust :
      (∫⁻ line in lines, ‖shearProjectionDoubleDifference shift left right line‖ₑ) =
        ⨆ stripIndex : ℕ,
          ∫⁻ line in strip stripIndex,
            ‖shearProjectionDoubleDifference shift left right line‖ₑ
              ∂((volume : Measure (ℝ × ℝ)).restrict lines) := by
    calc
      (∫⁻ line in lines, ‖shearProjectionDoubleDifference shift left right line‖ₑ)
        = ∫⁻ line, (⨆ stripIndex : ℕ, trunc stripIndex line)
            ∂((volume : Measure (ℝ × ℝ)).restrict lines) := by
          simp_rw [htruncSup]
      _ = ⨆ stripIndex : ℕ, ∫⁻ line, trunc stripIndex line
            ∂((volume : Measure (ℝ × ℝ)).restrict lines) :=
          lintegral_iSup' htruncMeas (ae_of_all _ fun line i j hij ↦ htruncMono hij line)
      _ = ⨆ stripIndex : ℕ,
            ∫⁻ line in strip stripIndex,
              ‖shearProjectionDoubleDifference shift left right line‖ₑ
                ∂((volume : Measure (ℝ × ℝ)).restrict lines) := by
          congr 1
          ext stripIndex
          dsimp only [trunc]
          exact lintegral_indicator (hstripMeas stripIndex) _
  rw [hexhaust]
  refine iSup_le fun stripIndex ↦ ?_
  have hslopesFin : volume (Icc (-(stripIndex : ℝ)) stripIndex) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have herrTendsto := tendsto_lintegral_enorm_shearProjectionDoubleDifference_sub_restrict
    shift hleftApprox hrightApprox hleft hright hleftBounded hrightBounded
    hleftApproxSupp hrightApproxSupp hleftSupp hrightSupp hleftTendsto hrightTendsto hslopesFin
  let err (index : ℕ) : ℝ≥0∞ :=
    ∫⁻ line in strip stripIndex,
      ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line -
        shearProjectionDoubleDifference shift left right line‖ₑ
  have hstripBound (index : ℕ) :
      (∫⁻ line in strip stripIndex,
        ‖shearProjectionDoubleDifference shift left right line‖ₑ
          ∂((volume : Measure (ℝ × ℝ)).restrict lines)) ≤ bound + err index := by
    have happroxMeas :
        AEMeasurable (fun line ↦ ‖shearProjectionDoubleDifference shift (leftApprox index)
          (rightApprox index) line‖ₑ)
          (((volume : Measure (ℝ × ℝ)).restrict lines).restrict (strip stripIndex)) :=
      (aestronglyMeasurable_shearProjectionDoubleDifference shift
        (hleftApprox index).aestronglyMeasurable
        (hrightApprox index).aestronglyMeasurable).enorm.restrict.restrict
    have htri (line : ℝ × ℝ) :
        ‖shearProjectionDoubleDifference shift left right line‖ₑ ≤
          ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line‖ₑ +
            ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line -
              shearProjectionDoubleDifference shift left right line‖ₑ := by
      calc
        ‖shearProjectionDoubleDifference shift left right line‖ₑ
          = ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line -
              (shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line -
                shearProjectionDoubleDifference shift left right line)‖ₑ := by
            rw [sub_sub_cancel]
        _ ≤ ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line‖ₑ +
              ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line -
                shearProjectionDoubleDifference shift left right line‖ₑ := enorm_sub_le
    have h1 :
        (∫⁻ line in strip stripIndex,
          ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line‖ₑ
            ∂((volume : Measure (ℝ × ℝ)).restrict lines)) ≤ bound :=
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hbound index)
    have h2 :
        (∫⁻ line in strip stripIndex,
          ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line -
            shearProjectionDoubleDifference shift left right line‖ₑ
            ∂((volume : Measure (ℝ × ℝ)).restrict lines)) ≤ err index := by
      rw [Measure.restrict_comm (hstripMeas stripIndex)]
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    calc
      (∫⁻ line in strip stripIndex,
        ‖shearProjectionDoubleDifference shift left right line‖ₑ
          ∂((volume : Measure (ℝ × ℝ)).restrict lines))
        ≤ ∫⁻ line in strip stripIndex,
            (‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line‖ₑ +
              ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line -
                shearProjectionDoubleDifference shift left right line‖ₑ)
              ∂((volume : Measure (ℝ × ℝ)).restrict lines) := lintegral_mono htri
      _ = (∫⁻ line in strip stripIndex,
            ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line‖ₑ
              ∂((volume : Measure (ℝ × ℝ)).restrict lines)) +
          (∫⁻ line in strip stripIndex,
            ‖shearProjectionDoubleDifference shift (leftApprox index) (rightApprox index) line -
              shearProjectionDoubleDifference shift left right line‖ₑ
              ∂((volume : Measure (ℝ × ℝ)).restrict lines)) := lintegral_add_left' happroxMeas _
      _ ≤ bound + err index := add_le_add h1 h2
  have hsumTendsto : Tendsto (fun index ↦ bound + err index) atTop (𝓝 bound) := by
    simpa only [add_zero] using herrTendsto.const_add bound
  exact ge_of_tendsto' hsumTendsto hstripBound

end Erdos352
