/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.ShearProjection.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Erdos352.Analysis.Fourier.ShearProjection.Congruence
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

public section

open scoped ENNReal
open MeasureTheory MeasureTheory.Measure Set

namespace Erdos352

private lemma lintegral_section_enorm_le {input : ℝ × ℝ → ℂ} (hinput : Measurable input)
    (window : Set ℝ) :
    (∫⁻ coord in window,
        (∫⁻ ord : ℝ, ‖input (coord, ord)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤
      (volume window).rpow (1 / 2) * eLpNorm input 2 volume := by
  let sec : ℝ → ℝ≥0∞ := fun coord ↦ (∫⁻ ord : ℝ, ‖input (coord, ord)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  have hsecMeas : Measurable sec :=
    ((hinput.enorm.pow_const 2).lintegral_prod_right').pow_const (1 / 2)
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hholder : (∫⁻ coord in window, sec coord * (1 : ℝ≥0∞)) ≤
      (∫⁻ coord in window, sec coord ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∫⁻ _ in window, (1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    simpa only [Pi.mul_apply, one_div] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict window) hpq
        hsecMeas.aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  have hsecSq : (∫⁻ coord in window, sec coord ^ (2 : ℝ)) ≤
      ∫⁻ point : ℝ × ℝ, ‖input point‖ₑ ^ (2 : ℝ) := by
    have hpow : ∀ coord : ℝ, sec coord ^ (2 : ℝ) = ∫⁻ ord : ℝ, ‖input (coord, ord)‖ₑ ^ (2 : ℝ) := by
      intro coord
      dsimp only [sec]
      rw [← ENNReal.rpow_mul]
      norm_num
    simp_rw [hpow]
    calc
      (∫⁻ coord in window, ∫⁻ ord : ℝ, ‖input (coord, ord)‖ₑ ^ (2 : ℝ))
        ≤ ∫⁻ coord : ℝ, ∫⁻ ord : ℝ, ‖input (coord, ord)‖ₑ ^ (2 : ℝ) :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ point : ℝ × ℝ, ‖input point‖ₑ ^ (2 : ℝ) := by
          rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ (hinput.enorm.pow_const 2).aemeasurable]
  have hnorm : (∫⁻ point : ℝ × ℝ, ‖input point‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      eLpNorm input 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    norm_num
  have hwin : (∫⁻ _ in window, (1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      (volume window).rpow (1 / 2) := by
    simp only [ENNReal.one_rpow, setLIntegral_one, ENNReal.rpow_eq_pow]
  calc
    (∫⁻ coord in window, sec coord)
      = ∫⁻ coord in window, sec coord * (1 : ℝ≥0∞) := by simp only [mul_one]
    _ ≤ (∫⁻ coord in window, sec coord ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫⁻ _ in window, (1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hholder
    _ ≤ eLpNorm input 2 volume * (volume window).rpow (1 / 2) := by
        rw [← hnorm, hwin]
        gcongr
    _ = (volume window).rpow (1 / 2) * eLpNorm input 2 volume := mul_comm _ _

private noncomputable def shearProjectionDoubleDifferenceIntegrand (shift : ℝ)
    (left right : ℝ × ℝ → ℂ) (line coords : ℝ × ℝ) : ℂ :=
  let gap := coords.2 - coords.1
  let ordLeft := line.2 + line.1 * coords.1
  let ordRight := line.2 + line.1 * coords.2
  (gap : ℂ) * (left (coords.1, ordLeft - shift / gap) - left (coords.1, ordLeft)) *
    (right (coords.2, ordRight - shift / gap) - right (coords.2, ordRight))

private lemma measurable_shearProjectionDoubleDifferenceIntegrand (shift : ℝ)
    {left right : ℝ × ℝ → ℂ} (hleft : Measurable left) (hright : Measurable right) :
    Measurable (Function.uncurry (shearProjectionDoubleDifferenceIntegrand shift left right)) := by
  have hgap : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.2 - p.2.1 :=
    (measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd)
  have hshiftGap : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ shift / (p.2.2 - p.2.1) :=
    measurable_const.div hgap
  have hordL : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.2 + p.1.1 * p.2.1 :=
    (measurable_snd.comp measurable_fst).add
      ((measurable_fst.comp measurable_fst).mul (measurable_fst.comp measurable_snd))
  have hordR : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.2 + p.1.1 * p.2.2 :=
    (measurable_snd.comp measurable_fst).add
      ((measurable_fst.comp measurable_fst).mul (measurable_snd.comp measurable_snd))
  have hL1 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      left (p.2.1, p.1.2 + p.1.1 * p.2.1 - shift / (p.2.2 - p.2.1)) :=
    hleft.comp ((measurable_fst.comp measurable_snd).prodMk (hordL.sub hshiftGap))
  have hL2 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      left (p.2.1, p.1.2 + p.1.1 * p.2.1) :=
    hleft.comp ((measurable_fst.comp measurable_snd).prodMk hordL)
  have hR1 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      right (p.2.2, p.1.2 + p.1.1 * p.2.2 - shift / (p.2.2 - p.2.1)) :=
    hright.comp ((measurable_snd.comp measurable_snd).prodMk (hordR.sub hshiftGap))
  have hR2 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      right (p.2.2, p.1.2 + p.1.1 * p.2.2) :=
    hright.comp ((measurable_snd.comp measurable_snd).prodMk hordR)
  exact ((Complex.continuous_ofReal.measurable.comp hgap).mul (hL1.sub hL2)).mul (hR1.sub hR2)

theorem aestronglyMeasurable_shearProjectionDoubleDifference (shift : ℝ)
    {left right : ℝ × ℝ → ℂ} (hleft : AEStronglyMeasurable left volume)
    (hright : AEStronglyMeasurable right volume) :
    AEStronglyMeasurable (shearProjectionDoubleDifference shift left right) volume := by
  have hmeas := measurable_shearProjectionDoubleDifferenceIntegrand shift
    hleft.stronglyMeasurable_mk.measurable hright.stronglyMeasurable_mk.measurable
  have hrep : StronglyMeasurable
      (shearProjectionDoubleDifference shift (hleft.mk left) (hright.mk right)) :=
    hmeas.stronglyMeasurable.integral_prod_right'
  have hcongr := shearProjectionDoubleDifference_congr_ae shift hleft.ae_eq_mk hright.ae_eq_mk
  exact hrep.aestronglyMeasurable.congr hcongr.symm

private lemma exists_measurable_rep {input : ℝ × ℝ → ℂ} (hinput : MemLp input 2 volume)
    {window : Set ℝ} (hwindow : MeasurableSet window)
    (hsupport : Function.support input ⊆ Prod.fst ⁻¹' window) :
    ∃ rep : ℝ × ℝ → ℂ, Measurable rep ∧ Function.support rep ⊆ Prod.fst ⁻¹' window ∧
      input =ᵐ[volume] rep := by
  let rep : ℝ × ℝ → ℂ := (Prod.fst ⁻¹' window).indicator (hinput.aestronglyMeasurable.mk input)
  refine ⟨rep, hinput.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator
    (measurable_fst hwindow), Set.support_indicator_subset, ?_⟩
  filter_upwards [hinput.aestronglyMeasurable.ae_eq_mk] with point hpoint
  dsimp only [rep]
  by_cases hmem : point.1 ∈ window
  · rw [hpoint, indicator_of_mem (mem_preimage.mpr hmem)]
  · have hzero : input point = 0 := by
      by_contra hne
      exact hmem (hsupport (Function.mem_support.mpr hne))
    rw [hzero, indicator_of_notMem (mem_preimage.not.mpr hmem)]

private lemma lintegral_lintegral_enorm_shearProjectionDoubleDifference_restrict_le_of_measurable
    {left right : ℝ × ℝ → ℂ} (hleftMeas : Measurable left) (hrightMeas : Measurable right)
    {leftWindow rightWindow : Set ℝ} (hleftWindow : MeasurableSet leftWindow)
    (hrightWindow : MeasurableSet rightWindow)
    (hleftSupport : Function.support left ⊆ Prod.fst ⁻¹' leftWindow)
    (hrightSupport : Function.support right ⊆ Prod.fst ⁻¹' rightWindow)
    {bound : ℝ} (hbound : ∀ x ∈ leftWindow, ∀ z ∈ rightWindow, |z - x| ≤ bound)
    (shift : ℝ) (slopes : Set ℝ) :
    (∫⁻ line in Prod.fst ⁻¹' slopes, ∫⁻ coords : ℝ × ℝ,
        ‖shearProjectionDoubleDifferenceIntegrand shift left right line coords‖ₑ) ≤
      4 * volume slopes * ENNReal.ofReal bound * (volume leftWindow).rpow (1 / 2) *
        (volume rightWindow).rpow (1 / 2) * eLpNorm left 2 volume * eLpNorm right 2 volume := by
  let term (δ₁ δ₂ : ℝ → ℝ) (line coords : ℝ × ℝ) : ℝ≥0∞ :=
    ‖left (coords.1, line.2 + line.1 * coords.1 + δ₁ (coords.2 - coords.1))‖ₑ *
      ‖right (coords.2, line.2 + line.1 * coords.2 + δ₂ (coords.2 - coords.1))‖ₑ
  let leftSec : ℝ → ℝ≥0∞ := fun x ↦ (∫⁻ y : ℝ, ‖left (x, y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  let rightSec : ℝ → ℝ≥0∞ := fun z ↦ (∫⁻ w : ℝ, ‖right (z, w)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  have hleftSecMeas : Measurable leftSec :=
    ((hleftMeas.enorm.pow_const 2).lintegral_prod_right').pow_const (1 / 2)
  have hrightSecMeas : Measurable rightSec :=
    ((hrightMeas.enorm.pow_const 2).lintegral_prod_right').pow_const (1 / 2)
  have htermMeas (δ₁ δ₂ : ℝ → ℝ) (hδ₁ : Measurable δ₁) (hδ₂ : Measurable δ₂) :
      Measurable (Function.uncurry (term δ₁ δ₂)) := by
    have hgap : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.2 - p.2.1 :=
      (measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd)
    have hL : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (p.2.1, p.1.2 + p.1.1 * p.2.1 + δ₁ (p.2.2 - p.2.1)) :=
      (measurable_fst.comp measurable_snd).prodMk
        (((measurable_snd.comp measurable_fst).add
          ((measurable_fst.comp measurable_fst).mul (measurable_fst.comp measurable_snd))).add
          (hδ₁.comp hgap))
    have hR : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (p.2.2, p.1.2 + p.1.1 * p.2.2 + δ₂ (p.2.2 - p.2.1)) :=
      (measurable_snd.comp measurable_snd).prodMk
        (((measurable_snd.comp measurable_fst).add
          ((measurable_fst.comp measurable_fst).mul (measurable_snd.comp measurable_snd))).add
          (hδ₂.comp hgap))
    exact (hleftMeas.comp hL).enorm.mul (hrightMeas.comp hR).enorm
  have htermBound (δ₁ δ₂ : ℝ → ℝ) (hδ₁ : Measurable δ₁) (hδ₂ : Measurable δ₂) :
      (∫⁻ line in Prod.fst ⁻¹' slopes, ∫⁻ coords in leftWindow ×ˢ rightWindow,
          term δ₁ δ₂ line coords) ≤
        volume slopes * (volume leftWindow).rpow (1 / 2) * (volume rightWindow).rpow (1 / 2) *
          eLpNorm left 2 volume * eLpNorm right 2 volume := by
    have hswap : (∫⁻ line in Prod.fst ⁻¹' slopes, ∫⁻ coords in leftWindow ×ˢ rightWindow,
          term δ₁ δ₂ line coords) =
        ∫⁻ coords in leftWindow ×ˢ rightWindow, ∫⁻ line in Prod.fst ⁻¹' slopes,
          term δ₁ δ₂ line coords :=
      lintegral_lintegral_swap (htermMeas δ₁ δ₂ hδ₁ hδ₂).aemeasurable
    have hlineBound (coords : ℝ × ℝ) :
        (∫⁻ line in Prod.fst ⁻¹' slopes, term δ₁ δ₂ line coords) ≤
          volume slopes * (leftSec coords.1 * rightSec coords.2) := by
      have hpre : (Prod.fst ⁻¹' slopes : Set (ℝ × ℝ)) = slopes ×ˢ univ := by
        ext p
        simp only [mem_preimage, mem_prod, mem_univ, and_true]
      have hcoordTermMeas : Measurable fun line : ℝ × ℝ ↦ term δ₁ δ₂ line coords :=
        (htermMeas δ₁ δ₂ hδ₁ hδ₂).comp (measurable_id.prodMk measurable_const)
      rw [hpre, Measure.volume_eq_prod ℝ ℝ, setLIntegral_prod _ hcoordTermMeas.aemeasurable]
      have hmBound (m : ℝ) :
          (∫⁻ b : ℝ, term δ₁ δ₂ (m, b) coords) ≤ leftSec coords.1 * rightSec coords.2 := by
        have h1 : Measurable fun b : ℝ ↦
            ‖left (coords.1, b + m * coords.1 + δ₁ (coords.2 - coords.1))‖ₑ :=
          (hleftMeas.comp (measurable_const.prodMk
            ((measurable_id.add_const _).add_const _))).enorm
        have h2 : Measurable fun b : ℝ ↦
            ‖right (coords.2, b + m * coords.2 + δ₂ (coords.2 - coords.1))‖ₑ :=
          (hrightMeas.comp (measurable_const.prodMk
            ((measurable_id.add_const _).add_const _))).enorm
        have hpq : (2 : ℝ).HolderConjugate 2 :=
          Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
        have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
          h1.aemeasurable h2.aemeasurable
        have hLtrans : (∫⁻ b : ℝ, ‖left (coords.1, b + m * coords.1 + δ₁ (coords.2 - coords.1))‖ₑ ^
              (2 : ℝ)) =
            ∫⁻ y : ℝ, ‖left (coords.1, y)‖ₑ ^ (2 : ℝ) := by
          simpa only [add_assoc] using lintegral_add_right_eq_self
            (fun y : ℝ ↦ ‖left (coords.1, y)‖ₑ ^ (2 : ℝ))
            (m * coords.1 + δ₁ (coords.2 - coords.1))
        have hRtrans : (∫⁻ b : ℝ, ‖right (coords.2, b + m * coords.2 + δ₂ (coords.2 - coords.1))‖ₑ ^
              (2 : ℝ)) =
            ∫⁻ w : ℝ, ‖right (coords.2, w)‖ₑ ^ (2 : ℝ) := by
          simpa only [add_assoc] using lintegral_add_right_eq_self
            (fun w : ℝ ↦ ‖right (coords.2, w)‖ₑ ^ (2 : ℝ))
            (m * coords.2 + δ₂ (coords.2 - coords.1))
        calc
          (∫⁻ b : ℝ, term δ₁ δ₂ (m, b) coords)
            ≤ (∫⁻ b : ℝ, ‖left (coords.1, b + m * coords.1 + δ₁ (coords.2 - coords.1))‖ₑ ^
                  (2 : ℝ)) ^ (1 / 2 : ℝ) *
                (∫⁻ b : ℝ, ‖right (coords.2, b + m * coords.2 + δ₂ (coords.2 - coords.1))‖ₑ ^
                  (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              simpa only [term, Pi.mul_apply, one_div] using hholder
          _ = leftSec coords.1 * rightSec coords.2 := by
              rw [hLtrans, hRtrans]
      calc
        (∫⁻ m in slopes, ∫⁻ b in univ, term δ₁ δ₂ (m, b) coords)
          = ∫⁻ m in slopes, ∫⁻ b : ℝ, term δ₁ δ₂ (m, b) coords := by
            simp only [Measure.restrict_univ]
        _ ≤ ∫⁻ _ in slopes, (leftSec coords.1 * rightSec coords.2) := lintegral_mono hmBound
        _ = volume slopes * (leftSec coords.1 * rightSec coords.2) := by
            rw [setLIntegral_const, mul_comm]
    have hprod : (∫⁻ coords in leftWindow ×ˢ rightWindow, leftSec coords.1 * rightSec coords.2) =
        (∫⁻ x in leftWindow, leftSec x) * (∫⁻ z in rightWindow, rightSec z) := by
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
        lintegral_prod_mul hleftSecMeas.aemeasurable hrightSecMeas.aemeasurable]
    have hsecL := lintegral_section_enorm_le hleftMeas leftWindow
    have hsecR := lintegral_section_enorm_le hrightMeas rightWindow
    calc
      (∫⁻ line in Prod.fst ⁻¹' slopes, ∫⁻ coords in leftWindow ×ˢ rightWindow,
          term δ₁ δ₂ line coords)
        = ∫⁻ coords in leftWindow ×ˢ rightWindow, ∫⁻ line in Prod.fst ⁻¹' slopes,
            term δ₁ δ₂ line coords := hswap
      _ ≤ ∫⁻ coords in leftWindow ×ˢ rightWindow,
            volume slopes * (leftSec coords.1 * rightSec coords.2) := lintegral_mono hlineBound
      _ = volume slopes *
            ∫⁻ coords in leftWindow ×ˢ rightWindow, leftSec coords.1 * rightSec coords.2 :=
          lintegral_const_mul _ (hleftSecMeas.comp measurable_fst |>.mul
            (hrightSecMeas.comp measurable_snd))
      _ = volume slopes *
            ((∫⁻ x in leftWindow, leftSec x) * (∫⁻ z in rightWindow, rightSec z)) := by
          rw [hprod]
      _ ≤ volume slopes * (((volume leftWindow).rpow (1 / 2) * eLpNorm left 2 volume) *
            ((volume rightWindow).rpow (1 / 2) * eLpNorm right 2 volume)) := by
          gcongr
      _ = volume slopes * (volume leftWindow).rpow (1 / 2) * (volume rightWindow).rpow (1 / 2) *
            eLpNorm left 2 volume * eLpNorm right 2 volume := by
          ring
  let δs : ℝ → ℝ := fun gap ↦ -(shift / gap)
  let δ₀ : ℝ → ℝ := fun _ ↦ 0
  have hδs : Measurable δs := (measurable_const.div measurable_id).neg
  have hδ₀ : Measurable δ₀ := measurable_const
  have hpointwise (line : ℝ × ℝ) :
      (∫⁻ coords : ℝ × ℝ,
          ‖shearProjectionDoubleDifferenceIntegrand shift left right line coords‖ₑ) ≤
        ENNReal.ofReal bound *
          ((∫⁻ coords in leftWindow ×ˢ rightWindow, term δs δs line coords) +
            (∫⁻ coords in leftWindow ×ˢ rightWindow, term δs δ₀ line coords) +
            (∫⁻ coords in leftWindow ×ˢ rightWindow, term δ₀ δs line coords) +
            (∫⁻ coords in leftWindow ×ˢ rightWindow, term δ₀ δ₀ line coords)) := by
    have hrestrict : (∫⁻ coords : ℝ × ℝ,
          ‖shearProjectionDoubleDifferenceIntegrand shift left right line coords‖ₑ) =
        ∫⁻ coords in leftWindow ×ˢ rightWindow,
          ‖shearProjectionDoubleDifferenceIntegrand shift left right line coords‖ₑ := by
      rw [← lintegral_indicator (hleftWindow.prod hrightWindow)]
      refine lintegral_congr fun coords ↦ ?_
      by_cases hmem : coords ∈ leftWindow ×ˢ rightWindow
      · rw [indicator_of_mem hmem]
      · rw [indicator_of_notMem hmem]
        have hzero : shearProjectionDoubleDifferenceIntegrand shift left right line coords = 0 := by
          dsimp only [shearProjectionDoubleDifferenceIntegrand]
          rcases not_and_or.mp hmem with hx | hz
          · have h1 : left (coords.1, line.2 + line.1 * coords.1 -
                shift / (coords.2 - coords.1)) = 0 := by
              by_contra hne
              have hsupp : (coords.1, line.2 + line.1 * coords.1 -
                  shift / (coords.2 - coords.1)) ∈ Prod.fst ⁻¹' leftWindow :=
                hleftSupport (Function.mem_support.mpr hne)
              exact hx hsupp
            have h2 : left (coords.1, line.2 + line.1 * coords.1) = 0 := by
              by_contra hne
              have hsupp : (coords.1, line.2 + line.1 * coords.1) ∈ Prod.fst ⁻¹' leftWindow :=
                hleftSupport (Function.mem_support.mpr hne)
              exact hx hsupp
            simp only [h1, h2, sub_self, mul_zero, zero_mul]
          · have h1 : right (coords.2, line.2 + line.1 * coords.2 -
                shift / (coords.2 - coords.1)) = 0 := by
              by_contra hne
              have hsupp : (coords.2, line.2 + line.1 * coords.2 -
                  shift / (coords.2 - coords.1)) ∈ Prod.fst ⁻¹' rightWindow :=
                hrightSupport (Function.mem_support.mpr hne)
              exact hz hsupp
            have h2 : right (coords.2, line.2 + line.1 * coords.2) = 0 := by
              by_contra hne
              have hsupp : (coords.2, line.2 + line.1 * coords.2) ∈ Prod.fst ⁻¹' rightWindow :=
                hrightSupport (Function.mem_support.mpr hne)
              exact hz hsupp
            simp only [h1, h2, sub_self, mul_zero]
        simp only [hzero, enorm_zero]
    have hcoordBound : ∀ᵐ coords ∂(volume : Measure (ℝ × ℝ)).restrict (leftWindow ×ˢ rightWindow),
        ‖shearProjectionDoubleDifferenceIntegrand shift left right line coords‖ₑ ≤
          ENNReal.ofReal bound *
            (term δs δs line coords + term δs δ₀ line coords +
              term δ₀ δs line coords + term δ₀ δ₀ line coords) := by
      refine (ae_restrict_iff' (hleftWindow.prod hrightWindow)).mpr
        (ae_of_all _ fun coords hmem ↦ ?_)
      rcases hmem with ⟨hx, hz⟩
      have hgap : ‖((coords.2 - coords.1 : ℝ) : ℂ)‖ₑ ≤ ENNReal.ofReal bound := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (hbound coords.1 hx coords.2 hz)
      have hL : ‖left (coords.1, line.2 + line.1 * coords.1 - shift / (coords.2 - coords.1)) -
          left (coords.1, line.2 + line.1 * coords.1)‖ₑ ≤
          ‖left (coords.1, line.2 + line.1 * coords.1 + δs (coords.2 - coords.1))‖ₑ +
            ‖left (coords.1, line.2 + line.1 * coords.1 + δ₀ (coords.2 - coords.1))‖ₑ := by
        simpa only [δs, δ₀, sub_eq_add_neg, add_zero] using enorm_sub_le
      have hR : ‖right (coords.2, line.2 + line.1 * coords.2 - shift / (coords.2 - coords.1)) -
          right (coords.2, line.2 + line.1 * coords.2)‖ₑ ≤
          ‖right (coords.2, line.2 + line.1 * coords.2 + δs (coords.2 - coords.1))‖ₑ +
            ‖right (coords.2, line.2 + line.1 * coords.2 + δ₀ (coords.2 - coords.1))‖ₑ := by
        simpa only [δs, δ₀, sub_eq_add_neg, add_zero] using enorm_sub_le
      calc
        ‖shearProjectionDoubleDifferenceIntegrand shift left right line coords‖ₑ
          = ‖((coords.2 - coords.1 : ℝ) : ℂ)‖ₑ *
              ‖left (coords.1, line.2 + line.1 * coords.1 - shift / (coords.2 - coords.1)) -
                left (coords.1, line.2 + line.1 * coords.1)‖ₑ *
              ‖right (coords.2, line.2 + line.1 * coords.2 - shift / (coords.2 - coords.1)) -
                right (coords.2, line.2 + line.1 * coords.2)‖ₑ := by
            dsimp only [shearProjectionDoubleDifferenceIntegrand]
            rw [enorm_mul, enorm_mul]
        _ ≤ ENNReal.ofReal bound *
              ((‖left (coords.1, line.2 + line.1 * coords.1 + δs (coords.2 - coords.1))‖ₑ +
                  ‖left (coords.1, line.2 + line.1 * coords.1 + δ₀ (coords.2 - coords.1))‖ₑ) *
                (‖right (coords.2, line.2 + line.1 * coords.2 + δs (coords.2 - coords.1))‖ₑ +
                  ‖right (coords.2, line.2 + line.1 * coords.2 + δ₀ (coords.2 - coords.1))‖ₑ)) := by
            rw [mul_assoc]
            gcongr
        _ = ENNReal.ofReal bound *
              (term δs δs line coords + term δs δ₀ line coords +
                term δ₀ δs line coords + term δ₀ δ₀ line coords) := by
            dsimp only [term]
            ring
    have hsplit : (∫⁻ coords in leftWindow ×ˢ rightWindow, ENNReal.ofReal bound *
          (term δs δs line coords + term δs δ₀ line coords +
            term δ₀ δs line coords + term δ₀ δ₀ line coords)) =
        ENNReal.ofReal bound *
          ((∫⁻ coords in leftWindow ×ˢ rightWindow, term δs δs line coords) +
            (∫⁻ coords in leftWindow ×ˢ rightWindow, term δs δ₀ line coords) +
            (∫⁻ coords in leftWindow ×ˢ rightWindow, term δ₀ δs line coords) +
            (∫⁻ coords in leftWindow ×ˢ rightWindow, term δ₀ δ₀ line coords)) := by
      have hm (δ₁ δ₂ : ℝ → ℝ) (hδ₁ : Measurable δ₁) (hδ₂ : Measurable δ₂) :
          Measurable fun coords ↦ term δ₁ δ₂ line coords :=
        (htermMeas δ₁ δ₂ hδ₁ hδ₂).comp (measurable_const.prodMk measurable_id)
      have hm1 := hm δs δs hδs hδs
      have hm2 := hm δs δ₀ hδs hδ₀
      have hm3 := hm δ₀ δs hδ₀ hδs
      have hm4 := hm δ₀ δ₀ hδ₀ hδ₀
      have hm12 : Measurable fun coords ↦
          term δs δs line coords + term δs δ₀ line coords := hm1.add hm2
      have hm123 : Measurable fun coords ↦
          term δs δs line coords + term δs δ₀ line coords + term δ₀ δs line coords := hm12.add hm3
      have hm1234 : Measurable fun coords ↦
          term δs δs line coords + term δs δ₀ line coords +
            term δ₀ δs line coords + term δ₀ δ₀ line coords := hm123.add hm4
      rw [lintegral_const_mul _ hm1234, lintegral_add_left hm123, lintegral_add_left hm12,
        lintegral_add_left hm1]
    calc
      (∫⁻ coords : ℝ × ℝ,
          ‖shearProjectionDoubleDifferenceIntegrand shift left right line coords‖ₑ)
        = ∫⁻ coords in leftWindow ×ˢ rightWindow,
            ‖shearProjectionDoubleDifferenceIntegrand shift left right line coords‖ₑ := hrestrict
      _ ≤ ∫⁻ coords in leftWindow ×ˢ rightWindow, ENNReal.ofReal bound *
            (term δs δs line coords + term δs δ₀ line coords +
              term δ₀ δs line coords + term δ₀ δ₀ line coords) := lintegral_mono_ae hcoordBound
      _ = _ := hsplit
  have hsumMeas (δ₁ δ₂ : ℝ → ℝ) (hδ₁ : Measurable δ₁) (hδ₂ : Measurable δ₂) :
      Measurable fun line : ℝ × ℝ ↦
        ∫⁻ coords in leftWindow ×ˢ rightWindow, term δ₁ δ₂ line coords :=
    (htermMeas δ₁ δ₂ hδ₁ hδ₂).lintegral_prod_right'
  have h1 := htermBound δs δs hδs hδs
  have h2 := htermBound δs δ₀ hδs hδ₀
  have h3 := htermBound δ₀ δs hδ₀ hδs
  have h4 := htermBound δ₀ δ₀ hδ₀ hδ₀
  have hm1 := hsumMeas δs δs hδs hδs
  have hm2 := hsumMeas δs δ₀ hδs hδ₀
  have hm3 := hsumMeas δ₀ δs hδ₀ hδs
  have hm4 := hsumMeas δ₀ δ₀ hδ₀ hδ₀
  have hm12 : Measurable fun line : ℝ × ℝ ↦
      (∫⁻ coords in leftWindow ×ˢ rightWindow, term δs δs line coords) +
        ∫⁻ coords in leftWindow ×ˢ rightWindow, term δs δ₀ line coords := hm1.add hm2
  have hm123 : Measurable fun line : ℝ × ℝ ↦
      (∫⁻ coords in leftWindow ×ˢ rightWindow, term δs δs line coords) +
        (∫⁻ coords in leftWindow ×ˢ rightWindow, term δs δ₀ line coords) +
        ∫⁻ coords in leftWindow ×ˢ rightWindow, term δ₀ δs line coords := hm12.add hm3
  have hm1234 : Measurable fun line : ℝ × ℝ ↦
      (∫⁻ coords in leftWindow ×ˢ rightWindow, term δs δs line coords) +
        (∫⁻ coords in leftWindow ×ˢ rightWindow, term δs δ₀ line coords) +
        (∫⁻ coords in leftWindow ×ˢ rightWindow, term δ₀ δs line coords) +
        ∫⁻ coords in leftWindow ×ˢ rightWindow, term δ₀ δ₀ line coords := hm123.add hm4
  calc
    (∫⁻ line in Prod.fst ⁻¹' slopes, ∫⁻ coords : ℝ × ℝ,
        ‖shearProjectionDoubleDifferenceIntegrand shift left right line coords‖ₑ)
      ≤ ∫⁻ line in Prod.fst ⁻¹' slopes, ENNReal.ofReal bound *
          ((∫⁻ coords in leftWindow ×ˢ rightWindow, term δs δs line coords) +
            (∫⁻ coords in leftWindow ×ˢ rightWindow, term δs δ₀ line coords) +
            (∫⁻ coords in leftWindow ×ˢ rightWindow, term δ₀ δs line coords) +
            (∫⁻ coords in leftWindow ×ˢ rightWindow, term δ₀ δ₀ line coords)) :=
        lintegral_mono hpointwise
    _ = ENNReal.ofReal bound *
          ((∫⁻ line in Prod.fst ⁻¹' slopes,
              ∫⁻ coords in leftWindow ×ˢ rightWindow, term δs δs line coords) +
            (∫⁻ line in Prod.fst ⁻¹' slopes,
              ∫⁻ coords in leftWindow ×ˢ rightWindow, term δs δ₀ line coords) +
            (∫⁻ line in Prod.fst ⁻¹' slopes,
              ∫⁻ coords in leftWindow ×ˢ rightWindow, term δ₀ δs line coords) +
            (∫⁻ line in Prod.fst ⁻¹' slopes,
              ∫⁻ coords in leftWindow ×ˢ rightWindow, term δ₀ δ₀ line coords)) := by
        rw [lintegral_const_mul _ hm1234, lintegral_add_left hm123, lintegral_add_left hm12,
          lintegral_add_left hm1]
    _ ≤ ENNReal.ofReal bound * (4 * (volume slopes * (volume leftWindow).rpow (1 / 2) *
          (volume rightWindow).rpow (1 / 2) * eLpNorm left 2 volume * eLpNorm right 2 volume)) := by
        have hfour : (∫⁻ line in Prod.fst ⁻¹' slopes,
              ∫⁻ coords in leftWindow ×ˢ rightWindow, term δs δs line coords) +
            (∫⁻ line in Prod.fst ⁻¹' slopes,
              ∫⁻ coords in leftWindow ×ˢ rightWindow, term δs δ₀ line coords) +
            (∫⁻ line in Prod.fst ⁻¹' slopes,
              ∫⁻ coords in leftWindow ×ˢ rightWindow, term δ₀ δs line coords) +
            (∫⁻ line in Prod.fst ⁻¹' slopes,
              ∫⁻ coords in leftWindow ×ˢ rightWindow, term δ₀ δ₀ line coords) ≤
            4 * (volume slopes * (volume leftWindow).rpow (1 / 2) *
              (volume rightWindow).rpow (1 / 2) * eLpNorm left 2 volume *
              eLpNorm right 2 volume) := by
          calc
            _ ≤ (volume slopes * (volume leftWindow).rpow (1 / 2) *
                  (volume rightWindow).rpow (1 / 2) * eLpNorm left 2 volume *
                  eLpNorm right 2 volume) +
                (volume slopes * (volume leftWindow).rpow (1 / 2) *
                  (volume rightWindow).rpow (1 / 2) * eLpNorm left 2 volume *
                  eLpNorm right 2 volume) +
                (volume slopes * (volume leftWindow).rpow (1 / 2) *
                  (volume rightWindow).rpow (1 / 2) * eLpNorm left 2 volume *
                  eLpNorm right 2 volume) +
                (volume slopes * (volume leftWindow).rpow (1 / 2) *
                  (volume rightWindow).rpow (1 / 2) * eLpNorm left 2 volume *
                  eLpNorm right 2 volume) := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
            _ = _ := by ring
        gcongr
    _ = 4 * volume slopes * ENNReal.ofReal bound * (volume leftWindow).rpow (1 / 2) *
          (volume rightWindow).rpow (1 / 2) * eLpNorm left 2 volume * eLpNorm right 2 volume := by
        ring

theorem lintegral_enorm_shearProjectionDoubleDifference_restrict_le
    {left right : ℝ × ℝ → ℂ} (hleft : MemLp left 2 volume) (hright : MemLp right 2 volume)
    {leftWindow rightWindow : Set ℝ} (hleftWindow : MeasurableSet leftWindow)
    (hrightWindow : MeasurableSet rightWindow)
    (hleftSupport : Function.support left ⊆ Prod.fst ⁻¹' leftWindow)
    (hrightSupport : Function.support right ⊆ Prod.fst ⁻¹' rightWindow)
    {bound : ℝ} (hbound : ∀ x ∈ leftWindow, ∀ z ∈ rightWindow, |z - x| ≤ bound)
    (shift : ℝ) (slopes : Set ℝ) :
    (∫⁻ line in Prod.fst ⁻¹' slopes,
      ‖shearProjectionDoubleDifference shift left right line‖ₑ) ≤
      4 * volume slopes * ENNReal.ofReal bound * (volume leftWindow).rpow (1 / 2) *
        (volume rightWindow).rpow (1 / 2) * eLpNorm left 2 volume * eLpNorm right 2 volume := by
  obtain ⟨leftRep, hleftRepMeas, hleftRepSupp, hleftAe⟩ :=
    exists_measurable_rep hleft hleftWindow hleftSupport
  obtain ⟨rightRep, hrightRepMeas, hrightRepSupp, hrightAe⟩ :=
    exists_measurable_rep hright hrightWindow hrightSupport
  have hcongr := shearProjectionDoubleDifference_congr_ae shift hleftAe hrightAe
  have hcongrRestrict :
      (∫⁻ line in Prod.fst ⁻¹' slopes,
        ‖shearProjectionDoubleDifference shift left right line‖ₑ) =
      ∫⁻ line in Prod.fst ⁻¹' slopes,
        ‖shearProjectionDoubleDifference shift leftRep rightRep line‖ₑ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hcongr] with line hline
    rw [hline]
  rw [hcongrRestrict, eLpNorm_congr_ae hleftAe, eLpNorm_congr_ae hrightAe]
  refine (lintegral_mono fun line ↦ ?_).trans
    (lintegral_lintegral_enorm_shearProjectionDoubleDifference_restrict_le_of_measurable
      hleftRepMeas hrightRepMeas hleftWindow hrightWindow hleftRepSupp hrightRepSupp
      hbound shift slopes)
  exact enorm_integral_le_lintegral_enorm _

private lemma ae_integrable_shearProjectionDoubleDifferenceIntegrand_of_measurable
    {left right : ℝ × ℝ → ℂ} (hleft : MemLp left 2 volume) (hright : MemLp right 2 volume)
    (hleftMeas : Measurable left) (hrightMeas : Measurable right)
    {leftWindow rightWindow : Set ℝ} (hleftWindow : MeasurableSet leftWindow)
    (hrightWindow : MeasurableSet rightWindow)
    (hleftFin : volume leftWindow ≠ ⊤) (hrightFin : volume rightWindow ≠ ⊤)
    (hleftSupport : Function.support left ⊆ Prod.fst ⁻¹' leftWindow)
    (hrightSupport : Function.support right ⊆ Prod.fst ⁻¹' rightWindow)
    {bound : ℝ} (hbound : ∀ x ∈ leftWindow, ∀ z ∈ rightWindow, |z - x| ≤ bound)
    (shift : ℝ) :
    ∀ᵐ line : ℝ × ℝ ∂volume,
      Integrable (shearProjectionDoubleDifferenceIntegrand shift left right line) volume := by
  have hmeas := measurable_shearProjectionDoubleDifferenceIntegrand shift hleftMeas hrightMeas
  have hstrip (n : ℕ) :
      ∀ᵐ line : ℝ × ℝ ∂volume,
        line ∈ Prod.fst ⁻¹' Icc (-(n : ℝ)) n →
          ∫⁻ coords : ℝ × ℝ,
            ‖shearProjectionDoubleDifferenceIntegrand shift left right line coords‖ₑ < ⊤ := by
    have hlt :
        (∫⁻ line in Prod.fst ⁻¹' Icc (-(n : ℝ)) n, ∫⁻ coords : ℝ × ℝ,
            ‖shearProjectionDoubleDifferenceIntegrand shift left right line coords‖ₑ) < ⊤ := by
      refine (lintegral_lintegral_enorm_shearProjectionDoubleDifference_restrict_le_of_measurable
        hleftMeas hrightMeas hleftWindow hrightWindow hleftSupport hrightSupport hbound shift
        (Icc (-(n : ℝ)) n)).trans_lt ?_
      have hslopesLt : volume (Icc (-(n : ℝ)) n) < ⊤ := by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_lt_top
      have hleftWinLt : (volume leftWindow).rpow (1 / 2) < ⊤ :=
        ENNReal.rpow_lt_top_of_nonneg (by norm_num) hleftFin
      have hrightWinLt : (volume rightWindow).rpow (1 / 2) < ⊤ :=
        ENNReal.rpow_lt_top_of_nonneg (by norm_num) hrightFin
      exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top
          (ENNReal.mul_lt_top
            (ENNReal.mul_lt_top
              (ENNReal.mul_lt_top
                (ENNReal.mul_lt_top (by norm_num) hslopesLt)
                ENNReal.ofReal_lt_top)
              hleftWinLt)
            hrightWinLt)
          hleft.eLpNorm_lt_top)
        hright.eLpNorm_lt_top
    have hae := ae_lt_top hmeas.enorm.lintegral_prod_right' hlt.ne
    exact (ae_restrict_iff' (measurable_fst measurableSet_Icc)).mp hae
  filter_upwards [ae_all_iff.mpr hstrip] with line hline
  obtain ⟨n, hn⟩ := exists_nat_ge |line.1|
  have hmem : line ∈ Prod.fst ⁻¹' Icc (-(n : ℝ)) n := by
    simpa only [mem_preimage, mem_Icc] using abs_le.mp hn
  exact ⟨(hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, hline n hmem⟩

theorem shearProjectionDoubleDifference_sub_left_ae
    {left₁ left₂ right : ℝ × ℝ → ℂ} (hleft₁ : MemLp left₁ 2 volume)
    (hleft₂ : MemLp left₂ 2 volume) (hright : MemLp right 2 volume)
    {leftWindow rightWindow : Set ℝ} (hleftWindow : MeasurableSet leftWindow)
    (hrightWindow : MeasurableSet rightWindow)
    (hleftFin : volume leftWindow ≠ ⊤) (hrightFin : volume rightWindow ≠ ⊤)
    (hleft₁Support : Function.support left₁ ⊆ Prod.fst ⁻¹' leftWindow)
    (hleft₂Support : Function.support left₂ ⊆ Prod.fst ⁻¹' leftWindow)
    (hrightSupport : Function.support right ⊆ Prod.fst ⁻¹' rightWindow)
    {bound : ℝ} (hbound : ∀ x ∈ leftWindow, ∀ z ∈ rightWindow, |z - x| ≤ bound)
    (shift : ℝ) :
    shearProjectionDoubleDifference shift (left₁ - left₂) right =ᵐ[volume]
      shearProjectionDoubleDifference shift left₁ right -
        shearProjectionDoubleDifference shift left₂ right := by
  obtain ⟨rep₁, hrep₁Meas, hrep₁Supp, hrep₁Ae⟩ :=
    exists_measurable_rep hleft₁ hleftWindow hleft₁Support
  obtain ⟨rep₂, hrep₂Meas, hrep₂Supp, hrep₂Ae⟩ :=
    exists_measurable_rep hleft₂ hleftWindow hleft₂Support
  obtain ⟨repR, hrepRMeas, hrepRSupp, hrepRAe⟩ :=
    exists_measurable_rep hright hrightWindow hrightSupport
  have hint₁ := ae_integrable_shearProjectionDoubleDifferenceIntegrand_of_measurable
    (hleft₁.ae_eq hrep₁Ae) (hright.ae_eq hrepRAe) hrep₁Meas hrepRMeas hleftWindow hrightWindow
    hleftFin hrightFin hrep₁Supp hrepRSupp hbound shift
  have hint₂ := ae_integrable_shearProjectionDoubleDifferenceIntegrand_of_measurable
    (hleft₂.ae_eq hrep₂Ae) (hright.ae_eq hrepRAe) hrep₂Meas hrepRMeas hleftWindow hrightWindow
    hleftFin hrightFin hrep₂Supp hrepRSupp hbound shift
  have hcongrSub := shearProjectionDoubleDifference_congr_ae shift (hrep₁Ae.sub hrep₂Ae) hrepRAe
  have hcongr₁ := shearProjectionDoubleDifference_congr_ae shift hrep₁Ae hrepRAe
  have hcongr₂ := shearProjectionDoubleDifference_congr_ae shift hrep₂Ae hrepRAe
  filter_upwards [hint₁, hint₂, hcongrSub, hcongr₁, hcongr₂] with line hi₁ hi₂ hcs hc₁ hc₂
  rw [hcs, Pi.sub_apply, hc₁, hc₂]
  have hpoint :
      (fun coords : ℝ × ℝ ↦
        shearProjectionDoubleDifferenceIntegrand shift (rep₁ - rep₂) repR line coords) =
      fun coords : ℝ × ℝ ↦
        shearProjectionDoubleDifferenceIntegrand shift rep₁ repR line coords -
          shearProjectionDoubleDifferenceIntegrand shift rep₂ repR line coords := by
    funext coords
    dsimp only [shearProjectionDoubleDifferenceIntegrand, Pi.sub_apply]
    ring
  change (∫ coords : ℝ × ℝ,
      shearProjectionDoubleDifferenceIntegrand shift (rep₁ - rep₂) repR line coords) =
    (∫ coords : ℝ × ℝ,
      shearProjectionDoubleDifferenceIntegrand shift rep₁ repR line coords) -
    ∫ coords : ℝ × ℝ,
      shearProjectionDoubleDifferenceIntegrand shift rep₂ repR line coords
  rw [hpoint, integral_sub hi₁ hi₂]

theorem shearProjectionDoubleDifference_sub_right_ae
    {left right₁ right₂ : ℝ × ℝ → ℂ} (hleft : MemLp left 2 volume)
    (hright₁ : MemLp right₁ 2 volume) (hright₂ : MemLp right₂ 2 volume)
    {leftWindow rightWindow : Set ℝ} (hleftWindow : MeasurableSet leftWindow)
    (hrightWindow : MeasurableSet rightWindow)
    (hleftFin : volume leftWindow ≠ ⊤) (hrightFin : volume rightWindow ≠ ⊤)
    (hleftSupport : Function.support left ⊆ Prod.fst ⁻¹' leftWindow)
    (hright₁Support : Function.support right₁ ⊆ Prod.fst ⁻¹' rightWindow)
    (hright₂Support : Function.support right₂ ⊆ Prod.fst ⁻¹' rightWindow)
    {bound : ℝ} (hbound : ∀ x ∈ leftWindow, ∀ z ∈ rightWindow, |z - x| ≤ bound)
    (shift : ℝ) :
    shearProjectionDoubleDifference shift left (right₁ - right₂) =ᵐ[volume]
      shearProjectionDoubleDifference shift left right₁ -
        shearProjectionDoubleDifference shift left right₂ := by
  obtain ⟨repL, hrepLMeas, hrepLSupp, hrepLAe⟩ :=
    exists_measurable_rep hleft hleftWindow hleftSupport
  obtain ⟨rep₁, hrep₁Meas, hrep₁Supp, hrep₁Ae⟩ :=
    exists_measurable_rep hright₁ hrightWindow hright₁Support
  obtain ⟨rep₂, hrep₂Meas, hrep₂Supp, hrep₂Ae⟩ :=
    exists_measurable_rep hright₂ hrightWindow hright₂Support
  have hint₁ := ae_integrable_shearProjectionDoubleDifferenceIntegrand_of_measurable
    (hleft.ae_eq hrepLAe) (hright₁.ae_eq hrep₁Ae) hrepLMeas hrep₁Meas hleftWindow hrightWindow
    hleftFin hrightFin hrepLSupp hrep₁Supp hbound shift
  have hint₂ := ae_integrable_shearProjectionDoubleDifferenceIntegrand_of_measurable
    (hleft.ae_eq hrepLAe) (hright₂.ae_eq hrep₂Ae) hrepLMeas hrep₂Meas hleftWindow hrightWindow
    hleftFin hrightFin hrepLSupp hrep₂Supp hbound shift
  have hcongrSub := shearProjectionDoubleDifference_congr_ae shift hrepLAe (hrep₁Ae.sub hrep₂Ae)
  have hcongr₁ := shearProjectionDoubleDifference_congr_ae shift hrepLAe hrep₁Ae
  have hcongr₂ := shearProjectionDoubleDifference_congr_ae shift hrepLAe hrep₂Ae
  filter_upwards [hint₁, hint₂, hcongrSub, hcongr₁, hcongr₂] with line hi₁ hi₂ hcs hc₁ hc₂
  rw [hcs, Pi.sub_apply, hc₁, hc₂]
  have hpoint :
      (fun coords : ℝ × ℝ ↦
        shearProjectionDoubleDifferenceIntegrand shift repL (rep₁ - rep₂) line coords) =
      fun coords : ℝ × ℝ ↦
        shearProjectionDoubleDifferenceIntegrand shift repL rep₁ line coords -
          shearProjectionDoubleDifferenceIntegrand shift repL rep₂ line coords := by
    funext coords
    dsimp only [shearProjectionDoubleDifferenceIntegrand, Pi.sub_apply]
    ring
  change (∫ coords : ℝ × ℝ,
      shearProjectionDoubleDifferenceIntegrand shift repL (rep₁ - rep₂) line coords) =
    (∫ coords : ℝ × ℝ,
      shearProjectionDoubleDifferenceIntegrand shift repL rep₁ line coords) -
    ∫ coords : ℝ × ℝ,
      shearProjectionDoubleDifferenceIntegrand shift repL rep₂ line coords
  rw [hpoint, integral_sub hi₁ hi₂]

end Erdos352
