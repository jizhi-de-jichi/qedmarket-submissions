/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Real.ConjExponents
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.NormNum

public section

open scoped ENNReal Function
open MeasureTheory.Measure Set

namespace MeasureTheory

private lemma ae_aemeasurable_prodMk_left {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {function : α × β → γ} (hfunction : AEMeasurable function (μ.prod ν)) :
    ∀ᵐ param ∂μ, AEMeasurable (fun point ↦ function (param, point)) ν := by
  obtain ⟨rep, hrepMeas, hrepAe⟩ := hfunction
  filter_upwards [ae_ae_of_ae_prod hrepAe] with param hsection
  exact ⟨fun point ↦ rep (param, point), hrepMeas.comp measurable_prodMk_left, hsection⟩

private lemma ae_aemeasurable_prodMk_right {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {function : α × β → γ}
    (hfunction : AEMeasurable function (μ.prod ν)) :
    ∀ᵐ point ∂ν, AEMeasurable (fun param ↦ function (param, point)) μ := by
  obtain ⟨rep, hrepMeas, hrepAe⟩ := hfunction
  have hswapAe : (fun pair : β × α ↦ function pair.swap) =ᵐ[ν.prod μ]
      (fun pair : β × α ↦ rep pair.swap) :=
    measurePreserving_swap.quasiMeasurePreserving.ae hrepAe
  filter_upwards [ae_ae_of_ae_prod hswapAe] with point hsection
  exact ⟨fun param ↦ rep (param, point), hrepMeas.comp measurable_prodMk_right, hsection⟩

theorem tsum_mul_le_tsum_rpow_mul_tsum_rpow {ι : Type*} {p q : ℝ} (hpq : p.HolderConjugate q)
    (left right : ι → ℝ≥0∞) :
    (∑' index, left index * right index) ≤
      (∑' index, left index ^ p) ^ (1 / p) * (∑' index, right index ^ q) ^ (1 / q) := by
  let _ : MeasurableSpace ι := ⊤
  have hleft : Measurable left := measurable_from_top
  have hright : Measurable right := measurable_from_top
  rw [← lintegral_count' (by fun_prop : Measurable fun index ↦ left index * right index),
    ← lintegral_count' (hleft.pow_const p), ← lintegral_count' (hright.pow_const q)]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hpq hleft.aemeasurable hright.aemeasurable

private lemma lintegral_le_lintegral_sq_rpow_mul {β : Type*} [MeasurableSpace β]
    (ν : Measure β) {func : β → ℝ≥0∞} (hfunc : AEMeasurable func ν) :
    (∫⁻ point, func point ∂ν) ≤
      (∫⁻ point, func point ^ 2 ∂ν) ^ (1 / 2 : ℝ) * (ν univ) ^ (1 / 2 : ℝ) := by
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    hfunc (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simpa only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_one] using
    hholder

theorem setLIntegral_lintegral_mul_le_of_le_of_subset
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {factor coefficient envelope : α × β → ℝ≥0∞} {cell region : Set β}
    (hfactorMeas : AEMeasurable factor (μ.prod (ν.restrict cell)))
    (hcoeffMeas : AEMeasurable coefficient (μ.prod (ν.restrict region)))
    (henvMeas : AEMeasurable envelope (μ.prod (ν.restrict region)))
    (hregion : MeasurableSet region) (hsubset : region ⊆ cell) (hcell : ν cell ≠ ⊤)
    {bound : ℝ≥0∞}
    (hfactor : ∀ᵐ param ∂μ, (∫⁻ point in cell, factor (param, point) ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤ bound)
    (hcoeff : ∀ᵐ param ∂μ, ∀ point ∈ cell, ∀ reference ∈ cell,
      coefficient (param, point) ≤ envelope (param, reference)) :
    (∫⁻ point in region, ∫⁻ param, factor (param, point) * coefficient (param, point) ∂μ ∂ν) ≤
      bound * (∫⁻ reference in region,
        (∫⁻ param, envelope (param, reference) ∂μ) ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
  by_cases hzero : ν region = 0
  · rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]
    exact zero_le
  have hregionFin : ν region ≠ ⊤ := ne_top_of_le_ne_top hcell (measure_mono hsubset)
  let νR : Measure β := ν.restrict region
  have hfactorR : AEMeasurable factor (μ.prod νR) :=
    hfactorMeas.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hsubset le_rfl))
  have hfactorSec : ∀ᵐ param ∂μ, AEMeasurable (fun point ↦ factor (param, point)) νR :=
    ae_aemeasurable_prodMk_left hfactorR
  have henvSec : ∀ᵐ reference ∂νR, AEMeasurable (fun param ↦ envelope (param, reference)) μ :=
    ae_aemeasurable_prodMk_right henvMeas
  let lhs : ℝ≥0∞ :=
    ∫⁻ point in region, ∫⁻ param, factor (param, point) * coefficient (param, point) ∂μ ∂ν
  let envInt : β → ℝ≥0∞ := fun reference ↦ ∫⁻ param, envelope (param, reference) ∂μ
  have hswap : lhs =
      ∫⁻ param, ∫⁻ point in region, factor (param, point) * coefficient (param, point) ∂ν ∂μ := by
    change (∫⁻ point, ∫⁻ param, factor (param, point) * coefficient (param, point) ∂μ ∂νR) = _
    exact (lintegral_lintegral_swap
      (f := fun param point ↦ factor (param, point) * coefficient (param, point))
      (hfactorR.mul hcoeffMeas)).symm
  have hfixed : ∀ᵐ reference ∂νR,
      lhs ≤ (bound * (ν region) ^ (1 / 2 : ℝ)) * envInt reference := by
    filter_upwards [ae_restrict_mem hregion, henvSec] with reference hrefMem hrefMeas
    have hinner : ∀ᵐ param ∂μ,
        (∫⁻ point in region, factor (param, point) * coefficient (param, point) ∂ν) ≤
          (bound * (ν region) ^ (1 / 2 : ℝ)) * envelope (param, reference) := by
      filter_upwards [hfactor, hcoeff, hfactorSec] with param hfac hcoef hfacMeas
      have hmono :
          (∫⁻ point in region, factor (param, point) * coefficient (param, point) ∂ν) ≤
            ∫⁻ point in region, factor (param, point) * envelope (param, reference) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hregion] with point hptMem
        have hpt := hcoef point (hsubset hptMem) reference (hsubset hrefMem)
        gcongr
      have hcs :
          (∫⁻ point in region, factor (param, point) ∂ν) ≤
            (∫⁻ point in region, factor (param, point) ^ 2 ∂ν) ^ (1 / 2 : ℝ) *
              (ν region) ^ (1 / 2 : ℝ) := by
        simpa only [νR, Measure.restrict_apply_univ] using
          lintegral_le_lintegral_sq_rpow_mul νR hfacMeas
      have hfacSub :
          (∫⁻ point in region, factor (param, point) ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤ bound := by
        refine le_trans ?_ hfac
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        exact lintegral_mono' (Measure.restrict_mono hsubset le_rfl) le_rfl
      calc
        (∫⁻ point in region, factor (param, point) * coefficient (param, point) ∂ν)
            ≤ ∫⁻ point in region, factor (param, point) * envelope (param, reference) ∂ν := hmono
        _ = (∫⁻ point in region, factor (param, point) ∂ν) * envelope (param, reference) :=
          lintegral_mul_const'' _ hfacMeas
        _ ≤ ((∫⁻ point in region, factor (param, point) ^ 2 ∂ν) ^ (1 / 2 : ℝ) *
              (ν region) ^ (1 / 2 : ℝ)) * envelope (param, reference) := by
          gcongr
        _ ≤ (bound * (ν region) ^ (1 / 2 : ℝ)) * envelope (param, reference) := by
          gcongr
    calc
      lhs = ∫⁻ param, ∫⁻ point in region,
          factor (param, point) * coefficient (param, point) ∂ν ∂μ := hswap
      _ ≤ ∫⁻ param, (bound * (ν region) ^ (1 / 2 : ℝ)) * envelope (param, reference) ∂μ :=
        lintegral_mono_ae hinner
      _ = (bound * (ν region) ^ (1 / 2 : ℝ)) * envInt reference :=
        lintegral_const_mul'' _ hrefMeas
  have henvIntMeas : AEMeasurable envInt νR := henvMeas.lintegral_prod_left'
  have havg :
      ν region * lhs ≤
        (bound * (ν region) ^ (1 / 2 : ℝ)) * ∫⁻ reference in region, envInt reference ∂ν := by
    calc
      ν region * lhs = ∫⁻ _ in region, lhs ∂ν := by
        rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ reference in region, (bound * (ν region) ^ (1 / 2 : ℝ)) * envInt reference ∂ν :=
        lintegral_mono_ae hfixed
      _ = (bound * (ν region) ^ (1 / 2 : ℝ)) * ∫⁻ reference in region, envInt reference ∂ν :=
        lintegral_const_mul'' _ henvIntMeas
  have hcsRef :
      (∫⁻ reference in region, envInt reference ∂ν) ≤
        (∫⁻ reference in region, envInt reference ^ 2 ∂ν) ^ (1 / 2 : ℝ) *
          (ν region) ^ (1 / 2 : ℝ) := by
    simpa only [νR, Measure.restrict_apply_univ] using
      lintegral_le_lintegral_sq_rpow_mul νR henvIntMeas
  have hsq : (ν region) ^ (1 / 2 : ℝ) * (ν region) ^ (1 / 2 : ℝ) = ν region := by
    rw [← ENNReal.rpow_add _ _ hzero hregionFin]
    norm_num
  have hmul :
      ν region * lhs ≤
        ν region * (bound * (∫⁻ reference in region, envInt reference ^ 2 ∂ν) ^ (1 / 2 : ℝ)) := by
    calc
      ν region * lhs
          ≤ (bound * (ν region) ^ (1 / 2 : ℝ)) *
              ((∫⁻ reference in region, envInt reference ^ 2 ∂ν) ^ (1 / 2 : ℝ) *
                (ν region) ^ (1 / 2 : ℝ)) := by
        refine havg.trans ?_
        gcongr
      _ = ((ν region) ^ (1 / 2 : ℝ) * (ν region) ^ (1 / 2 : ℝ)) *
            (bound * (∫⁻ reference in region, envInt reference ^ 2 ∂ν) ^ (1 / 2 : ℝ)) := by
        ring
      _ = ν region * (bound * (∫⁻ reference in region, envInt reference ^ 2 ∂ν) ^ (1 / 2 : ℝ)) := by
        rw [hsq]
  exact (ENNReal.mul_le_mul_iff_right hzero hregionFin).mp hmul

theorem setLIntegral_lintegral_mul_le_iSup_of_subset
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {factor coefficient envelope : α × β → ℝ≥0∞} {cell region : Set β}
    (hfactorMeas : AEMeasurable factor (μ.prod (ν.restrict cell)))
    (hcoeffMeas : AEMeasurable coefficient (μ.prod (ν.restrict region)))
    (henvMeas : AEMeasurable envelope (μ.prod (ν.restrict region)))
    (hregion : MeasurableSet region) (hsubset : region ⊆ cell) (hcell : ν cell ≠ ⊤)
    (hcoeff : ∀ᵐ param ∂μ, ∀ point ∈ cell, ∀ reference ∈ cell,
      coefficient (param, point) ≤ envelope (param, reference)) :
    (∫⁻ point in region, ∫⁻ param, factor (param, point) * coefficient (param, point) ∂μ ∂ν) ≤
      (⨆ param, (∫⁻ point in cell, factor (param, point) ^ 2 ∂ν) ^ (1 / 2 : ℝ)) *
        (∫⁻ reference in region,
          (∫⁻ param, envelope (param, reference) ∂μ) ^ 2 ∂ν) ^ (1 / 2 : ℝ) :=
  setLIntegral_lintegral_mul_le_of_le_of_subset hfactorMeas hcoeffMeas henvMeas hregion hsubset
    hcell
    (ae_of_all μ fun param ↦
      le_iSup (fun p ↦ (∫⁻ point in cell, factor (p, point) ^ 2 ∂ν) ^ (1 / 2 : ℝ)) param)
    hcoeff

theorem setLIntegral_lintegral_mul_le_tsum_of_iUnion_eq_univ
    {ι α β : Type*} [Countable ι] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {factor coefficient envelope : α × β → ℝ≥0∞}
    {cell : ι → Set β} {region : Set β}
    (hfactorMeas : AEMeasurable factor (μ.prod ν))
    (hcoeffMeas : AEMeasurable coefficient (μ.prod (ν.restrict region)))
    (henvMeas : AEMeasurable envelope (μ.prod (ν.restrict region)))
    (hregion : MeasurableSet region)
    (hcellMeas : ∀ i, MeasurableSet (cell i))
    (hcellDisj : Pairwise (Disjoint on cell))
    (hcellCover : (⋃ i, cell i) = univ)
    (hcellFin : ∀ i, ν (cell i) ≠ ⊤)
    {bound : ι → ℝ≥0∞}
    (hfactor : ∀ i, ∀ᵐ param ∂μ,
      (∫⁻ point in cell i, factor (param, point) ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤ bound i)
    (hcoeff : ∀ i, ∀ᵐ param ∂μ, ∀ point ∈ cell i, ∀ reference ∈ cell i,
      coefficient (param, point) ≤ envelope (param, reference)) :
    (∫⁻ point in region, ∫⁻ param, factor (param, point) * coefficient (param, point) ∂μ ∂ν) ≤
      (∑' i, bound i ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ reference in region,
          (∫⁻ param, envelope (param, reference) ∂μ) ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
  let piece (i : ι) : Set β := region ∩ cell i
  have hpieceMeas (i : ι) : MeasurableSet (piece i) := hregion.inter (hcellMeas i)
  have hpieceDisj : Pairwise (Disjoint on piece) :=
    hcellDisj.mono fun _ _ hd ↦ hd.mono inter_subset_right inter_subset_right
  have hpieceUnion : (⋃ i, piece i) = region := by
    rw [← inter_iUnion, hcellCover, inter_univ]
  have hpieceBound (i : ι) :
      (∫⁻ point in piece i, ∫⁻ param, factor (param, point) * coefficient (param, point) ∂μ ∂ν) ≤
        bound i * (∫⁻ reference in piece i,
          (∫⁻ param, envelope (param, reference) ∂μ) ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
    have hrest (s : Set β) : μ.prod (ν.restrict s) ≤ μ.prod ν :=
      Measure.prod_mono le_rfl Measure.restrict_le_self
    have hsub (s : Set β) : μ.prod (ν.restrict (region ∩ s)) ≤ μ.prod (ν.restrict region) :=
      Measure.prod_mono le_rfl (Measure.restrict_mono inter_subset_left le_rfl)
    exact setLIntegral_lintegral_mul_le_of_le_of_subset
      (hfactorMeas.mono_measure (hrest (cell i)))
      (hcoeffMeas.mono_measure (hsub (cell i)))
      (henvMeas.mono_measure (hsub (cell i)))
      (hpieceMeas i) inter_subset_right (hcellFin i) (hfactor i) (hcoeff i)
  have hsplitLhs :
      (∫⁻ point in region, ∫⁻ param, factor (param, point) * coefficient (param, point) ∂μ ∂ν) =
        ∑' i, ∫⁻ point in piece i,
          ∫⁻ param, factor (param, point) * coefficient (param, point) ∂μ ∂ν := by
    rw [← hpieceUnion, lintegral_iUnion hpieceMeas hpieceDisj]
  have hsplitRhs :
      (∑' i, ((∫⁻ reference in piece i,
          (∫⁻ param, envelope (param, reference) ∂μ) ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2) =
        ∫⁻ reference in region, (∫⁻ param, envelope (param, reference) ∂μ) ^ 2 ∂ν := by
    have hsq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
      rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
      norm_num
    simp_rw [hsq, ← lintegral_iUnion hpieceMeas hpieceDisj, hpieceUnion]
  calc
    (∫⁻ point in region, ∫⁻ param, factor (param, point) * coefficient (param, point) ∂μ ∂ν)
        = ∑' i, ∫⁻ point in piece i,
            ∫⁻ param, factor (param, point) * coefficient (param, point) ∂μ ∂ν := hsplitLhs
    _ ≤ ∑' i, bound i * (∫⁻ reference in piece i,
            (∫⁻ param, envelope (param, reference) ∂μ) ^ 2 ∂ν) ^ (1 / 2 : ℝ) :=
      ENNReal.tsum_le_tsum hpieceBound
    _ ≤ (∑' i, bound i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∑' i, ((∫⁻ reference in piece i,
            (∫⁻ param, envelope (param, reference) ∂μ) ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^
            (1 / 2 : ℝ) :=
      tsum_mul_le_tsum_rpow_mul_tsum_rpow Real.HolderConjugate.two_two _ _
    _ = (∑' i, bound i ^ 2) ^ (1 / 2 : ℝ) *
          (∫⁻ reference in region,
            (∫⁻ param, envelope (param, reference) ∂μ) ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
      simp only [ENNReal.rpow_two, hsplitRhs]

theorem setLIntegral_lintegral_mul_le_tsum_iSup_of_iUnion_eq_univ
    {ι α β : Type*} [Countable ι] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {factor coefficient envelope : α × β → ℝ≥0∞}
    {cell : ι → Set β} {region : Set β}
    (hfactorMeas : AEMeasurable factor (μ.prod ν))
    (hcoeffMeas : AEMeasurable coefficient (μ.prod (ν.restrict region)))
    (henvMeas : AEMeasurable envelope (μ.prod (ν.restrict region)))
    (hregion : MeasurableSet region)
    (hcellMeas : ∀ i, MeasurableSet (cell i))
    (hcellDisj : Pairwise (Disjoint on cell))
    (hcellCover : (⋃ i, cell i) = univ)
    (hcellFin : ∀ i, ν (cell i) ≠ ⊤)
    (hcoeff : ∀ i, ∀ᵐ param ∂μ, ∀ point ∈ cell i, ∀ reference ∈ cell i,
      coefficient (param, point) ≤ envelope (param, reference)) :
    (∫⁻ point in region, ∫⁻ param, factor (param, point) * coefficient (param, point) ∂μ ∂ν) ≤
      (∑' i, (⨆ param, (∫⁻ point in cell i, factor (param, point) ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2) ^
          (1 / 2 : ℝ) *
        (∫⁻ reference in region,
          (∫⁻ param, envelope (param, reference) ∂μ) ^ 2 ∂ν) ^ (1 / 2 : ℝ) :=
  setLIntegral_lintegral_mul_le_tsum_of_iUnion_eq_univ hfactorMeas hcoeffMeas henvMeas hregion
    hcellMeas hcellDisj hcellCover hcellFin
    (fun i ↦ ae_of_all μ fun param ↦
      le_iSup (fun p ↦ (∫⁻ point in cell i, factor (p, point) ^ 2 ∂ν) ^ (1 / 2 : ℝ)) param)
    hcoeff

end MeasureTheory
