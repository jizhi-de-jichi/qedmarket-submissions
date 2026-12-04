/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Erdos352.Analysis.Integration.LpNorm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
  {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]

theorem MemLp.prod_right_ae_two {function : α × β → E} (hfunction : MemLp function 2 (μ.prod ν)) :
    ∀ᵐ coord ∂μ, MemLp (fun ord ↦ function (coord, ord)) 2 ν := by
  have hsq := (memLp_two_iff_integrable_sq_norm hfunction.aestronglyMeasurable).1 hfunction
  filter_upwards [hsq.prod_right_ae, hfunction.aestronglyMeasurable.prodMk_left] with coord hs hm
  exact (memLp_two_iff_integrable_sq_norm hm).2 hs

theorem exists_subseq_ae_tendsto_eLpNorm_prod_right [MeasurableSpace E] [BorelSpace E]
    {functions : ℕ → α × β → E}
    {target : α × β → E} (hfunctions : ∀ index, MemLp (functions index) 2 (μ.prod ν))
    (htarget : MemLp target 2 (μ.prod ν))
    (hlimit : Tendsto (fun index ↦ eLpNorm (functions index - target) 2 (μ.prod ν)) atTop (𝓝 0)) :
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧ ∀ᵐ coord ∂μ,
      Tendsto (fun index ↦ eLpNorm (fun ord ↦ functions (subseq index) (coord, ord) -
        target (coord, ord)) 2 ν) atTop (𝓝 0) := by
  let error (index : ℕ) := functions index - target
  let energy (index : ℕ) (coord : α) := ∫⁻ ord, ‖error index (coord, ord)‖ₑ ^ 2 ∂ν
  have hmeas (index : ℕ) : AEMeasurable (fun point ↦ ‖error index point‖ₑ ^ 2) (μ.prod ν) :=
    ((hfunctions index).sub htarget).aemeasurable.enorm.pow_const 2
  have henergy (index : ℕ) : AEMeasurable (energy index) μ := (hmeas index).lintegral_prod_right'
  have heq (index : ℕ) : (∫⁻ coord, energy index coord ∂μ) =
      eLpNorm (error index) 2 (μ.prod ν) ^ 2 :=
    (lintegral_prod _ (hmeas index)).symm.trans
      (lintegral_sq_enorm_eq_eLpNorm_sq ((hfunctions index).sub htarget).aestronglyMeasurable)
  have hfinite : ∀ᵐ coord ∂μ, ∀ index, energy index coord < ∞ := by
    rw [ae_all_iff]
    intro index
    apply ae_lt_top' (henergy index)
    rw [heq]
    exact (ENNReal.pow_lt_top ((hfunctions index).sub htarget).eLpNorm_lt_top).ne
  let realEnergy (index : ℕ) (coord : α) := (energy index coord).toReal
  have hLp (index : ℕ) :
      eLpNorm (realEnergy index) 1 μ = eLpNorm (error index) 2 (μ.prod ν) ^ 2 := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← heq]
    apply lintegral_congr_ae
    filter_upwards [hfinite] with coord hcoord
    exact (Real.enorm_of_nonneg ENNReal.toReal_nonneg).trans (ENNReal.ofReal_toReal (hcoord _).ne)
  have hconv : TendstoInMeasure μ realEnergy atTop (0 : α → ℝ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      (fun index ↦ (henergy index).ennreal_toReal.aestronglyMeasurable)
      aestronglyMeasurable_const ?_
    have hzero := ENNReal.zero_rpow_of_pos (by norm_num : 0 < (2 : ℝ))
    simpa only [sub_zero, hLp, ENNReal.rpow_ofNat, hzero] using hlimit.ennrpow_const 2
  obtain ⟨subseq, hsubseq, hsubLimit⟩ := hconv.exists_seq_tendsto_ae
  refine ⟨subseq, hsubseq, ?_⟩
  have hsections : ∀ᵐ coord ∂μ, ∀ index,
      MemLp (fun ord ↦ error index (coord, ord)) 2 ν := by
    rw [ae_all_iff]
    exact fun index ↦ ((hfunctions index).sub htarget).prod_right_ae_two
  filter_upwards [hsubLimit, hfinite, hsections] with coord hcoord hfin hsec
  have hreal : Tendsto (fun index ↦ realEnergy (subseq index) coord) atTop (𝓝 0) := hcoord
  have hcomplex : Tendsto (fun index ↦ energy (subseq index) coord) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hofReal (index : ℕ) : ENNReal.ofReal (realEnergy index coord) = energy index coord :=
      ENNReal.ofReal_toReal (hfin index).ne
    simpa only [Function.comp_def, ENNReal.ofReal_zero, hofReal] using h
  have hpower (index : ℕ) : energy (subseq index) coord ^ (1 / 2 : ℝ) =
      eLpNorm (fun ord ↦ error (subseq index) (coord, ord)) 2 ν := by
    change (∫⁻ ord, ‖error (subseq index) (coord, ord)‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) = _
    rw [lintegral_sq_enorm_eq_eLpNorm_sq (hsec (subseq index)).aestronglyMeasurable,
      ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    norm_num
  have h := hcomplex.ennrpow_const (1 / 2 : ℝ)
  simpa only [hpower, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ)), error,
    Pi.sub_apply] using h

end MeasureTheory
