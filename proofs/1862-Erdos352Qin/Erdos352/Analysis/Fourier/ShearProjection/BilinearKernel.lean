/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.ShearProjection.FrequencyDecay
public import Erdos352.Analysis.Fourier.ShearProjection.Symbol

import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

public section

open Filter Function MeasureTheory MeasureTheory.Measure

namespace Erdos352

@[expose] noncomputable def phasedShearSymbol (phase : Fin 3)
    (leftCutoff rightCutoff : ℝ × ℝ → ℂ) (pair : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  let gap := pair.2.1 / pair.2.2 - pair.1.1 / pair.1.2
  let numerator := ![pair.1.2 + pair.2.2, pair.1.2, pair.2.2] phase
  (gap : ℂ) * reciprocalShearPhase numerator gap * leftCutoff pair.1 * rightCutoff pair.2

theorem aestronglyMeasurable_phasedShearConvolution {phase : Fin 3}
    {leftCutoff rightCutoff left right : ℝ × ℝ → ℂ}
    (hsymbol : AEStronglyMeasurable (phasedShearSymbol phase leftCutoff rightCutoff) volume)
    (hleft : AEStronglyMeasurable left volume) (hright : AEStronglyMeasurable right volume) :
    AEStronglyMeasurable (phasedShearConvolution phase leftCutoff rightCutoff left right)
      volume := by
  have hinv : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := ⟨fun offset ↦ by
    exact ((measurePreserving_add_right (volume : Measure ℝ) offset.1).prod
      (measurePreserving_add_right (volume : Measure ℝ) offset.2)).map_eq⟩
  let shift := (MeasurableEquiv.shearSubRight (ℝ × ℝ)).trans MeasurableEquiv.prodComm
  have hpres : MeasurePreserving shift volume volume :=
    measurePreserving_swap.comp (measurePreserving_prod_sub (volume : Measure (ℝ × ℝ)) volume)
  have hmeas : AEStronglyMeasurable (fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦
      phasedShearSymbol phase leftCutoff rightCutoff pair * (left pair.1 * right pair.2)) volume :=
    hsymbol.mul (hleft.comp_fst.mul hright.comp_snd)
  have hpull := hmeas.comp_quasiMeasurePreserving hpres.quasiMeasurePreserving
  refine hpull.prod_swap.integral_prod_right'.congr (ae_of_all _ ?_)
  intro output
  apply integral_congr_ae
  filter_upwards with low
  change phasedShearSymbol phase leftCutoff rightCutoff (shift (low, output)) *
    (left (shift (low, output)).1 * right (shift (low, output)).2) = _
  have hshift : shift (low, output) = (output - low, low) := rfl
  simp only [hshift, phasedShearSymbol, reciprocalShearPhase]
  ring

@[expose] noncomputable def phasedShearKernel (phase : Fin 3)
    (leftCutoff rightCutoff : ℝ × ℝ → ℂ) (shift : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  ∫ pair : (ℝ × ℝ) × (ℝ × ℝ), phasedShearSymbol phase leftCutoff rightCutoff pair *
    (inverseShearPhase shift.1 pair.1 * inverseShearPhase shift.2 pair.2)

private theorem inverseShearPhase_sub (line offset point : ℝ × ℝ) :
    inverseShearPhase (line - offset) point =
      inverseShearPhase line point * inverseShearPhase (-offset) point := by
  unfold inverseShearPhase
  rw [← Complex.exp_add]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  congr 1
  push_cast
  ring

private theorem integrable_mul_inverseShearPhase {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {input : α → ℂ} (hint : Integrable input μ)
    {line point : α → ℝ × ℝ} (hline : Measurable line) (hpoint : Measurable point) :
    Integrable (fun value ↦ input value * inverseShearPhase (line value) (point value)) μ := by
  have hmeas : Measurable (fun value ↦ inverseShearPhase (line value) (point value)) := by
    unfold inverseShearPhase
    fun_prop
  refine hint.mono (hint.aestronglyMeasurable.mul hmeas.aestronglyMeasurable) (ae_of_all _ ?_)
  intro value
  rw [norm_mul, inverseShearPhase, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem integral_inverseShearPhase_mul_phasedShearConvolution (phase : Fin 3)
    (leftCutoff rightCutoff left right : ℝ × ℝ → ℂ) (line : ℝ × ℝ)
    (hint : Integrable (fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦
      phasedShearSymbol phase leftCutoff rightCutoff pair * (left pair.1 * right pair.2))) :
    (∫ output : ℝ × ℝ, inverseShearPhase line output *
        phasedShearConvolution phase leftCutoff rightCutoff left right output) =
      ∫ pair : (ℝ × ℝ) × (ℝ × ℝ), phasedShearSymbol phase leftCutoff rightCutoff pair *
        ((left pair.1 * right pair.2) *
          (inverseShearPhase line pair.1 * inverseShearPhase line pair.2)) := by
  have hinv : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := ⟨fun offset ↦ by
    exact ((measurePreserving_add_right (volume : Measure ℝ) offset.1).prod
      (measurePreserving_add_right (volume : Measure ℝ) offset.2)).map_eq⟩
  let shift := (MeasurableEquiv.shearSubRight (ℝ × ℝ)).trans MeasurableEquiv.prodComm
  have hpres : MeasurePreserving shift volume volume := by
    exact measurePreserving_swap.comp (measurePreserving_prod_sub (volume : Measure (ℝ × ℝ))
      volume)
  let integrand (pair : (ℝ × ℝ) × (ℝ × ℝ)) :=
    phasedShearSymbol phase leftCutoff rightCutoff pair * (left pair.1 * right pair.2) *
      inverseShearPhase line (pair.1 + pair.2)
  have hint' : Integrable integrand :=
    integrable_mul_inverseShearPhase hint measurable_const (measurable_fst.add measurable_snd)
  have hpull := hpres.integrable_comp_of_integrable hint'
  calc
    _ = ∫ output : ℝ × ℝ, ∫ freq : ℝ × ℝ, integrand (shift (freq, output)) := by
      apply integral_congr_ae
      filter_upwards with output
      rw [phasedShearConvolution, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with freq
      have hshift : shift (freq, output) = (output - freq, freq) := rfl
      simp only [hshift, integrand, sub_add_cancel, phasedShearSymbol, reciprocalShearPhase]
      ring
    _ = ∫ pair : (ℝ × ℝ) × (ℝ × ℝ), integrand pair := by
      exact (integral_prod_symm _ hpull).symm.trans
        (hpres.integral_comp shift.measurableEmbedding integrand)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with pair
      dsimp only [integrand]
      have hadd : inverseShearPhase line (pair.1 + pair.2) =
          inverseShearPhase line pair.1 * inverseShearPhase line pair.2 := by
        unfold inverseShearPhase
        rw [← Complex.exp_add]
        simp only [Prod.fst_add, Prod.snd_add]
        congr 1
        push_cast
        ring
      rw [hadd]
      ring

theorem integral_inverseShearPhase_mul_phasedShearConvolution_eq_kernel (phase : Fin 3)
    (leftCutoff rightCutoff : ℝ × ℝ → ℂ) {left right : ℝ × ℝ → ℂ}
    (hleft : Integrable left) (hright : Integrable right) (line : ℝ × ℝ)
    (hkernel : Integrable (phasedShearKernel phase leftCutoff rightCutoff))
    (hinv : ∀ pair, phasedShearSymbol phase leftCutoff rightCutoff pair =
      ∫ shift, phasedShearKernel phase leftCutoff rightCutoff shift *
        (inverseShearPhase (-shift.1) pair.1 * inverseShearPhase (-shift.2) pair.2)) :
    (∫ output : ℝ × ℝ, inverseShearPhase line output *
        phasedShearConvolution phase leftCutoff rightCutoff left right output) =
      ∫ shift : (ℝ × ℝ) × (ℝ × ℝ), phasedShearKernel phase leftCutoff rightCutoff shift *
        (∫ freq : ℝ × ℝ, left freq * inverseShearPhase (line - shift.1) freq) *
        (∫ freq : ℝ × ℝ, right freq * inverseShearPhase (line - shift.2) freq) := by
  let kernel := phasedShearKernel phase leftCutoff rightCutoff
  let integrand (entry : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    kernel entry.1 * (left entry.2.1 * right entry.2.2) *
      inverseShearPhase (line - entry.1.1) entry.2.1 *
      inverseShearPhase (line - entry.1.2) entry.2.2
  have hbase := hkernel.mul_prod (hleft.mul_prod hright)
  have hint : Integrable integrand := by
    refine integrable_mul_inverseShearPhase (integrable_mul_inverseShearPhase hbase ?_
      measurable_snd.fst) ?_ measurable_snd.snd <;> fun_prop
  have hfreq' := integrable_mul_inverseShearPhase hbase (measurable_fst.fst.neg)
    measurable_snd.fst
  have hfreq'' := integrable_mul_inverseShearPhase hfreq' (measurable_fst.snd.neg)
    measurable_snd.snd
  have hsym : Integrable (fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦
      phasedShearSymbol phase leftCutoff rightCutoff pair * (left pair.1 * right pair.2)) := by
    refine hfreq''.integral_prod_right.congr (ae_of_all _ fun pair ↦ ?_)
    dsimp only [Prod.fst, Prod.snd, Pi.neg_apply]
    rw [hinv, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with shift
    ring
  rw [integral_inverseShearPhase_mul_phasedShearConvolution _ _ _ _ _ _ hsym]
  calc
    _ = ∫ pair : (ℝ × ℝ) × (ℝ × ℝ), ∫ shift, integrand (shift, pair) := by
      apply integral_congr_ae
      filter_upwards with pair
      rw [hinv, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with shift
      simp only [integrand, inverseShearPhase_sub]
      ring
    _ = ∫ shift, ∫ pair, integrand (shift, pair) :=
      (integral_prod_symm _ hint).symm.trans (integral_prod _ hint)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with shift
      rw [mul_assoc, ← integral_prod_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with pair
      dsimp only [integrand]
      ring

end Erdos352
