module

public import Erdos352.Analysis.Fourier.ShearProjection.Defs
public import Erdos352.Analysis.Fourier.VerticalBand

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Prod
import Erdos352.Analysis.Fourier.ShearProjection.Congruence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Erdos352

@[expose] def horizontalTranslate (origin : ℝ) (input : ℝ × ℝ → ℂ)
    (point : ℝ × ℝ) : ℂ :=
  input (point.1 + origin, point.2)

@[expose] def shearTranslate (origin : ℝ) (line : ℝ × ℝ) : ℝ × ℝ :=
  (line.1, line.2 + origin * line.1)

theorem measurePreserving_shearTranslate (origin : ℝ) :
    MeasurePreserving (shearTranslate origin) volume volume := by
  change MeasurePreserving (shearTranslate origin) ((volume : Measure ℝ).prod volume)
    ((volume : Measure ℝ).prod volume)
  exact (MeasurePreserving.id volume).skew_product (g := fun slope intercept ↦
    intercept + origin * slope) (by fun_prop) <|
      ae_of_all _ fun slope ↦ (measurePreserving_add_right volume (origin * slope)).map_eq

private theorem measurableEmbedding_shearTranslate (origin : ℝ) :
    MeasurableEmbedding (shearTranslate origin) := by
  let equiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := shearTranslate origin
      invFun := shearTranslate (-origin)
      left_inv := by intro line; ext <;> simp [shearTranslate]
      right_inv := by intro line; ext <;> simp [shearTranslate]
      measurable_toFun := (measurePreserving_shearTranslate origin).measurable
      measurable_invFun := (measurePreserving_shearTranslate (-origin)).measurable }
  exact equiv.measurableEmbedding

private theorem measurePreserving_horizontalMap (origin : ℝ) :
    MeasurePreserving (fun point : ℝ × ℝ ↦ (point.1 + origin, point.2)) volume volume :=
  (measurePreserving_add_right (volume : Measure ℝ) origin).prod (MeasurePreserving.id volume)

theorem memLp_horizontalTranslate {input : ℝ × ℝ → ℂ} {exponent : ℝ≥0∞}
    (hinput : MemLp input exponent volume) (origin : ℝ) :
    MemLp (horizontalTranslate origin input) exponent volume :=
  hinput.comp_measurePreserving (measurePreserving_horizontalMap origin)

theorem eLpNorm_horizontalTranslate {input : ℝ × ℝ → ℂ} {exponent : ℝ≥0∞}
    (hinput : AEStronglyMeasurable input volume) (origin : ℝ) :
    eLpNorm (horizontalTranslate origin input) exponent volume = eLpNorm input exponent volume :=
  eLpNorm_comp_measurePreserving hinput (measurePreserving_horizontalMap origin)

theorem HorizontallySupported.horizontalTranslate {input : ℝ × ℝ → ℂ} {window : Set ℝ}
    (hinput : HorizontallySupported input window) (origin : ℝ) :
    HorizontallySupported (horizontalTranslate origin input)
      ((fun coord ↦ coord + origin) ⁻¹' window) :=
  (measurePreserving_horizontalMap origin).quasiMeasurePreserving.ae hinput

theorem VerticallyBandLimited.horizontalTranslate {input : ℝ × ℝ → ℂ} {radius : ℝ}
    (hinput : VerticallyBandLimited input radius) (origin : ℝ) :
    VerticallyBandLimited (horizontalTranslate origin input) radius := by
  obtain ⟨spectrum, hmem, hspec, hband⟩ := hinput
  exact ⟨Erdos352.horizontalTranslate origin spectrum,
    memLp_horizontalTranslate hmem origin,
    (measurePreserving_add_right (volume : Measure ℝ) origin).quasiMeasurePreserving.ae hspec,
    (measurePreserving_horizontalMap origin).quasiMeasurePreserving.ae hband⟩

theorem shearProjectionDoubleDifference_horizontalTranslate (origin shift : ℝ)
    (left right : ℝ × ℝ → ℂ) (line : ℝ × ℝ) :
    shearProjectionDoubleDifference shift (horizontalTranslate origin left)
      (horizontalTranslate origin right) (shearTranslate origin line) =
      shearProjectionDoubleDifference shift left right line := by
  let integrand (coords : ℝ × ℝ) : ℂ :=
    let gap := coords.2 - coords.1
    let ordLeft := line.2 + line.1 * coords.1
    let ordRight := line.2 + line.1 * coords.2
    (gap : ℂ) * (left (coords.1, ordLeft - shift / gap) - left (coords.1, ordLeft)) *
      (right (coords.2, ordRight - shift / gap) - right (coords.2, ordRight))
  dsimp only [shearProjectionDoubleDifference, horizontalTranslate, shearTranslate]
  calc
    _ = ∫ coords : ℝ × ℝ, integrand (coords + (origin, origin)) := by
      congr 1
      funext coords
      simp only [integrand, Prod.fst_add, Prod.snd_add]
      rw [show coords.2 + origin - (coords.1 + origin) = coords.2 - coords.1 by ring]
      rw [show line.2 + origin * line.1 + line.1 * coords.1 =
        line.2 + line.1 * (coords.1 + origin) by ring]
      rw [show line.2 + origin * line.1 + line.1 * coords.2 =
        line.2 + line.1 * (coords.2 + origin) by ring]
    _ = _ := integral_add_right_eq_self integrand (origin, origin)

theorem lintegral_enorm_shearProjectionDoubleDifference_horizontalTranslate (origin shift : ℝ)
    (left right : ℝ × ℝ → ℂ) :
    (∫⁻ line : ℝ × ℝ, ‖shearProjectionDoubleDifference shift (horizontalTranslate origin left)
      (horizontalTranslate origin right) line‖ₑ) =
      ∫⁻ line : ℝ × ℝ, ‖shearProjectionDoubleDifference shift left right line‖ₑ := by
  let integrand (line : ℝ × ℝ) := ‖shearProjectionDoubleDifference shift
    (horizontalTranslate origin left) (horizontalTranslate origin right) line‖ₑ
  calc
    _ = ∫⁻ line, integrand (shearTranslate origin line) :=
      ((measurePreserving_shearTranslate origin).lintegral_comp_emb
        (measurableEmbedding_shearTranslate origin) integrand).symm
    _ = _ := lintegral_congr fun line ↦ by
      dsimp only [integrand]
      rw [shearProjectionDoubleDifference_horizontalTranslate]

theorem ae_shearProjectionDoubleDifference_eq_zero_of_empty_window (shift : ℝ)
    {left right : ℝ × ℝ → ℂ} {leftWindow rightWindow : Set ℝ}
    (hleft : HorizontallySupported left leftWindow)
    (hright : HorizontallySupported right rightWindow)
    (hempty : leftWindow = ∅ ∨ rightWindow = ∅) :
    shearProjectionDoubleDifference shift left right =ᵐ[volume] 0 := by
  rcases hempty with hEmptyLeft | hEmptyRight
  · have hz : left =ᵐ[volume] 0 :=
      Eventually.mono hleft fun _ hp ↦ hp (by simp [hEmptyLeft])
    refine (shearProjectionDoubleDifference_congr_ae shift (right := right) hz
      EventuallyEq.rfl).trans (ae_of_all _ fun line ↦ ?_)
    simp [shearProjectionDoubleDifference]
  · have hz : right =ᵐ[volume] 0 :=
      Eventually.mono hright fun _ hp ↦ hp (by simp [hEmptyRight])
    exact (shearProjectionDoubleDifference_congr_ae shift (left := left) EventuallyEq.rfl hz).trans
      (ae_of_all _ fun line ↦ by simp [shearProjectionDoubleDifference])

end Erdos352
