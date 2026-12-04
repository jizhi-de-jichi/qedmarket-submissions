module

public import Erdos352.Analysis.Fourier.ShearProjection.Plancherel

import Erdos352.Analysis.Integration.FiberScaling
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Erdos352

private noncomputable def ratioCoordinates (point : ℝ × ℝ) : ℝ × ℝ :=
  (point.1 / point.2, point.2)

private theorem measurable_ratioCoordinates : Measurable ratioCoordinates := by
  unfold ratioCoordinates
  fun_prop

private theorem map_ratioCoordinates :
    Measure.map ratioCoordinates volume =
      volume.withDensity (fun point ↦ ENNReal.ofReal |point.2|) := by
  have hnonzero : ∀ᵐ freq : ℝ ∂volume, freq ≠ 0 := by simp [ae_iff]
  apply Measure.ext
  intro region hregion
  let test : ℝ × ℝ → ℝ≥0∞ := region.indicator 1
  have htest : Measurable test := measurable_const.indicator hregion
  rw [← lintegral_indicator_one hregion, lintegral_map (f := test) htest
    measurable_ratioCoordinates, withDensity_apply _ hregion, ← lintegral_indicator hregion]
  calc
    (∫⁻ point : ℝ × ℝ, test (ratioCoordinates point)) =
        ∫⁻ point : ℝ × ℝ, ENNReal.ofReal |point.2| * test point := by
      simpa only [ratioCoordinates, div_eq_mul_inv, mul_comm _ (_⁻¹ : ℝ), inv_inv] using
        lintegral_prod_comp_mul_fst (function := test) htest
          (scale := Inv.inv) measurable_inv (hnonzero.mono fun _ h ↦ inv_ne_zero h)
    _ = _ := by
      apply lintegral_congr
      intro point
      by_cases hpoint : point ∈ region <;> simp [test, hpoint]

theorem integrable_shearProjectionSpectrum_iff {spectrum : ℝ × ℝ → ℂ}
    (hmeas : Measurable spectrum) :
    Integrable (shearProjectionSpectrum spectrum) ↔ Integrable spectrum := by
  let invWeighted (point : ℝ × ℝ) := spectrum point / ((|point.2| : ℝ) : ℂ)
  have hmeas' : Measurable invWeighted := by unfold invWeighted; fun_prop
  change Integrable (invWeighted ∘ ratioCoordinates) ↔ _
  rw [← integrable_map_measure hmeas'.aestronglyMeasurable measurable_ratioCoordinates.aemeasurable,
    map_ratioCoordinates, integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integrable_congr
  have hnonzero : ∀ᵐ freq : ℝ ∂volume, freq ≠ 0 := by simp [ae_iff]
  filter_upwards [(quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae hnonzero]
    with point hpoint
  simp only [invWeighted, ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul]
  rw [mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hpoint))]

theorem integral_mul_shearProjectionSpectrum {spectrum : ℝ × ℝ → ℂ}
    (hspectrum : Measurable spectrum) {weight : ℝ × ℝ → ℂ} (hweight : Measurable weight) :
    (∫ point : ℝ × ℝ, weight point * shearProjectionSpectrum spectrum point) =
      ∫ point : ℝ × ℝ, weight (point.2 * point.1, point.2) * spectrum point := by
  let weighted (point : ℝ × ℝ) := weight (point.2 * point.1, point.2) *
    (spectrum point / ((|point.2| : ℝ) : ℂ))
  have hweighted : Measurable weighted := by unfold weighted; fun_prop
  have hnonzero : ∀ᵐ freq : ℝ ∂volume, freq ≠ 0 := by simp [ae_iff]
  have hplane : ∀ᵐ point : ℝ × ℝ ∂volume, point.2 ≠ 0 :=
    quasiMeasurePreserving_snd.ae hnonzero
  calc
    _ = ∫ point, weighted (ratioCoordinates point) := by
      apply integral_congr_ae
      filter_upwards [hplane] with point hp
      simp [weighted, ratioCoordinates, shearProjectionSpectrum, div_eq_mul_inv,
        mul_left_comm point.2, hp]
    _ = _ := by
      rw [← integral_map measurable_ratioCoordinates.aemeasurable hweighted.aestronglyMeasurable,
        map_ratioCoordinates, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [hplane] with point hp
      rw [ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul]
      dsimp only [weighted]
      have habs : ((|point.2| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr hp
      field_simp

theorem integral_mul_shearProjectionSpectrum_prod {left right : ℝ × ℝ → ℂ}
    (hleft : Measurable left) (hright : Measurable right)
    {weight : (ℝ × ℝ) × (ℝ × ℝ) → ℂ} (hweight : Measurable weight) :
    (∫ pair : (ℝ × ℝ) × (ℝ × ℝ), weight ((pair.1.1 / pair.1.2, pair.1.2),
        (pair.2.1 / pair.2.2, pair.2.2)) *
      (shearProjectionSpectrum left pair.1 * shearProjectionSpectrum right pair.2)) =
    ∫ pair : (ℝ × ℝ) × (ℝ × ℝ), weight pair * (left pair.1 * right pair.2) := by
  let pull := Prod.map ratioCoordinates ratioCoordinates
  let weighted (pair : (ℝ × ℝ) × (ℝ × ℝ)) := weight pair *
    ((left pair.1 / ((|pair.1.2| : ℝ) : ℂ)) * (right pair.2 / ((|pair.2.2| : ℝ) : ℂ)))
  have hpull : Measurable pull := measurable_ratioCoordinates.prodMap measurable_ratioCoordinates
  have hweighted : Measurable weighted := by unfold weighted; fun_prop
  have hmap : Measure.map pull volume = volume.withDensity
      (fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦ ENNReal.ofReal |pair.1.2| * ENNReal.ofReal |pair.2.2|) := by
    change Measure.map pull ((volume : Measure (ℝ × ℝ)).prod volume) = _
    rw [← Measure.map_prod_map volume volume measurable_ratioCoordinates
      measurable_ratioCoordinates, map_ratioCoordinates, prod_withDensity (by fun_prop)
      (by fun_prop)]
    rfl
  change (∫ pair, weighted (pull pair)) = _
  rw [← integral_map hpull.aemeasurable hweighted.aestronglyMeasurable, hmap,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  have hnonzero : ∀ᵐ freq : ℝ ∂volume, freq ≠ 0 := by simp [ae_iff]
  have hplane : ∀ᵐ point : ℝ × ℝ ∂volume, point.2 ≠ 0 :=
    quasiMeasurePreserving_snd.ae hnonzero
  have hfirst : ∀ᵐ pair : (ℝ × ℝ) × (ℝ × ℝ) ∂volume, pair.1.2 ≠ 0 :=
    quasiMeasurePreserving_fst.ae hplane
  have hsecond : ∀ᵐ pair : (ℝ × ℝ) × (ℝ × ℝ) ∂volume, pair.2.2 ≠ 0 :=
    quasiMeasurePreserving_snd.ae hplane
  filter_upwards [hfirst, hsecond]
    with pair hfirst hsecond
  simp only [weighted, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    Complex.real_smul, Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hfirst),
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hsecond)]

end Erdos352
