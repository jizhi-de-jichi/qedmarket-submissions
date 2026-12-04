module

public import Erdos352.Analysis.Fourier.VerticalFourier
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Erdos352.Analysis.Fourier.VerticalFrequency
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Order.Lattice

public section

open scoped ENNReal Function
open MeasureTheory Set

namespace Erdos352

@[expose] noncomputable def verticalFrequencyWeight (frequency : ℝ) : ℝ :=
  if frequency = 0 then 0 else
    min (frequency ^ (1 / 100 : ℝ)) (frequency ^ (-1 / 100 : ℝ))

@[expose] noncomputable def verticalEnergy (shift scale : ℝ) (input : ℝ × ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ point : ℝ × ℝ,
    ENNReal.ofReal (verticalFrequencyWeight (shift * |point.2| / scale) *
      ‖verticalFourier input point‖ ^ 2)

theorem verticalEnergy_indicator_preimage_fst (shift scale : ℝ) {window : Set ℝ}
    (hwindow : MeasurableSet window) (input : ℝ × ℝ → ℂ) :
    verticalEnergy shift scale ((Prod.fst ⁻¹' window).indicator input) =
      ∫⁻ point : ℝ × ℝ in Prod.fst ⁻¹' window,
        ENNReal.ofReal (verticalFrequencyWeight (shift * |point.2| / scale) *
          ‖verticalFourier input point‖ ^ 2) := by
  unfold verticalEnergy
  rw [verticalFourier_indicator_preimage_fst, ← lintegral_indicator
    (hwindow.preimage measurable_fst)]
  refine lintegral_congr fun point ↦ ?_
  by_cases hpoint : point ∈ Prod.fst ⁻¹' window
  · simp only [indicator_of_mem hpoint]
  · simp only [indicator_of_notMem hpoint, norm_zero, zero_pow two_ne_zero, mul_zero,
      ENNReal.ofReal_zero]

theorem tsum_verticalEnergy_indicator_preimage_fst {ι : Type*} [Countable ι]
    {window : ι → Set ℝ} (hwindow : ∀ index, MeasurableSet (window index))
    (hdisj : Pairwise (Disjoint on window)) (shift scale : ℝ) (input : ℝ × ℝ → ℂ) :
    (∑' index, verticalEnergy shift scale ((Prod.fst ⁻¹' window index).indicator input)) =
      verticalEnergy shift scale ((Prod.fst ⁻¹' ⋃ index, window index).indicator input) := by
  have hpre : Pairwise (Disjoint on fun index ↦ (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' window index) := by
    intro first second hne
    exact disjoint_left.mpr fun point hfirst hsecond ↦
      disjoint_left.mp (hdisj hne) (show point.1 ∈ window first from hfirst) hsecond
  rw [verticalEnergy_indicator_preimage_fst _ _ (MeasurableSet.iUnion hwindow), preimage_iUnion,
    lintegral_iUnion (fun index ↦ (hwindow index).preimage measurable_fst) hpre]
  exact tsum_congr fun index ↦ verticalEnergy_indicator_preimage_fst _ _ (hwindow index) _

theorem measurable_verticalFrequencyWeight : Measurable verticalFrequencyWeight := by
  refine measurable_of_continuousOn_compl_singleton 0 ?_
  have hne : ∀ frequency ∈ ({0} : Set ℝ)ᶜ, frequency ≠ 0 := fun _ hf ↦ hf
  have hpow (exponent : ℝ) : ContinuousOn (fun frequency : ℝ ↦ frequency ^ exponent)
      ({0} : Set ℝ)ᶜ := continuous_id.continuousOn.rpow_const fun _ hf ↦ Or.inl (hne _ hf)
  exact ((hpow (1 / 100)).inf (hpow (-1 / 100))).congr fun _ hf ↦ ite_eq_right (hne _ hf)

private lemma tsum_ofReal_verticalFrequencyWeight_div_zpow_le {frequency : ℝ}
    (hfrequency : 0 ≤ frequency) :
    (∑' scale : ℤ, ENNReal.ofReal (verticalFrequencyWeight (frequency / (2 : ℝ) ^ scale))) ≤
      ENNReal.ofReal (2 * (1 - (2 : ℝ) ^ (-(1 / 100 : ℝ)))⁻¹) := by
  obtain rfl | hpos := hfrequency.eq_or_lt
  · simp [verticalFrequencyWeight]
  have hne (scale : ℤ) : frequency / (2 : ℝ) ^ scale ≠ 0 :=
    div_ne_zero hpos.ne' (zpow_ne_zero _ two_ne_zero)
  simpa only [verticalFrequencyWeight, ite_eq_right (hne _), neg_div] using
    tsum_ofReal_min_rpow_div_zpow_le (by norm_num : (0 : ℝ) < 1 / 100) hpos

theorem tsum_lintegral_verticalFrequencyWeight_div_zpow_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {frequency : α → ℝ} {density : α → ℝ≥0∞} (hfrequency : Measurable frequency)
    (hdensity : AEMeasurable density μ) :
    (∑' scale : ℤ, ∫⁻ point, ENNReal.ofReal
      (verticalFrequencyWeight (|frequency point| / (2 : ℝ) ^ scale)) * density point ∂μ) ≤
      ENNReal.ofReal (2 * (1 - (2 : ℝ) ^ (-(1 / 100 : ℝ)))⁻¹) * ∫⁻ point, density point ∂μ := by
  have habs : Measurable fun point ↦ |frequency point| := continuous_abs.measurable.comp hfrequency
  have hweighted (scale : ℤ) : AEMeasurable (fun point ↦ ENNReal.ofReal
      (verticalFrequencyWeight (|frequency point| / (2 : ℝ) ^ scale)) * density point) μ :=
    ((measurable_verticalFrequencyWeight.comp
      (habs.div_const ((2 : ℝ) ^ scale))).ennreal_ofReal.aemeasurable).mul hdensity
  rw [← lintegral_tsum hweighted, ← lintegral_const_mul'' _ hdensity]
  refine lintegral_mono fun point ↦ ?_
  rw [ENNReal.tsum_mul_right]
  gcongr
  exact tsum_ofReal_verticalFrequencyWeight_div_zpow_le (abs_nonneg _)

end Erdos352
