module

public import Erdos352.Analysis.Fourier.VerticalEnergy
public import Erdos352.Analysis.Integration.DyadicIntervals

import Erdos352.Analysis.Fourier.DyadicEnergy
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

public section

open scoped ENNReal
open MeasureTheory Set

namespace Erdos352

theorem tsum_verticalEnergy_zpow_indicator_le {region : Set (ℝ × ℝ)}
    (hregion : MeasurableSet region) (hvolume : volume region < ∞)
    {shift : ℝ} (hshift : 0 ≤ shift) :
    (∑' scale : ℤ, verticalEnergy shift (2 ^ scale)
      (region.indicator (fun _ ↦ (1 : ℂ)))) ≤
      ENNReal.ofReal (2 * (1 - (2 : ℝ) ^ (-(1 / 100 : ℝ)))⁻¹) * volume region := by
  let input : ℝ × ℝ → ℂ := region.indicator (fun _ ↦ (1 : ℂ))
  have hmem2 : MemLp input 2 volume :=
    memLp_indicator_const 2 hregion (1 : ℂ) (Or.inr hvolume.ne)
  have hint : Integrable input :=
    memLp_one_iff_integrable.mp (memLp_indicator_const 1 hregion (1 : ℂ) (Or.inr hvolume.ne))
  have hnorm : (∫⁻ point, ‖input point‖ₑ ^ 2) = volume region := by
    rw [← setLIntegral_one region, ← lintegral_indicator hregion]
    refine lintegral_congr fun point ↦ ?_
    by_cases hmem : point ∈ region
    · simp only [input, indicator_of_mem hmem, enorm_one, one_pow]
    · simp only [input, indicator_of_notMem hmem, enorm_zero, zero_pow two_ne_zero]
  exact (tsum_verticalEnergy_zpow_le hmem2 hint hshift).trans_eq (by rw [hnorm])

theorem tsum_verticalEnergy_indicator_dyadicInterval (shift : ℝ) (scale : ℤ)
    (input : ℝ × ℝ → ℂ) :
    (∑' index : ℤ, verticalEnergy shift (2 ^ scale)
      ((Prod.fst ⁻¹' dyadicInterval scale index).indicator input)) =
      verticalEnergy shift (2 ^ scale) input := by
  rw [tsum_verticalEnergy_indicator_preimage_fst (measurableSet_dyadicInterval scale)
    (pairwise_disjoint_dyadicInterval scale) shift (2 ^ scale) input, iUnion_dyadicInterval,
    preimage_univ, indicator_univ]

end Erdos352
