module

public import Erdos352.Analysis.Fourier.ShearProjection.BandCutoffs
public import Erdos352.Analysis.Fourier.ShearProjection.KernelTail

import Erdos352.Analysis.Fourier.NonstationaryPhaseBox
import Erdos352.Analysis.Fourier.NonstationaryPhaseIteration
import Erdos352.Analysis.Fourier.ShearProjection.KernelScaling
import Erdos352.Analysis.Fourier.ShearProjection.NormalizedPhase
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace Erdos352

private abbrev FrequencyBox := Fin 4 → ℝ
private abbrev FrequencyPair := (ℝ × ℝ) × (ℝ × ℝ)

private def frequencyPair : FrequencyBox ≃ᵐ FrequencyPair :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) finSumFinEquiv.symm).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).trans
      (MeasurableEquiv.finTwoArrow.prodCongr MeasurableEquiv.finTwoArrow))

private theorem measurePreserving_frequencyPair : MeasurePreserving frequencyPair :=
  ((volume_preserving_finTwoArrow ℝ).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).comp
      (volume_measurePreserving_piCongrLeft _ finSumFinEquiv.symm))

private theorem frequencyPair_apply (point : FrequencyBox) :
    frequencyPair point = ((point 0, point 1), (point 2, point 3)) := rfl

private theorem norm_vec_displacement (point : FrequencyPair) :
    ‖(![point.1.1, point.1.2, point.2.1, point.2.2] : FrequencyBox)‖ = ‖point‖ := by
  let tuple : FrequencyBox := ![point.1.1, point.1.2, point.2.1, point.2.2]
  change ‖tuple‖ = ‖point‖
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro index
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
    fin_cases index
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · simp only [Prod.norm_def, max_le_iff]
    exact ⟨⟨norm_le_pi_norm tuple 0, norm_le_pi_norm tuple 1⟩,
      norm_le_pi_norm tuple 2, norm_le_pi_norm tuple 3⟩

private theorem norm_integral_exp_neg_le_of_linear {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {parameters : Set E}
    (hparameters : IsCompact parameters) (extent : ℝ) {amplitude : E × FrequencyBox → ℂ}
    {phase : Fin 4 → E × FrequencyBox → ℝ}
    (hamplitude : ContDiff ℝ ∞ amplitude) (hphase : ∀ index, ContDiff ℝ ∞ (phase index))
    (hsupport : ∀ parameter ∈ parameters,
      support (fun point ↦ amplitude (parameter, point)) ⊆
        Set.pi univ (fun _ ↦ Icc (-extent) extent)) :
    ∃ radius : ℝ, 1 ≤ radius ∧ ∃ bound : ℝ, 0 ≤ bound ∧
      ∀ parameter ∈ parameters, ∀ {rate : ℝ} {rates displacement : FrequencyBox},
        0 < rate → (∀ index, rate ≤ rates index) → radius ≤ ‖displacement‖ →
        ∀ {nonlinear : FrequencyBox → ℝ}, Continuous nonlinear →
          (∀ index, ∃ offset : (Fin 3 → ℝ) → ℝ,
            ∀ point ∈ support (fun point ↦ amplitude (parameter, point)),
              nonlinear point = rates index * phase index (parameter, point) +
                offset (index.removeNth point)) →
          ‖∫ point, Complex.exp
            (((∑ index, rates index * (displacement index * point index)) - nonlinear point :
              ℝ) * Complex.I) * amplitude (parameter, point)‖ ≤
            bound / (rate * ‖displacement‖) ^ (20 : ℕ) := by
  obtain ⟨radius, hradius, bound, hbound, hestimate⟩ :=
    exists_norm_integral_exp_le_of_large_displacement hparameters (-extent) extent 20
      hamplitude (fun index ↦ (hphase index).neg) hsupport
  refine ⟨radius, hradius, bound, hbound, ?_⟩
  intro parameter hparameter rate rates displacement hrate hrates hdisp nonlinear hcont hsplit
  refine hestimate parameter hparameter hrate hrates hdisp (by fun_prop) ?_
  intro index
  obtain ⟨offset, hoffset⟩ := hsplit index
  refine ⟨fun rest ↦ (∑ coordinate ∈ Finset.univ.erase index, rates coordinate *
    (displacement coordinate * index.insertNth (α := fun _ ↦ ℝ) 0 rest coordinate)) -
      offset rest, ?_⟩
  intro point hpoint
  dsimp only
  rw [hoffset point hpoint, ← Finset.add_sum_erase _ _ (Finset.mem_univ index)]
  have ht : (∑ coordinate ∈ Finset.univ.erase index, rates coordinate *
      (displacement coordinate *
        index.insertNth (α := fun _ ↦ ℝ) 0 (index.removeNth point) coordinate)) =
      ∑ coordinate ∈ Finset.univ.erase index,
        rates coordinate * (displacement coordinate * point coordinate) := by
    apply Finset.sum_congr rfl
    intro coordinate hcoordinate
    rw [Fin.insertNth_removeNth, Function.update_of_ne (Finset.mem_erase.mp hcoordinate).1]
  rw [ht]
  ring

private theorem integral_eq_integral_frequencyPair (integrand : FrequencyPair → ℂ) :
    (∫ point, integrand (frequencyPair point)) = ∫ point, integrand point :=
  measurePreserving_frequencyPair.integral_comp' integrand

private theorem phasedShearKernel_eq_smul_integral_normalized (phase : Fin 3)
    {leftCutoff rightCutoff : ℝ × ℝ → ℂ} (hleft : Measurable leftCutoff)
    (hright : Measurable rightCutoff) {high low scale : ℝ} (hhigh : 0 < high)
    (hlow : 0 < low) (hscale : 0 < scale) (anchor : ℝ) (shift : FrequencyPair)
    (amplitude : FrequencyBox → ℂ) (nonlinear : FrequencyBox → ℝ)
    (heq : ∀ point,
      phasedShearSymbol phase leftCutoff rightCutoff
          (shearFrequencyDilation high low scale anchor (frequencyPair point)) =
        Complex.exp ((-nonlinear point : ℝ) * Complex.I) * amplitude point) :
    let rates : FrequencyBox := ![2 * Real.pi * high, 2 * Real.pi * high,
      2 * Real.pi * low, 2 * Real.pi * low]
    let displacement : FrequencyBox := ![shift.1.1, shift.1.2, shift.2.1 / scale,
      shift.2.2 + anchor * shift.2.1]
    phasedShearKernel phase leftCutoff rightCutoff shift = (high ^ 2 * low ^ 2 / scale) •
      ∫ point, Complex.exp ((((∑ index, rates index * (displacement index * point index)) -
        nonlinear point : ℝ) : ℂ) * Complex.I) * amplitude point := by
  dsimp only
  rw [phasedShearKernel_eq_smul_integral_shearFrequencyDilation phase hleft hright hhigh hlow
    hscale anchor, ← integral_eq_integral_frequencyPair]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun point ↦ ?_)
  dsimp only
  rw [heq, mul_right_comm, ← Complex.exp_add, frequencyPair_apply]
  congr 2
  rw [Fin.sum_univ_four]
  change _ = ((((2 * Real.pi * high * (shift.1.1 * point 0) +
      2 * Real.pi * high * (shift.1.2 * point 1) +
      2 * Real.pi * low * (shift.2.1 / scale * point 2) +
      2 * Real.pi * low * ((shift.2.2 + anchor * shift.2.1) * point 3)) -
        nonlinear point : ℝ) : ℂ) * Complex.I)
  push_cast
  ring

private theorem bandCutoff_norm_mem {angular vertical : ℝ → ℝ} {point : ℝ × ℝ}
    {center radius : ℝ} (hne : shearBandCutoff angular vertical center radius point ≠ 0) :
    point.1 / point.2 - center ∈ tsupport angular ∧ point.2 / radius ∈ tsupport vertical := by
  refine ⟨subset_closure ?_, subset_closure ?_⟩
  · intro hzero
    exact hne (by simp [shearBandCutoff, hzero])
  · intro hzero
    exact hne (by simp [shearBandCutoff, hzero])

private theorem div_scaled_pair {rate : ℝ} (hrate : 0 < rate) (horizontal vertical : ℝ) :
    rate * horizontal / (rate * vertical) = horizontal / vertical := by
  rw [mul_div_mul_left _ _ hrate.ne']

private theorem norm_kernel_le_of_normalized {high low scale anchor bound : ℝ}
    (hhigh : 0 < high) (hlow : 0 < low) (hscale : 0 < scale) (hbound : 0 ≤ bound)
    {kernel : ℂ} {value : ℂ} (heq : kernel = (high ^ 2 * low ^ 2 / scale) • value)
    {shift : FrequencyPair} (htail : 1 ≤ ‖(shift.1, shearDisplacement scale anchor shift.2)‖)
    (hvalue : ‖value‖ ≤ bound /
      (2 * Real.pi * low * ‖(shift.1, shearDisplacement scale anchor shift.2)‖) ^ (20 : ℕ)) :
    ‖kernel‖ₑ ≤ ENNReal.ofReal (bound * 2 ^ (20 : ℕ)) *
      ENNReal.ofReal (high ^ 2 * low ^ 2 / scale * low ^ (-20 : ℝ)) *
      ENNReal.ofReal ((1 + ‖(shift.1, shearDisplacement scale anchor shift.2)‖) ^ (-20 : ℝ)) := by
  let size := ‖(shift.1, shearDisplacement scale anchor shift.2)‖
  change ‖value‖ ≤ bound / (2 * Real.pi * low * size) ^ (20 : ℕ) at hvalue
  have hs : 0 < size := zero_lt_one.trans_le htail
  have hp : 0 ≤ high ^ 2 * low ^ 2 / scale := by positivity
  have hscalar : bound / (2 * Real.pi * low * size) ^ (20 : ℕ) ≤
      (bound * 2 ^ (20 : ℕ)) * low ^ (-20 : ℝ) * (1 + size) ^ (-20 : ℝ) := by
    have hden : low * (1 + size) ≤ 2 * (2 * Real.pi * low * size) := by
      have hsize : 1 + size ≤ 2 * size := by linarith only [htail]
      calc
        _ ≤ low * (2 * size) := mul_le_mul_of_nonneg_left hsize hlow.le
        _ ≤ _ := by
          have hm := mul_le_mul_of_nonneg_right Real.pi_gt_three.le
            (show 0 ≤ low * size by positivity)
          linarith only [hm, mul_nonneg hlow.le hs.le]
    have hpow := pow_le_pow_left₀ (show 0 ≤ low * (1 + size) by positivity) hden 20
    rw [show (-20 : ℝ) = -(↑(20 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hlow.le, Real.rpow_neg (by positivity : 0 ≤ 1 + size),
      Real.rpow_natCast, Real.rpow_natCast, mul_assoc (bound * _), ← mul_inv,
      ← div_eq_mul_inv, ← mul_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hright : (2 * (2 * Real.pi * low * size)) ^ (20 : ℕ) =
        2 ^ (20 : ℕ) * (2 * Real.pi * low * size) ^ (20 : ℕ) := mul_pow _ _ _
    rw [hright] at hpow
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpow hbound
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ bound * 2 ^ (20 : ℕ)),
    ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, heq, norm_smul,
    Real.norm_of_nonneg hp]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (high ^ 2 * low ^ 2 / scale) *
        ((bound * 2 ^ (20 : ℕ)) * low ^ (-20 : ℝ) * (1 + size) ^ (-20 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hvalue.trans hscalar) hp
    _ = _ := by ring

private theorem phase_eq_exp (numerator gap : ℝ) :
    reciprocalShearPhase numerator gap =
      Complex.exp ((-(2 * Real.pi * (numerator / gap)) : ℝ) * Complex.I) := by
  unfold reciprocalShearPhase
  congr 1
  push_cast
  ring

private theorem abs_horizontal_le {horizontal vertical bound : ℝ} (hne : vertical ≠ 0)
    (hratio : |horizontal / vertical| ≤ bound) (hvertical : |vertical| ≤ 4)
    (hbound : 0 ≤ bound) : |horizontal| ≤ 4 * bound := by
  calc
    _ = |horizontal / vertical| * |vertical| := by
      rw [← abs_mul, div_mul_cancel₀ _ hne]
    _ ≤ bound * 4 := mul_le_mul hratio hvertical (abs_nonneg _) hbound
    _ = _ := mul_comm _ _

private theorem norm_mem_of_bandCutoff {angular vertical : ℝ → ℝ} {lower upper rate : ℝ}
    (hrate : 0 < rate) (hangular : tsupport angular ⊆ Icc lower upper)
    (hvertical : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4})
    {horizontal ordinate : ℝ}
    (hne : shearBandCutoff angular vertical 0 rate (rate * horizontal, rate * ordinate) ≠ 0) :
    horizontal / ordinate ∈ Icc lower upper ∧ |ordinate| ∈ Icc (1 / 4) 4 := by
  obtain ⟨hangle, hvert⟩ := bandCutoff_norm_mem hne
  rw [div_scaled_pair hrate, sub_zero] at hangle
  dsimp only at hvert
  rw [mul_div_cancel_left₀ _ hrate.ne'] at hvert
  exact ⟨hangular hangle, hvertical hvert⟩

private theorem measurable_shearBandCutoff {angular vertical : ℝ → ℝ}
    (hangular : Measurable angular) (hvertical : Measurable vertical) (rate : ℝ) :
    Measurable (shearBandCutoff angular vertical 0 rate) := by
  unfold shearBandCutoff
  fun_prop

private theorem isotropic_numerator (phase : Fin 3) {high low : ℝ} (hlow : low ≠ 0)
    (first second : ℝ) :
    low * ((if phase = 2 then 0 else high / low) * first +
      (if phase = 1 then 0 else 1) * second) =
        ![high * first + low * second, high * first, low * second] phase := by
  have hprod : low * (high / low) = high := by field_simp
  fin_cases phase
  · change low * (high / low * first + 1 * second) = high * first + low * second
    rw [mul_add, one_mul, ← mul_assoc, hprod]
  · change low * (high / low * first + 0 * second) = high * first
    rw [zero_mul, add_zero, ← mul_assoc, hprod]
  · change low * (0 * first + 1 * second) = low * second
    rw [zero_mul, one_mul, zero_add]

private theorem isotropic_symbol_eq (phase : Fin 3) {high low upper : ℝ} (hhigh : 0 < high)
    (hlow : 0 < low) {leftAngular rightAngular vertical inverse : ℝ → ℝ}
    (hleftSupp : tsupport leftAngular ⊆ Icc (-upper - 1 / 4) (-3 / 4))
    (hrightSupp : tsupport rightAngular ⊆ Icc (-1 / 4) (upper - 3 / 4))
    (hverticalSupp : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4})
    (hinverse : EqOn inverse Inv.inv {value | 1 / 4 ≤ |value|}) (point : FrequencyBox) :
    let left := point 0 * inverse (point 1)
    let right := point 2 * inverse (point 3)
    let gap := right - left
    let amplitude := gap * (leftAngular left * vertical (point 1)) *
      (rightAngular right * vertical (point 3))
    let numerator := (if phase = 2 then 0 else high / low) * point 1 +
      (if phase = 1 then 0 else 1) * point 3
    phasedShearSymbol phase (shearBandCutoff leftAngular vertical 0 high)
        (shearBandCutoff rightAngular vertical 0 low)
        (shearFrequencyDilation high low 1 0 (frequencyPair point)) =
      Complex.exp ((-(2 * Real.pi * low * (numerator * inverse gap)) : ℝ) * Complex.I) *
        Complex.ofRealCLM amplitude := by
  dsimp only
  rw [frequencyPair_apply]
  simp only [shearFrequencyDilation, div_one, zero_mul, add_zero]
  let leftCutoff := shearBandCutoff leftAngular vertical 0 high
  let rightCutoff := shearBandCutoff rightAngular vertical 0 low
  let freqLeft := (high * point 0, high * point 1)
  let freqRight := (low * point 2, low * point 3)
  let left := point 0 * inverse (point 1)
  let right := point 2 * inverse (point 3)
  let gap := right - left
  let coefficient := (if phase = 2 then 0 else high / low) * point 1 +
    (if phase = 1 then 0 else 1) * point 3
  change phasedShearSymbol phase leftCutoff rightCutoff (freqLeft, freqRight) =
    Complex.exp ((-(2 * Real.pi * low * (coefficient * inverse gap)) : ℝ) * Complex.I) *
      Complex.ofRealCLM (gap * (leftAngular left * vertical (point 1)) *
        (rightAngular right * vertical (point 3)))
  by_cases hfirst : |point 1| ∈ Icc (1 / 4 : ℝ) 4
  swap
  · have hvert : vertical (point 1) = 0 := by
      by_contra hne
      exact hfirst (hverticalSupp (subset_closure hne))
    have hzero : leftCutoff freqLeft = 0 := by
      by_contra hne
      exact hfirst (norm_mem_of_bandCutoff hhigh hleftSupp hverticalSupp hne).2
    simp [phasedShearSymbol, hzero, hvert]
  by_cases hsecond : |point 3| ∈ Icc (1 / 4 : ℝ) 4
  swap
  · have hvert : vertical (point 3) = 0 := by
      by_contra hne
      exact hsecond (hverticalSupp (subset_closure hne))
    have hzero : rightCutoff freqRight = 0 := by
      by_contra hne
      exact hsecond (norm_mem_of_bandCutoff hlow hrightSupp hverticalSupp hne).2
    simp [phasedShearSymbol, hzero, hvert]
  have hl : left = point 0 / point 1 := by
    dsimp only [left]
    rw [hinverse hfirst.1, div_eq_mul_inv]
  have hr : right = point 2 / point 3 := by
    dsimp only [right]
    rw [hinverse hsecond.1, div_eq_mul_inv]
  have hlc : leftCutoff freqLeft = Complex.ofRealCLM (leftAngular left) *
      Complex.ofRealCLM (vertical (point 1)) := by
    simp [leftCutoff, freqLeft, shearBandCutoff, hl, div_scaled_pair hhigh,
      mul_div_cancel_left₀ _ hhigh.ne']
  have hrc : rightCutoff freqRight = Complex.ofRealCLM (rightAngular right) *
      Complex.ofRealCLM (vertical (point 3)) := by
    simp [rightCutoff, freqRight, shearBandCutoff, hr, div_scaled_pair hlow,
      mul_div_cancel_left₀ _ hlow.ne']
  by_cases hla : leftAngular left = 0
  · simp [phasedShearSymbol, hlc, hla]
  by_cases hra : rightAngular right = 0
  · simp [phasedShearSymbol, hrc, hra]
  have hgapPos : 1 / 2 ≤ gap := by
    have hla' := (hleftSupp (subset_closure hla)).2
    have hra' := (hrightSupp (subset_closure hra)).1
    dsimp only [gap]
    linarith only [hla', hra']
  have hinv := hinverse (show 1 / 4 ≤ |gap| by linarith only [hgapPos, le_abs_self gap])
  have hgapEq : freqRight.1 / freqRight.2 - freqLeft.1 / freqLeft.2 = gap := by
    dsimp only [freqLeft, freqRight, gap]
    rw [div_scaled_pair hhigh, div_scaled_pair hlow, hl, hr]
  have hnum : low * coefficient = ![freqLeft.2 + freqRight.2, freqLeft.2, freqRight.2] phase :=
    isotropic_numerator phase hlow.ne' (point 1) (point 3)
  have hfullEq : 2 * Real.pi * low * (coefficient * inverse gap) =
      2 * Real.pi * (![freqLeft.2 + freqRight.2, freqLeft.2, freqRight.2] phase / gap) := by
    rw [hinv, ← hnum, div_eq_mul_inv]
    ring
  rw [phasedShearSymbol, hgapEq, phase_eq_exp, ← hfullEq, hlc, hrc]
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]
  ring

theorem exists_enorm_phasedShearKernel_le_of_isotropic {upper : ℝ}
    {leftAngular rightAngular vertical : ℝ → ℝ}
    (hleft : ContDiff ℝ ∞ leftAngular) (hright : ContDiff ℝ ∞ rightAngular)
    (hvertical : ContDiff ℝ ∞ vertical)
    (hleftSupp : tsupport leftAngular ⊆ Icc (-upper - 1 / 4) (-3 / 4))
    (hrightSupp : tsupport rightAngular ⊆ Icc (-1 / 4) (upper - 3 / 4))
    (hverticalSupp : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4}) :
    ∃ radius : ℝ, 1 ≤ radius ∧ ∃ bound : ℝ≥0∞, bound < ⊤ ∧
      ∀ {high low : ℝ}, 0 < low → low ≤ high → ∀ (phase : Fin 3),
        (high / low ≤ 64 ∨ phase = 2) →
        ∀ shift : (ℝ × ℝ) × (ℝ × ℝ), radius ≤ ‖shift‖ →
          ‖phasedShearKernel phase (shearBandCutoff leftAngular vertical 0 high)
            (shearBandCutoff rightAngular vertical 0 low) shift‖ₑ ≤
              bound * ENNReal.ofReal (high ^ 2 * low ^ 2 * low ^ (-20 : ℝ)) *
                ENNReal.ofReal ((1 + ‖shift‖) ^ (-20 : ℝ)) := by
  obtain ⟨inverse, hinverse, hinverseEq⟩ :=
    exists_contDiff_eqOn_inv_abs_ge (by norm_num : (0 : ℝ) < 1 / 4)
  let leftRatio (point : FrequencyBox) := point 0 * inverse (point 1)
  let rightRatio (point : FrequencyBox) := point 2 * inverse (point 3)
  let gap (point : FrequencyBox) := rightRatio point - leftRatio point
  let amp (point : FrequencyBox) : ℂ := Complex.ofRealCLM
    (gap point * (leftAngular (leftRatio point) * vertical (point 1)) *
      (rightAngular (rightRatio point) * vertical (point 3)))
  let nonlinear (point : ((ℝ × ℝ) × ℝ) × FrequencyBox) : ℝ :=
    (point.1.1.1 * point.2 1 + point.1.1.2 * point.2 3) * inverse (gap point.2)
  let extent := 4 * (|upper| + 1)
  let parameters : Set ((ℝ × ℝ) × ℝ) := (Icc 0 64 ×ˢ Icc 0 1) ×ˢ Icc 0 1
  have hlam : ContDiff ℝ ∞ leftRatio := (contDiff_apply ℝ ℝ 0).mul
    (hinverse.comp (contDiff_apply ℝ ℝ 1))
  have hram : ContDiff ℝ ∞ rightRatio := (contDiff_apply ℝ ℝ 2).mul
    (hinverse.comp (contDiff_apply ℝ ℝ 3))
  have hgap : ContDiff ℝ ∞ gap := hram.sub hlam
  have hamp : ContDiff ℝ ∞ amp := by
    unfold amp
    exact Complex.ofRealCLM.contDiff.comp ((hgap.mul ((hleft.comp hlam).mul
      (hvertical.comp (contDiff_apply ℝ ℝ 1)))).mul ((hright.comp hram).mul
      (hvertical.comp (contDiff_apply ℝ ℝ 3))))
  have hnonlinear : ContDiff ℝ ∞ nonlinear := by
    unfold nonlinear
    have hrec : ContDiff ℝ ∞ (fun point : ((ℝ × ℝ) × ℝ) × FrequencyBox ↦
        inverse (gap point.2)) := (hinverse.comp hgap).comp contDiff_snd
    refine ContDiff.mul ?_ hrec
    exact ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).mul
      ((contDiff_apply ℝ ℝ 1).comp contDiff_snd)).add
      ((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).mul
        ((contDiff_apply ℝ ℝ 3).comp contDiff_snd))
  have habs : ∀ point : FrequencyBox, amp point ≠ 0 →
      |point 1| ∈ Icc (1 / 4 : ℝ) 4 ∧ |point 3| ∈ Icc (1 / 4 : ℝ) 4 := by
    intro point hpoint
    exact ⟨hverticalSupp (subset_closure fun hz ↦ hpoint (by simp [amp, hz])),
      hverticalSupp (subset_closure fun hz ↦ hpoint (by simp [amp, hz]))⟩
  have hratio (point : FrequencyBox) (hpoint : amp point ≠ 0) :
      leftRatio point = point 0 / point 1 ∧ rightRatio point = point 2 / point 3 := by
    obtain ⟨hfirst, hsecond⟩ := habs point hpoint
    dsimp only [leftRatio, rightRatio]
    rw [hinverseEq hfirst.1, hinverseEq hsecond.1]
    exact ⟨(div_eq_mul_inv _ _).symm, (div_eq_mul_inv _ _).symm⟩
  have hsupp (point : FrequencyBox) (hpoint : amp point ≠ 0) :
      point ∈ Set.pi univ (fun _ ↦ Icc (-extent) extent) := by
    obtain ⟨hfirst, hsecond⟩ := habs point hpoint
    obtain ⟨hl, hr⟩ := hratio point hpoint
    have hleftMem := hleftSupp (subset_closure (show leftRatio point ∈ support leftAngular from
      fun hz ↦ hpoint (by simp [amp, hz])))
    have hrightMem := hrightSupp (subset_closure (show rightRatio point ∈ support rightAngular from
      fun hz ↦ hpoint (by simp [amp, hz])))
    have hlabs : |point 0 / point 1| ≤ |upper| + 1 := by
      rw [← hl, abs_le]
      exact ⟨by linarith only [hleftMem.1, le_abs_self upper],
        by linarith only [hleftMem.2, abs_nonneg upper]⟩
    have hrabs : |point 2 / point 3| ≤ |upper| + 1 := by
      rw [← hr, abs_le]
      exact ⟨by linarith only [hrightMem.1, abs_nonneg upper],
        by linarith only [hrightMem.2, le_abs_self upper]⟩
    have hne {value : ℝ} (hv : |value| ∈ Icc (1 / 4 : ℝ) 4) : value ≠ 0 := by
      intro hz
      have := hv.1
      norm_num [hz] at this
    intro index _
    change point index ∈ Icc (-extent) extent
    apply abs_le.mp
    have hextent : 4 ≤ extent := by dsimp only [extent]; linarith only [abs_nonneg upper]
    fin_cases index
    · exact abs_horizontal_le (hne hfirst) hlabs hfirst.2 (by positivity)
    · exact hfirst.2.trans hextent
    · exact abs_horizontal_le (hne hsecond) hrabs hsecond.2 (by positivity)
    · exact hsecond.2.trans hextent
  let phases (index : Fin 4) (point : ((ℝ × ℝ) × ℝ) × FrequencyBox) :=
    (if index.val < 2 then point.1.2 else 1) * nonlinear point
  have hphases (index : Fin 4) : ContDiff ℝ ∞ (phases index) := by
    unfold phases
    split
    · exact (contDiff_snd.comp contDiff_fst).mul hnonlinear
    · exact contDiff_const.mul hnonlinear
  obtain ⟨radius, hradius, bound, hbound, hestimate⟩ :=
    norm_integral_exp_neg_le_of_linear (parameters := parameters)
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) extent
      (hamp.comp contDiff_snd) hphases (fun _ _ _ ↦ hsupp _)
  refine ⟨radius, hradius, ENNReal.ofReal (bound * 2 ^ (20 : ℕ)), ENNReal.ofReal_lt_top, ?_⟩
  intro high low hlow hle phase hcase shift hshift
  have hhigh := hlow.trans_le hle
  let leftCutoff := shearBandCutoff leftAngular vertical 0 high
  let rightCutoff := shearBandCutoff rightAngular vertical 0 low
  have hleftM : Measurable leftCutoff :=
    measurable_shearBandCutoff hleft.continuous.measurable hvertical.continuous.measurable _
  have hrightM : Measurable rightCutoff :=
    measurable_shearBandCutoff hright.continuous.measurable hvertical.continuous.measurable _
  let parameter : (ℝ × ℝ) × ℝ :=
    ((if phase = 2 then 0 else high / low, if phase = 1 then 0 else 1), low / high)
  have hparameter : parameter ∈ parameters := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨by positivity, (div_le_one hhigh).2 hle⟩⟩
    · dsimp [parameter]; split <;> positivity
    · dsimp [parameter]; split
      · norm_num
      · exact hcase.resolve_right (by assumption)
    · dsimp [parameter]; split <;> norm_num
  let rates : FrequencyBox := ![2 * Real.pi * high, 2 * Real.pi * high,
    2 * Real.pi * low, 2 * Real.pi * low]
  let displacement : FrequencyBox := ![shift.1.1, shift.1.2, shift.2.1, shift.2.2]
  have hdisp : ‖displacement‖ = ‖shift‖ := norm_vec_displacement shift
  let full (point : FrequencyBox) := 2 * Real.pi * low * nonlinear (parameter, point)
  have hfull : Continuous full := continuous_const.mul
    (hnonlinear.continuous.comp (continuous_const.prodMk continuous_id))
  have hrate : 0 < 2 * Real.pi * low := by positivity
  have hrates (index : Fin 4) : 2 * Real.pi * low ≤ rates index := by
    have hc := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * Real.pi by positivity)
    fin_cases index
    · exact hc
    · exact hc
    · exact le_rfl
    · exact le_rfl
  have hsplit (index : Fin 4) : ∃ offset : (Fin 3 → ℝ) → ℝ,
      ∀ point ∈ support (fun point ↦ amp point),
        full point = rates index * phases index (parameter, point) +
          offset (index.removeNth point) := by
    refine ⟨0, fun point _ ↦ ?_⟩
    have hc : 2 * Real.pi * high * (low / high) = 2 * Real.pi * low := by field_simp
    fin_cases index
    · change _ = 2 * Real.pi * high * ((low / high) * _) + 0
      rw [add_zero, ← mul_assoc, hc]
    · change _ = 2 * Real.pi * high * ((low / high) * _) + 0
      rw [add_zero, ← mul_assoc, hc]
    · change _ = 2 * Real.pi * low * (1 * _) + 0
      rw [add_zero, one_mul]
    · change _ = 2 * Real.pi * low * (1 * _) + 0
      rw [add_zero, one_mul]
  have hphaseEq (point : FrequencyBox) :
      phasedShearSymbol phase leftCutoff rightCutoff
          (shearFrequencyDilation high low 1 0 (frequencyPair point)) =
        Complex.exp ((-full point : ℝ) * Complex.I) * amp point :=
    isotropic_symbol_eq phase hhigh hlow hleftSupp hrightSupp hverticalSupp hinverseEq point
  have heq := phasedShearKernel_eq_smul_integral_normalized phase hleftM hrightM hhigh hlow
    (show (0 : ℝ) < 1 by norm_num) 0 shift amp full hphaseEq
  have hvalue := hestimate parameter hparameter (rates := rates) (displacement := displacement)
    hrate hrates (by rw [hdisp]; exact hshift) hfull hsplit
  rw [hdisp] at hvalue
  have hshear : shearDisplacement 1 0 shift.2 = shift.2 := by
    simp only [shearDisplacement, div_one, zero_mul, add_zero, Prod.mk.eta]
  have hfin := norm_kernel_le_of_normalized (scale := 1) (anchor := 0) hhigh hlow zero_lt_one
    hbound heq (shift := shift) (by rw [hshear]; exact hradius.trans hshift) (by
      rw [hshear]
      simpa only [rates, displacement, Function.comp_apply, div_one, zero_mul, add_zero,
        Prod.mk.eta] using hvalue)
  simpa only [hshear, div_one] using hfin

theorem exists_lintegral_enorm_phasedShearKernel_tail_le_of_isotropic {upper : ℝ}
    {leftAngular rightAngular vertical : ℝ → ℝ}
    (hleft : ContDiff ℝ ∞ leftAngular) (hright : ContDiff ℝ ∞ rightAngular)
    (hvertical : ContDiff ℝ ∞ vertical)
    (hleftSupp : tsupport leftAngular ⊆ Icc (-upper - 1 / 4) (-3 / 4))
    (hrightSupp : tsupport rightAngular ⊆ Icc (-1 / 4) (upper - 3 / 4))
    (hverticalSupp : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4}) :
    ∃ radius : ℝ, 1 ≤ radius ∧ ∃ constant : ℝ≥0∞, constant < ⊤ ∧
      ∀ {high low : ℝ}, 1 ≤ low → low ≤ high → high ≤ low ^ 3 → ∀ phase : Fin 3,
        (high / low ≤ 64 ∨ phase = 2) →
        (∫⁻ shift in {shift : (ℝ × ℝ) × (ℝ × ℝ) |
            radius < ‖shift.1‖ ∨ radius < ‖shift.2‖},
          ‖phasedShearKernel phase (shearBandCutoff leftAngular vertical 0 high)
            (shearBandCutoff rightAngular vertical 0 low) shift‖ₑ) ≤
          constant * ENNReal.ofReal (low ^ (-12 : ℝ)) := by
  obtain ⟨radius, hradius, bound, hbound, hpoint⟩ :=
    exists_enorm_phasedShearKernel_le_of_isotropic hleft hright hvertical
      hleftSupp hrightSupp hverticalSupp
  obtain ⟨constant, hfinite, htail⟩ :=
    exists_lintegral_enorm_shearDisplacement_tail_le_of_high_bands
  refine ⟨radius, hradius, constant * bound, ENNReal.mul_lt_top hfinite hbound, ?_⟩
  intro high low hlow hle hcube phase hcase
  let region : Set FrequencyPair := {shift | radius < ‖shift.1‖ ∨ radius < ‖shift.2‖}
  have hregion : MeasurableSet region :=
    (measurableSet_lt measurable_const (continuous_norm.comp continuous_fst).measurable).union
      (measurableSet_lt measurable_const (continuous_norm.comp continuous_snd).measurable)
  refine htail hlow hle hcube zero_lt_one 0 hregion _ bound (fun shift hshift ↦ ?_)
  have hshift' : radius ≤ ‖shift‖ := by
    rw [Prod.norm_def]
    exact hshift.elim (fun h ↦ h.le.trans (le_max_left _ _))
      (fun h ↦ h.le.trans (le_max_right _ _))
  simpa only [shearDisplacement, div_one, zero_mul, add_zero, Prod.mk.eta] using
    hpoint (zero_lt_one.trans_le hlow) hle phase hcase shift hshift'

private abbrev AngularParameters := (ℝ × ℝ) × ℝ

private def angularLeftRatio (inverse : ℝ → ℝ) (point : FrequencyBox) : ℝ :=
  point 0 * inverse (point 1)

private def angularOffset (inverse : ℝ → ℝ) (point : FrequencyBox) : ℝ :=
  point 2 * inverse (point 3)

private noncomputable def angularRightRatio (inverse : ℝ → ℝ)
    (point : AngularParameters × FrequencyBox) : ℝ :=
  point.1.1.1 + point.1.1.2 * angularOffset inverse point.2

private noncomputable def angularAmplitude (inverse left right vertical bump : ℝ → ℝ)
    (point : AngularParameters × FrequencyBox) : ℂ := Complex.ofRealCLM
  ((angularRightRatio inverse point - angularLeftRatio inverse point.2) *
    (left (angularLeftRatio inverse point.2) * vertical (point.2 1)) *
    ((right (angularRightRatio inverse point) * bump (angularOffset inverse point.2)) *
      vertical (point.2 3)))

private theorem contDiff_angularAmplitude {inverse left right vertical bump : ℝ → ℝ}
    (hi : ContDiff ℝ ∞ inverse) (hl : ContDiff ℝ ∞ left) (hr : ContDiff ℝ ∞ right)
    (hv : ContDiff ℝ ∞ vertical) (hb : ContDiff ℝ ∞ bump) :
    ContDiff ℝ ∞ (angularAmplitude inverse left right vertical bump) := by
  have hleft : ContDiff ℝ ∞ (angularLeftRatio inverse) :=
    (contDiff_apply ℝ ℝ 0).mul (hi.comp (contDiff_apply ℝ ℝ 1))
  have hoff : ContDiff ℝ ∞ (angularOffset inverse) :=
    (contDiff_apply ℝ ℝ 2).mul (hi.comp (contDiff_apply ℝ ℝ 3))
  have hright : ContDiff ℝ ∞ (angularRightRatio inverse) := by
    unfold angularRightRatio
    exact (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).add
      ((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).mul (hoff.comp contDiff_snd))
  unfold angularAmplitude
  apply Complex.ofRealCLM.contDiff.comp
  exact ContDiff.mul ((hright.sub (hleft.comp contDiff_snd)).mul
    ((hl.comp (hleft.comp contDiff_snd)).mul (hv.comp ((contDiff_apply ℝ ℝ 1).comp contDiff_snd))))
    (((hr.comp hright).mul (hb.comp (hoff.comp contDiff_snd))).mul
      (hv.comp ((contDiff_apply ℝ ℝ 3).comp contDiff_snd)))

private theorem mem_of_angularAmplitude_ne {inverse left right vertical bump : ℝ → ℝ}
    {upper : ℝ} {parameter : AngularParameters} {point : FrequencyBox}
    (hl : tsupport left ⊆ Icc (-upper - 1 / 4) (-3 / 4))
    (hr : tsupport right ⊆ Icc (-1 / 4) (upper - 3 / 4))
    (hv : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4})
    (hb : tsupport bump ⊆ Icc (-2) 2)
    (hne : angularAmplitude inverse left right vertical bump (parameter, point) ≠ 0) :
    angularLeftRatio inverse point ∈ Icc (-upper - 1 / 4) (-3 / 4) ∧
      angularRightRatio inverse (parameter, point) ∈ Icc (-1 / 4) (upper - 3 / 4) ∧
      |point 1| ∈ Icc (1 / 4) 4 ∧ |point 3| ∈ Icc (1 / 4) 4 ∧
      angularOffset inverse point ∈ Icc (-2) 2 := by
  exact ⟨hl (subset_closure fun hz ↦ hne (by simp [angularAmplitude, hz])),
    hr (subset_closure fun hz ↦ hne (by simp [angularAmplitude, hz])),
    hv (subset_closure fun hz ↦ hne (by simp [angularAmplitude, hz])),
    hv (subset_closure fun hz ↦ hne (by simp [angularAmplitude, hz])),
    hb (subset_closure fun hz ↦ hne (by simp [angularAmplitude, hz]))⟩

private theorem support_angularAmplitude {inverse left right vertical bump : ℝ → ℝ}
    {upper : ℝ} (hi : EqOn inverse Inv.inv {value | 1 / 4 ≤ |value|})
    (hl : tsupport left ⊆ Icc (-upper - 1 / 4) (-3 / 4))
    (hr : tsupport right ⊆ Icc (-1 / 4) (upper - 3 / 4))
    (hv : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4})
    (hb : tsupport bump ⊆ Icc (-2) 2) (parameter : AngularParameters) :
    support (fun point ↦ angularAmplitude inverse left right vertical bump (parameter, point)) ⊆
      Set.pi univ (fun _ ↦ Icc (-(4 * (|upper| + 2))) (4 * (|upper| + 2))) := by
  intro point hpoint
  obtain ⟨hleft, -, hfirst, hsecond, hoff⟩ := mem_of_angularAmplitude_ne hl hr hv hb hpoint
  have hz {value : ℝ} (hvalue : 1 / 4 ≤ |value|) : value ≠ 0 := by
    intro heq
    norm_num [heq] at hvalue
  have hleft' : |point 0 / point 1| ≤ |upper| + 2 := by
    have heq : angularLeftRatio inverse point = point 0 / point 1 := by
      rw [angularLeftRatio, hi hfirst.1, div_eq_mul_inv]
    rw [heq] at hleft
    exact abs_le.mpr ⟨by linarith only [hleft.1, le_abs_self upper],
      by linarith only [hleft.2, abs_nonneg upper]⟩
  have hoff' : |point 2 / point 3| ≤ |upper| + 2 := by
    have heq : angularOffset inverse point = point 2 / point 3 := by
      rw [angularOffset, hi hsecond.1, div_eq_mul_inv]
    rw [heq] at hoff
    exact (abs_le.mpr hoff).trans (by linarith only [abs_nonneg upper])
  have hextent : 4 ≤ 4 * (|upper| + 2) := by linarith only [abs_nonneg upper]
  intro index _
  apply abs_le.mp
  fin_cases index
  · exact abs_horizontal_le (hz hfirst.1) hleft' hfirst.2 (by positivity)
  · exact hfirst.2.trans hextent
  · exact abs_horizontal_le (hz hsecond.1) hoff' hsecond.2 (by positivity)
  · exact hsecond.2.trans hextent

private theorem angular_numerator (phase : Fin 3) (hphase : phase ≠ 2)
    {high low : ℝ} (hhigh : 0 < high) (first second : ℝ) :
    ![high * first + low * second, high * first, low * second] phase =
      high * (first + (if phase = 0 then 1 else 0) * (low / high) * second) := by
  have hmul : high * (low / high) = low := by field_simp
  fin_cases phase
  · change high * first + low * second = high * (first + 1 * (low / high) * second)
    rw [one_mul, mul_add, ← mul_assoc high (low / high), hmul]
  · change high * first = high * (first + 0 * (low / high) * second)
    rw [zero_mul, zero_mul, add_zero]
  · exact (hphase rfl).elim

private theorem angular_symbol_eq (phase : Fin 3) (hphase : phase ≠ 2)
    {high low anchor upper : ℝ} (hhigh : 0 < high) (hlow : 0 < low)
    {inverse left right vertical bump : ℝ → ℝ}
    (hi : EqOn inverse Inv.inv {value | 1 / 4 ≤ |value|})
    (hl : tsupport left ⊆ Icc (-upper - 1 / 4) (-3 / 4))
    (hr : tsupport right ⊆ Icc (-1 / 4) (upper - 3 / 4))
    (hv : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4})
    (hb : tsupport bump ⊆ Icc (-2) 2) (point : FrequencyBox) :
    let scale := high / low
    let ratio := low / high
    let sign : ℝ := if phase = 0 then 1 else 0
    let parameter := ((anchor, ratio), sign)
    let amplitude := angularAmplitude inverse left right vertical bump (parameter, point)
    let angular := fun coord ↦ right coord * bump (scale * (coord - anchor))
    let gap := angularRightRatio inverse (parameter, point) - angularLeftRatio inverse point
    let nonlinear := 2 * Real.pi * high * ((point 1 + sign * ratio * point 3) * inverse gap)
    phasedShearSymbol phase (shearBandCutoff left vertical 0 high)
        (shearBandCutoff angular vertical 0 low)
        (shearFrequencyDilation high low scale anchor (frequencyPair point)) =
      Complex.exp ((-nonlinear : ℝ) * Complex.I) * amplitude := by
  dsimp only
  rw [frequencyPair_apply]
  let scale := high / low
  let ratio := low / high
  let sign : ℝ := if phase = 0 then 1 else 0
  let parameter : AngularParameters := ((anchor, ratio), sign)
  let angular := fun coord ↦ right coord * bump (scale * (coord - anchor))
  let freqLeft := (high * point 0, high * point 1)
  let freqRight := (low / scale * point 2 + anchor * (low * point 3), low * point 3)
  let gap := angularRightRatio inverse (parameter, point) - angularLeftRatio inverse point
  let nonlinear := 2 * Real.pi * high * ((point 1 + sign * ratio * point 3) * inverse gap)
  let amp := angularAmplitude inverse left right vertical bump (parameter, point)
  change phasedShearSymbol phase (shearBandCutoff left vertical 0 high)
      (shearBandCutoff angular vertical 0 low) (freqLeft, freqRight) =
    Complex.exp ((-nonlinear : ℝ) * Complex.I) * amp
  have hva : freqLeft.2 / high = point 1 := mul_div_cancel_left₀ _ hhigh.ne'
  have hvb : freqRight.2 / low = point 3 := mul_div_cancel_left₀ _ hlow.ne'
  by_cases hfirst : |point 1| ∈ Icc (1 / 4 : ℝ) 4
  swap
  · have hz : vertical (point 1) = 0 := by by_contra hne; exact hfirst (hv (subset_closure hne))
    simp [phasedShearSymbol, shearBandCutoff, hva, amp, angularAmplitude, hz]
  by_cases hsecond : |point 3| ∈ Icc (1 / 4 : ℝ) 4
  swap
  · have hz : vertical (point 3) = 0 := by by_contra hne; exact hsecond (hv (subset_closure hne))
    simp [phasedShearSymbol, shearBandCutoff, hvb, amp, angularAmplitude, hz]
  have hne : point 3 ≠ 0 := by intro hz; have := hsecond.1; norm_num [hz] at this
  have heqLeft : freqLeft.1 / freqLeft.2 = angularLeftRatio inverse point := by
    dsimp only [freqLeft, angularLeftRatio]
    rw [div_scaled_pair hhigh, hi hfirst.1, div_eq_mul_inv]
  have heqRight : freqRight.1 / freqRight.2 = angularRightRatio inverse (parameter, point) := by
    dsimp only [freqRight, angularRightRatio, angularOffset, parameter, scale, ratio]
    rw [hi hsecond.1]
    field_simp
    ring
  have heqOffset : scale * (angularRightRatio inverse (parameter, point) - anchor) =
      angularOffset inverse point := by
    dsimp only [angularRightRatio, parameter, scale, ratio]
    field_simp
    ring
  have hlc := congrArg (fun coord ↦ left coord) heqLeft
  have hcRight : angular (freqRight.1 / freqRight.2) =
      right (angularRightRatio inverse (parameter, point)) *
        bump (angularOffset inverse point) := by
    rw [heqRight]
    dsimp only [angular]
    rw [heqOffset]
  have hgapEq : freqRight.1 / freqRight.2 - freqLeft.1 / freqLeft.2 = gap := by
    rw [heqRight, heqLeft]
  have hcAmp : Complex.ofRealCLM (gap : ℝ) *
        shearBandCutoff left vertical 0 high freqLeft *
        shearBandCutoff angular vertical 0 low freqRight = amp := by
    simp only [shearBandCutoff, sub_zero, hlc, hcRight, hva, hvb, amp, angularAmplitude,
      gap, Complex.ofRealCLM_apply, Complex.ofReal_mul]
  rw [phasedShearSymbol, hgapEq, show (gap : ℂ) = Complex.ofRealCLM gap by rfl,
    mul_right_comm (Complex.ofRealCLM gap), mul_right_comm _ (reciprocalShearPhase _ _),
    mul_comm _ (reciprocalShearPhase _ _), hcAmp]
  by_cases hz : amp = 0
  · simp [hz]
  obtain ⟨hleft, hright, -, -, -⟩ := mem_of_angularAmplitude_ne hl hr hv hb hz
  have hgap : 1 / 2 ≤ gap := by
    dsimp only [gap]
    linarith only [hleft.2, hright.1]
  have hnum := angular_numerator phase hphase (low := low) hhigh (point 1) (point 3)
  change ![freqLeft.2 + freqRight.2, freqLeft.2, freqRight.2] phase =
    high * (point 1 + sign * ratio * point 3) at hnum
  have hphaseEq : 2 * Real.pi *
      (![freqLeft.2 + freqRight.2, freqLeft.2, freqRight.2] phase / gap) = nonlinear := by
    dsimp only [nonlinear]
    rw [hnum, hi (show 1 / 4 ≤ |gap| by linarith only [hgap, le_abs_self gap]), div_eq_mul_inv]
    ring
  change reciprocalShearPhase (![freqLeft.2 + freqRight.2, freqLeft.2, freqRight.2] phase)
    gap * amp = _
  rw [phase_eq_exp, hphaseEq]

private noncomputable def boxRates (high low : ℝ) : FrequencyBox :=
  ![2 * Real.pi * high, 2 * Real.pi * high, 2 * Real.pi * low, 2 * Real.pi * low]

private theorem boxRates_apply (high low : ℝ) (index : Fin 4) :
    boxRates high low index = if index.val < 2 then 2 * Real.pi * high else 2 * Real.pi * low := by
  fin_cases index <;> rfl

private theorem angular_phase_offset {high low : ℝ} (hhigh : 0 < high)
    (highPart : ℝ → ℝ → ℝ) (lowPart nonlinear : FrequencyBox → ℝ)
    (region : Set FrequencyBox)
    (hsplit : ∀ point ∈ region,
      nonlinear point = highPart (point 0) (point 1) + (low / high) * lowPart point)
    (index : Fin 4) : ∃ offset : (Fin 3 → ℝ) → ℝ, ∀ point ∈ region,
      2 * Real.pi * high * nonlinear point = boxRates high low index *
        (if index.val < 2 then nonlinear else lowPart) point + offset (index.removeNth point) := by
  rw [boxRates_apply]
  by_cases hindex : index.val < 2
  · exact ⟨0, fun point _ ↦ by simp only [ite_eq_left hindex, Pi.zero_apply, add_zero]⟩
  refine ⟨fun rest ↦ let point := index.insertNth (α := fun _ ↦ ℝ) 0 rest
      2 * Real.pi * high * highPart (point 0) (point 1), fun point hpoint ↦ ?_⟩
  have hzero : (0 : Fin 4) ≠ index := fun heq ↦ hindex (heq ▸ (by decide : (0 : Fin 4).val < 2))
  have hone : (1 : Fin 4) ≠ index := fun heq ↦ hindex (heq ▸ (by decide : (1 : Fin 4).val < 2))
  have hrescale : 2 * Real.pi * high * (low / high) = 2 * Real.pi * low := by field_simp
  simp only [ite_eq_right hindex, Fin.insertNth_removeNth, Function.update_of_ne hzero,
    Function.update_of_ne hone]
  rw [hsplit point hpoint, mul_add, ← mul_assoc, hrescale, add_comm]

private theorem angular_kernel_estimate {high low scale anchor radius bound : ℝ}
    (hhigh : 0 < high) (hlow : 0 < low) (hle : low ≤ high) (hscale : 0 < scale)
    (hradius : 1 ≤ radius) (hbound : 0 ≤ bound) (shift : FrequencyPair)
    (hshift : radius ≤ ‖(shift.1, shearDisplacement scale anchor shift.2)‖)
    {amp : FrequencyBox → ℂ} {full : FrequencyBox → ℝ} {kernel : ℂ}
    (heq : kernel = (high ^ 2 * low ^ 2 / scale) • ∫ point, Complex.exp
      (((∑ index, boxRates high low index *
        ((![shift.1.1, shift.1.2, (shearDisplacement scale anchor shift.2).1,
          (shearDisplacement scale anchor shift.2).2] : FrequencyBox) index * point index)) -
        full point : ℝ) * Complex.I) * amp point)
    (hestimate : ∀ {displacement : FrequencyBox}, 0 < 2 * Real.pi * low →
      (∀ index, 2 * Real.pi * low ≤ boxRates high low index) → radius ≤ ‖displacement‖ →
      ‖∫ point, Complex.exp
        (((∑ index, boxRates high low index * (displacement index * point index)) -
          full point : ℝ) * Complex.I) * amp point‖ ≤
            bound / (2 * Real.pi * low * ‖displacement‖) ^ (20 : ℕ)) :
    ‖kernel‖ₑ ≤ ENNReal.ofReal (bound * 2 ^ (20 : ℕ)) *
      ENNReal.ofReal (high ^ 2 * low ^ 2 / scale * low ^ (-20 : ℝ)) *
      ENNReal.ofReal ((1 + ‖(shift.1, shearDisplacement scale anchor shift.2)‖) ^ (-20 : ℝ)) := by
  let sheared := shearDisplacement scale anchor shift.2
  let displacement : FrequencyBox := ![shift.1.1, shift.1.2, sheared.1, sheared.2]
  have hdisp : ‖displacement‖ = ‖(shift.1, sheared)‖ :=
    norm_vec_displacement (shift.1, sheared)
  have hrates (index : Fin 4) : 2 * Real.pi * low ≤ boxRates high low index := by
    rw [boxRates_apply]
    split
    · exact mul_le_mul_of_nonneg_left hle (by positivity)
    · exact le_rfl
  have hvalue := hestimate (displacement := displacement)
    (by positivity) hrates (hdisp.symm ▸ hshift)
  rw [hdisp] at hvalue
  exact norm_kernel_le_of_normalized hhigh hlow hscale hbound heq (hradius.trans hshift) hvalue

theorem exists_enorm_phasedShearKernel_le_of_angular {upper : ℝ}
    {leftAngular rightAngular vertical bump : ℝ → ℝ}
    (hleft : ContDiff ℝ ∞ leftAngular) (hright : ContDiff ℝ ∞ rightAngular)
    (hvertical : ContDiff ℝ ∞ vertical) (hbump : ContDiff ℝ ∞ bump)
    (hleftSupp : tsupport leftAngular ⊆ Icc (-upper - 1 / 4) (-3 / 4))
    (hrightSupp : tsupport rightAngular ⊆ Icc (-1 / 4) (upper - 3 / 4))
    (hverticalSupp : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4})
    (hbumpSupp : tsupport bump ⊆ Icc (-2) 2) :
    ∃ radius : ℝ, 1 ≤ radius ∧ ∃ bound : ℝ≥0∞, bound < ⊤ ∧
      ∀ {high low : ℝ}, 0 < low → 64 < high / low → ∀ phase : Fin 3, phase ≠ 2 →
        ∀ anchor ∈ Icc (-2) (max upper 1 + 2),
          let scale := high / low
          let angular := fun coord ↦ rightAngular coord * bump (scale * (coord - anchor))
          ∀ shift : (ℝ × ℝ) × (ℝ × ℝ),
            radius ≤ ‖(shift.1, shearDisplacement scale anchor shift.2)‖ →
            ‖phasedShearKernel phase (shearBandCutoff leftAngular vertical 0 high)
              (shearBandCutoff angular vertical 0 low) shift‖ₑ ≤
                bound * ENNReal.ofReal (high ^ 2 * low ^ 2 / scale * low ^ (-20 : ℝ)) *
                  ENNReal.ofReal
                    ((1 + ‖(shift.1, shearDisplacement scale anchor shift.2)‖) ^ (-20 : ℝ)) := by
  obtain ⟨inverse, hinverse, hinverseEq⟩ :=
    exists_contDiff_eqOn_inv_abs_ge (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨highPhase, lowPhase, hhighPhase, hlowPhase, hphaseSplit⟩ :=
    exists_contDiff_split_reciprocalShearPhase
  let amplitude := angularAmplitude inverse leftAngular rightAngular vertical bump
  let parameters : Set AngularParameters :=
    (Icc (-2) (max upper 1 + 2) ×ˢ Icc 0 (1 / 64)) ×ˢ Icc 0 1
  let splitLow (point : AngularParameters × FrequencyBox) :=
    lowPhase ((point.1.1.1, point.1.1.2, point.2 0, point.2 1),
      (point.2 2, point.2 3), point.1.2)
  let nonlinear (point : AngularParameters × FrequencyBox) :=
    (point.2 1 + point.1.2 * point.1.1.2 * point.2 3) *
      inverse (angularRightRatio inverse point - angularLeftRatio inverse point.2)
  have hnonlinear : ContDiff ℝ ∞ nonlinear := by
    have hfirst : ContDiff ℝ ∞ (fun point : AngularParameters × FrequencyBox ↦ point.2 1) :=
      (contDiff_apply ℝ ℝ 1).comp contDiff_snd
    have hsecond : ContDiff ℝ ∞ (fun point : AngularParameters × FrequencyBox ↦ point.2 3) :=
      (contDiff_apply ℝ ℝ 3).comp contDiff_snd
    have hleftRatio : ContDiff ℝ ∞ (angularLeftRatio inverse) :=
      (contDiff_apply ℝ ℝ 0).mul (hinverse.comp (contDiff_apply ℝ ℝ 1))
    have hoff : ContDiff ℝ ∞ (angularOffset inverse) :=
      (contDiff_apply ℝ ℝ 2).mul (hinverse.comp (contDiff_apply ℝ ℝ 3))
    have hrightRatio : ContDiff ℝ ∞ (angularRightRatio inverse) :=
      (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).add
        ((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).mul (hoff.comp contDiff_snd))
    exact (hfirst.add (((contDiff_snd.comp contDiff_fst).mul
      (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))).mul hsecond)).mul
      (hinverse.comp (hrightRatio.sub (hleftRatio.comp contDiff_snd)))
  have hsplitLow : ContDiff ℝ ∞ splitLow := by
    unfold splitLow
    apply hlowPhase.comp
    exact ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk
      ((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).prodMk
        (((contDiff_apply ℝ ℝ 0).comp contDiff_snd).prodMk
          ((contDiff_apply ℝ ℝ 1).comp contDiff_snd)))).prodMk
      ((((contDiff_apply ℝ ℝ 2).comp contDiff_snd).prodMk
        ((contDiff_apply ℝ ℝ 3).comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_fst))
  let phases (index : Fin 4) : AngularParameters × FrequencyBox → ℝ :=
    if index.val < 2 then nonlinear else splitLow
  have hphases (index : Fin 4) : ContDiff ℝ ∞ (phases index) := by
    unfold phases
    split
    · exact hnonlinear
    · exact hsplitLow
  obtain ⟨radius, hradius, bound, hbound, hestimate⟩ :=
    norm_integral_exp_neg_le_of_linear (parameters := parameters)
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) (4 * (|upper| + 2))
      (contDiff_angularAmplitude hinverse hleft hright hvertical hbump) hphases
      (fun parameter _ ↦ support_angularAmplitude hinverseEq hleftSupp hrightSupp
        hverticalSupp hbumpSupp parameter)
  refine ⟨radius, hradius, ENNReal.ofReal (bound * 2 ^ (20 : ℕ)), ENNReal.ofReal_lt_top, ?_⟩
  intro high low hlow hcase phase hphase anchor hanchor scale angular shift hshift
  have hhigh : 0 < high :=
    (div_pos_iff_of_pos_right hlow).mp ((by norm_num : (0 : ℝ) < 64).trans hcase)
  have hle : low ≤ high := by
    have hh := (lt_div_iff₀ hlow).mp hcase
    linarith only [hh, hlow]
  have hscale : 0 < scale := div_pos hhigh hlow
  have hratio : low / high ≤ 1 / 64 := by
    apply (div_le_iff₀ hhigh).2
    have hh := (lt_div_iff₀ hlow).mp hcase
    linarith only [hh]
  let sign : ℝ := if phase = 0 then 1 else 0
  let parameter : AngularParameters := ((anchor, low / high), sign)
  have hparameter : parameter ∈ parameters := by
    refine ⟨⟨hanchor, ⟨by positivity, hratio⟩⟩, ?_⟩
    dsimp only [parameter, sign]
    split <;> norm_num
  let full (point : FrequencyBox) := 2 * Real.pi * high * nonlinear (parameter, point)
  have hfull : Continuous full := continuous_const.mul
    (hnonlinear.continuous.comp (continuous_const.prodMk continuous_id))
  have hnormalized (point : FrequencyBox) (hpoint : amplitude (parameter, point) ≠ 0) :
      nonlinear (parameter, point) =
        highPhase (anchor, point 0, point 1) + (low / high) * splitLow (parameter, point) := by
    obtain ⟨hla, hra, hfirst, hsecond, hoff⟩ :=
      mem_of_angularAmplitude_ne hleftSupp hrightSupp hverticalSupp hbumpSupp hpoint
    have hgap : 1 / 2 ≤ angularRightRatio inverse (parameter, point) -
        angularLeftRatio inverse point := by linarith only [hla.2, hra.1]
    have hgapAbs : 1 / 4 ≤ |angularRightRatio inverse (parameter, point) -
        angularLeftRatio inverse point| := (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2).trans
          (hgap.trans (le_abs_self _))
    have hgapInv := hinverseEq hgapAbs
    have hgapEq : angularRightRatio inverse (parameter, point) - angularLeftRatio inverse point =
        anchor + (low / high) * (point 2 / point 3) - point 0 / point 1 := by
      simp only [angularRightRatio, angularLeftRatio, angularOffset, parameter,
        hinverseEq hfirst.1, hinverseEq hsecond.1, div_eq_mul_inv]
    have hoff' : |point 2 / point 3| ≤ 2 := by
      rw [div_eq_mul_inv, ← hinverseEq hsecond.1, ← angularOffset, abs_le]
      exact hoff
    dsimp only [nonlinear]
    rw [hgapInv, hgapEq, ← div_eq_mul_inv]
    exact hphaseSplit sign (by positivity) hratio hfirst.1 hsecond.1 hoff' (hgapEq ▸ hgap)
  have hsplit (index : Fin 4) : ∃ offset : (Fin 3 → ℝ) → ℝ,
      ∀ point ∈ support (fun point ↦ amplitude (parameter, point)),
        full point = boxRates high low index * phases index (parameter, point) +
          offset (index.removeNth point) := by
    have hoffset := angular_phase_offset hhigh (fun horizontal vertical ↦
      highPhase (anchor, horizontal, vertical)) (fun point ↦ splitLow (parameter, point))
      (fun point ↦ nonlinear (parameter, point))
      (support (fun point ↦ amplitude (parameter, point)))
      (fun point hpoint ↦ hnormalized point hpoint) index
    obtain ⟨offset, hoffset⟩ := hoffset
    refine ⟨offset, fun point hpoint ↦ ?_⟩
    by_cases hindex : index.val < 2 <;>
      simpa only [full, phases, hindex, ite_true, ite_false] using hoffset point hpoint
  have hleftM : Measurable (shearBandCutoff leftAngular vertical 0 high) :=
    measurable_shearBandCutoff hleft.continuous.measurable hvertical.continuous.measurable _
  have hangM : Measurable angular := by
    exact hright.continuous.measurable.mul (hbump.continuous.measurable.comp
      (measurable_const.mul (measurable_id.sub_const anchor)))
  have hrightM : Measurable (shearBandCutoff angular vertical 0 low) :=
    measurable_shearBandCutoff hangM hvertical.continuous.measurable _
  have heq := phasedShearKernel_eq_smul_integral_normalized phase hleftM hrightM hhigh hlow
    hscale anchor shift (fun point ↦ amplitude (parameter, point)) full
    (angular_symbol_eq phase hphase hhigh hlow hinverseEq hleftSupp hrightSupp
      hverticalSupp hbumpSupp)
  exact angular_kernel_estimate hhigh hlow hle hscale hradius hbound shift hshift heq
    (fun hrate hrates hdisp ↦ hestimate parameter hparameter (rates := boxRates high low)
      hrate hrates hdisp hfull hsplit)

theorem exists_lintegral_enorm_phasedShearKernel_tail_le_of_angular {upper : ℝ}
    {leftAngular rightAngular vertical bump : ℝ → ℝ}
    (hleft : ContDiff ℝ ∞ leftAngular) (hright : ContDiff ℝ ∞ rightAngular)
    (hvertical : ContDiff ℝ ∞ vertical) (hbump : ContDiff ℝ ∞ bump)
    (hleftSupp : tsupport leftAngular ⊆ Icc (-upper - 1 / 4) (-3 / 4))
    (hrightSupp : tsupport rightAngular ⊆ Icc (-1 / 4) (upper - 3 / 4))
    (hverticalSupp : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4})
    (hbumpSupp : tsupport bump ⊆ Icc (-2) 2) :
    ∃ radius : ℝ, 1 ≤ radius ∧ ∃ constant : ℝ≥0∞, constant < ⊤ ∧
      ∀ {high low : ℝ}, 1 ≤ low → low ≤ high → high ≤ low ^ 3 → ∀ phase : Fin 3,
        let scale := high / low
        64 < scale → phase ≠ 2 → ∀ anchor ∈ Icc (-2) (max upper 1 + 2),
          let angular := fun ratio ↦ rightAngular ratio * bump (scale * (ratio - anchor))
          (∫⁻ shift in {shift : (ℝ × ℝ) × (ℝ × ℝ) |
              radius < ‖(shift.1, shearDisplacement scale anchor shift.2)‖},
            ‖phasedShearKernel phase (shearBandCutoff leftAngular vertical 0 high)
              (shearBandCutoff angular vertical 0 low) shift‖ₑ) ≤
            constant * ENNReal.ofReal (low ^ (-12 : ℝ)) := by
  obtain ⟨radius, hradius, bound, hbound, hpoint⟩ :=
    exists_enorm_phasedShearKernel_le_of_angular hleft hright hvertical hbump
      hleftSupp hrightSupp hverticalSupp hbumpSupp
  obtain ⟨constant, hfinite, htail⟩ :=
    exists_lintegral_enorm_shearDisplacement_tail_le_of_high_bands
  refine ⟨radius, hradius, constant * bound, ENNReal.mul_lt_top hfinite hbound, ?_⟩
  intro high low hlow hle hcube phase scale hcase hphase anchor hanchor angular
  have hpos := zero_lt_one.trans_le hlow
  have hscale : 0 < scale := div_pos (hpos.trans_le hle) hpos
  let region : Set FrequencyPair :=
    {shift | radius < ‖(shift.1, shearDisplacement scale anchor shift.2)‖}
  have hregion : MeasurableSet region := by
    refine measurableSet_lt measurable_const ?_
    unfold shearDisplacement
    fun_prop
  exact htail hlow hle hcube hscale anchor hregion _ bound
    (fun shift hshift ↦ hpoint hpos hcase phase hphase anchor hanchor shift hshift.le)

end Erdos352
