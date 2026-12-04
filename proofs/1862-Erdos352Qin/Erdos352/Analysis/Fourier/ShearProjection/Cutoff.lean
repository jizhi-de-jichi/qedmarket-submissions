/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.ShearProjection.Modulation
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Erdos352.Analysis.Calculus.SmoothCutoff

public section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace Erdos352

@[expose] def IsShearProjectionCutoff (upper : ℝ) (cutoff : ℝ × (ℝ × ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ cutoff ∧ HasCompactSupport cutoff ∧ range cutoff ⊆ Icc 0 1 ∧
    (∀ coord tau xi : ℝ, |coord| ≤ upper → 1 / 2 ≤ |xi| → |xi| ≤ 2 →
      tau / xi ∈ Icc (-upper) upper → coord - tau / xi ∈ Icc 1 upper →
      cutoff (coord, (tau, xi)) = 1) ∧
    ∀ point ∈ tsupport cutoff,
      1 / 4 ≤ |point.2.2| ∧ 3 / 4 ≤ point.1 - point.2.1 / point.2.2

@[expose] noncomputable def localizedShearProjectionMultiplier
    (cutoff : ℝ × (ℝ × ℝ) → ℝ) (coord carrier radius : ℝ)
    (freq : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (cutoff (coord, (freq 0 / radius, freq 1 / radius)) : ℂ) *
    modulatedShearProjectionMultiplier coord carrier (freq 0, freq 1)

theorem exists_isShearProjectionCutoff (upper : ℝ) :
    ∃ cutoff : ℝ × (ℝ × ℝ) → ℝ, IsShearProjectionCutoff upper cutoff := by
  let bound := max upper 1
  let gap : ℝ × (ℝ × ℝ) → ℝ := fun point ↦
    point.1 * point.2.2 ^ 2 - point.2.1 * point.2.2
  let band : ℝ × (ℝ × ℝ) → ℝ := fun point ↦ |point.2.2|
  let sq : ℝ × (ℝ × ℝ) → ℝ := fun point ↦ point.2.2 ^ 2
  let box : Set (ℝ × (ℝ × ℝ)) := Icc (-bound - 1, (-2 * bound - 1, -3))
    (bound + 1, (2 * bound + 1, 3))
  let inner := {point : ℝ × (ℝ × ℝ) | |point.1| ≤ bound ∧ |point.2.1| ≤ 2 * bound ∧
    1 / 2 ≤ band point ∧ band point ≤ 2 ∧ sq point ≤ gap point}
  let outer := {point : ℝ × (ℝ × ℝ) | |point.1| < bound + 1 ∧ |point.2.1| < 2 * bound + 1 ∧
    1 / 4 < band point ∧ band point < 3 ∧ 3 / 4 * sq point < gap point}
  have hgap : Continuous gap := by dsimp [gap]; fun_prop
  have hband : Continuous band := by dsimp [band]; fun_prop
  have hsq : Continuous sq := by dsimp [sq]; fun_prop
  have hcoord : Continuous (fun point : ℝ × (ℝ × ℝ) ↦ |point.1|) := by fun_prop
  have htau : Continuous (fun point : ℝ × (ℝ × ℝ) ↦ |point.2.1|) := by fun_prop
  have hinner : IsClosed inner :=
    (isClosed_le hcoord (continuous_const (y := bound))).inter
      ((isClosed_le htau (continuous_const (y := 2 * bound))).inter
        ((isClosed_le (continuous_const (y := 1 / 2)) hband).inter
          ((isClosed_le hband (continuous_const (y := 2))).inter (isClosed_le hsq hgap))))
  have houter : IsOpen outer :=
    (isOpen_lt hcoord (continuous_const (y := bound + 1))).inter
      ((isOpen_lt htau (continuous_const (y := 2 * bound + 1))).inter
        ((isOpen_lt (continuous_const (y := 1 / 4)) hband).inter
          ((isOpen_lt hband (continuous_const (y := 3))).inter
            (isOpen_lt ((continuous_const (y := 3 / 4)).mul hsq) hgap))))
  have hsub : inner ⊆ outer := by
    intro point hpoint
    obtain ⟨hc, ht, hlo, hhi, hg⟩ := hpoint
    have hs : 0 < sq point := by
      apply sq_pos_of_ne_zero
      intro heq
      norm_num [band, heq] at hlo
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨cutoff, hdiff, hrange, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) houter hinner hsub
  have htsupp : tsupport cutoff = closure outer := by
    rw [tsupport, hsupp]
  have hbox : closure outer ⊆ box := by
    apply closure_minimal _ isClosed_Icc
    intro point hpoint
    obtain ⟨hc, ht, _, hxi, _⟩ := hpoint
    simp only [band] at hxi
    simp only [mem_Icc, Prod.le_def]
    exact ⟨⟨by linarith [neg_abs_le point.1], by linarith [neg_abs_le point.2.1],
      by linarith [neg_abs_le point.2.2]⟩, ⟨hc.le.trans' (le_abs_self _),
      ht.le.trans' (le_abs_self _), hxi.le.trans' (le_abs_self _)⟩⟩
  refine ⟨cutoff, hdiff, ?_, hrange, ?_, ?_⟩
  · rw [HasCompactSupport, htsupp]
    exact isCompact_Icc.of_isClosed_subset isClosed_closure hbox
  · intro coord tau xi hc hlo hhi ht hg
    have hxi : xi ≠ 0 := by
      intro heq
      norm_num [heq] at hlo
    apply (hone _).mp
    have hbound : 0 ≤ bound := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _)
    have habs : |tau / xi| ≤ bound := (abs_le.mpr ht).trans (le_max_left _ _)
    have hta : |tau| ≤ 2 * bound := calc
      |tau| = |tau / xi| * |xi| := by rw [← abs_mul, div_mul_cancel₀ _ hxi]
      _ ≤ bound * 2 := mul_le_mul habs hhi (abs_nonneg _) hbound
      _ = 2 * bound := mul_comm ..
    have heq : (coord - tau / xi) * xi ^ 2 = coord * xi ^ 2 - tau * xi := by
      field_simp
    exact ⟨hc.trans (le_max_left _ _), hta, hlo, hhi, by
      simpa only [sq, gap, one_mul, heq] using mul_le_mul_of_nonneg_right hg.1 (sq_nonneg xi)⟩
  · intro point hpoint
    rw [htsupp] at hpoint
    have hlo : 1 / 4 ≤ band point :=
      closure_minimal (fun _ hp ↦ hp.2.2.1.le) (isClosed_le continuous_const hband) hpoint
    have hg : 3 / 4 * sq point ≤ gap point :=
      closure_minimal (fun _ hp ↦ hp.2.2.2.2.le)
        (isClosed_le (continuous_const.mul hsq) hgap) hpoint
    have hxi : point.2.2 ≠ 0 := by
      intro heq
      norm_num [band, heq] at hlo
    have heq : (point.1 - point.2.1 / point.2.2) * point.2.2 ^ 2 = gap point := by
      dsimp [gap]
      field_simp
    refine ⟨hlo, (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero hxi)).mp ?_⟩
    rwa [heq]

private theorem contDiff_freq_apply (index : Fin 2) :
    ContDiff ℝ ∞ (fun freq : EuclideanSpace ℝ (Fin 2) ↦ freq index) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) index).contDiff

theorem IsShearProjectionCutoff.contDiff_localizedShearProjectionMultiplier
    {upper : ℝ} {cutoff : ℝ × (ℝ × ℝ) → ℝ} (hcutoff : IsShearProjectionCutoff upper cutoff)
    (coord carrier : ℝ) {radius : ℝ} (hradius : radius ≠ 0) :
    ContDiff ℝ ∞ (localizedShearProjectionMultiplier cutoff coord carrier radius) := by
  let scale : EuclideanSpace ℝ (Fin 2) → ℝ × (ℝ × ℝ) := fun freq ↦
    (coord, (freq 0 / radius, freq 1 / radius))
  have htau := contDiff_freq_apply 0
  have hxi := contDiff_freq_apply 1
  have hscale : ContDiff ℝ ∞ scale :=
    contDiff_const.prodMk ((htau.div_const radius).prodMk (hxi.div_const radius))
  have hfirst : ContDiff ℝ ∞ (fun freq ↦ (cutoff (scale freq) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hcutoff.1.comp hscale)
  rw [contDiff_iff_contDiffAt]
  intro freq
  by_cases hmem : scale freq ∈ tsupport cutoff
  · obtain ⟨hband, hgap⟩ := hcutoff.2.2.2.2 (scale freq) hmem
    change 1 / 4 ≤ |freq 1 / radius| at hband
    change 3 / 4 ≤ coord - (freq 0 / radius) / (freq 1 / radius) at hgap
    have hfreq : freq 1 ≠ 0 := by
      intro heq
      norm_num [heq] at hband
    rw [div_div_div_cancel_right₀ hradius] at hgap
    have hgapNz : coord - freq 0 / freq 1 ≠ 0 := by linarith
    have hdenom : ContDiffAt ℝ ∞ (fun point : EuclideanSpace ℝ (Fin 2) ↦
        coord - point 0 / point 1) freq :=
      contDiffAt_const.sub (htau.contDiffAt.div hxi.contDiffAt hfreq)
    have hphase (extra : ℝ) (hnum : ContDiff ℝ ∞
        (fun point : EuclideanSpace ℝ (Fin 2) ↦ extra * point 1 + carrier)) :
        ContDiffAt ℝ ∞ (fun point : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp ((↑(-2 * Real.pi * (extra * point 1 + carrier) /
            (coord - point 0 / point 1)) : ℂ) * Complex.I)) freq := by
      have hr := ((contDiffAt_const (c := -2 * Real.pi)).mul hnum.contDiffAt).div hdenom hgapNz
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp freq hr).mul contDiffAt_const).cexp
    have hone := hphase 1 ((contDiff_const.mul hxi).add contDiff_const)
    have hzero := hphase 0 ((contDiff_const.mul hxi).add contDiff_const)
    unfold localizedShearProjectionMultiplier
    simpa only [modulatedShearProjectionMultiplier, scale, one_mul, zero_mul, zero_add] using
      hfirst.contDiffAt.mul (hone.sub hzero)
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have hhood := hscale.continuous.continuousAt.preimage_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds hmem)
    filter_upwards [hhood] with point hp
    have hz : cutoff (scale point) = 0 := by
      by_contra hn
      exact hp (subset_closure hn)
    change (cutoff (scale point) : ℂ) * _ = 0
    simp [hz]

theorem IsShearProjectionCutoff.hasCompactSupport_localizedShearProjectionMultiplier
    {upper : ℝ} {cutoff : ℝ × (ℝ × ℝ) → ℝ} (hcutoff : IsShearProjectionCutoff upper cutoff)
    (coord carrier : ℝ) {radius : ℝ} (hradius : radius ≠ 0) :
    HasCompactSupport (localizedShearProjectionMultiplier cutoff coord carrier radius) := by
  let unscale (point : ℝ × (ℝ × ℝ)) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun index ↦ if index = 0 then point.2.1 * radius else point.2.2 * radius)
  have hc : Continuous unscale := by
    have hto : Continuous (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
      PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)
    refine hto.comp (continuous_pi ?_)
    intro index
    dsimp only
    split_ifs <;> fun_prop
  refine (hcutoff.2.1.image hc).of_isClosed_subset isClosed_closure (closure_minimal ?_
    (hcutoff.2.1.image hc).isClosed)
  intro freq hfreq
  refine ⟨(coord, (freq 0 / radius, freq 1 / radius)), subset_closure ?_, ?_⟩
  · change cutoff _ ≠ 0
    intro hz
    exact hfreq (by simp [localizedShearProjectionMultiplier, hz])
  · ext index
    fin_cases index <;> simp [unscale, div_mul_cancel₀ _ hradius]

theorem IsShearProjectionCutoff.integrable_fourierInv_localizedShearProjectionMultiplier
    {upper : ℝ} {cutoff : ℝ × (ℝ × ℝ) → ℝ} (hcutoff : IsShearProjectionCutoff upper cutoff)
    (coord carrier : ℝ) {radius : ℝ} (hradius : radius ≠ 0) :
    Integrable (𝓕⁻ (localizedShearProjectionMultiplier cutoff coord carrier radius)) := by
  let symbol := HasCompactSupport.toSchwartzMap
    (hcutoff.hasCompactSupport_localizedShearProjectionMultiplier coord carrier hradius)
    (hcutoff.contDiff_localizedShearProjectionMultiplier coord carrier hradius)
  change Integrable (𝓕⁻ (symbol : EuclideanSpace ℝ (Fin 2) → ℂ))
  rw [← SchwartzMap.fourierInv_coe symbol]
  exact (𝓕⁻ symbol).integrable

theorem IsShearProjectionCutoff.fourier_fourierInv_localizedShearProjectionMultiplier
    {upper : ℝ} {cutoff : ℝ × (ℝ × ℝ) → ℝ} (hcutoff : IsShearProjectionCutoff upper cutoff)
    (coord carrier : ℝ) {radius : ℝ} (hradius : radius ≠ 0) :
    𝓕 (𝓕⁻ (localizedShearProjectionMultiplier cutoff coord carrier radius)) =
      localizedShearProjectionMultiplier cutoff coord carrier radius := by
  let symbol := HasCompactSupport.toSchwartzMap
    (hcutoff.hasCompactSupport_localizedShearProjectionMultiplier coord carrier hradius)
    (hcutoff.contDiff_localizedShearProjectionMultiplier coord carrier hradius)
  change 𝓕 (𝓕⁻ (symbol : EuclideanSpace ℝ (Fin 2) → ℂ)) = ↑symbol
  rw [← SchwartzMap.fourierInv_coe symbol, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_fourierInv_eq]

end Erdos352
