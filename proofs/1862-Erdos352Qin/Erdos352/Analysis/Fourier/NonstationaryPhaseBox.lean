module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Erdos352.Analysis.Fourier.NonstationaryPhaseIteration
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace Erdos352

private theorem contDiff_insertNth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {dimension : ℕ} (index : Fin (dimension + 1)) :
    ContDiff ℝ ∞ (fun point : (E × (Fin dimension → ℝ)) × ℝ ↦
      (point.1.1, Fin.insertNth (α := fun _ ↦ ℝ) index point.2 point.1.2)) := by
  refine (contDiff_fst.comp contDiff_fst).prodMk (contDiff_pi.mpr ?_)
  refine index.forall_iff_succAbove.mpr ⟨?_, fun other ↦ ?_⟩
  · simpa only [Fin.insertNth_apply_same] using
      (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : (E × (Fin dimension → ℝ)) × ℝ → ℝ))
  · simp only [Fin.insertNth_apply_succAbove]
    exact (contDiff_apply ℝ ℝ other).comp (contDiff_snd.comp contDiff_fst)

theorem exists_norm_integral_exp_le_of_large_coordinate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {parameters : Set E}
    (hparameters : IsCompact parameters) {dimension : ℕ} (index : Fin (dimension + 1))
    (lower upper : ℝ) (order : ℕ) {amplitude : E × (Fin (dimension + 1) → ℝ) → ℂ}
    {phase : E × (Fin (dimension + 1) → ℝ) → ℝ} (hamplitude : ContDiff ℝ ∞ amplitude)
    (hphase : ContDiff ℝ ∞ phase)
    (hsupport : ∀ parameter ∈ parameters,
      support (fun point ↦ amplitude (parameter, point)) ⊆
        Set.pi univ (fun _ ↦ Icc lower upper)) :
    ∃ radius : ℝ, 1 ≤ radius ∧ ∃ bound : ℝ, 0 ≤ bound ∧
      ∀ parameter ∈ parameters, ∀ {rate displacement : ℝ},
        0 < rate → radius ≤ |displacement| →
        ∀ {fullPhase : (Fin (dimension + 1) → ℝ) → ℝ}
          {offset : (Fin dimension → ℝ) → ℝ},
          Continuous fullPhase →
          (∀ point ∈ support (fun point ↦ amplitude (parameter, point)),
            fullPhase point = rate * (displacement * point index + phase (parameter, point)) +
              offset (index.removeNth point)) →
          ‖∫ point, Complex.exp ((fullPhase point : ℂ) * Complex.I) *
            amplitude (parameter, point)‖ ≤
            bound / (rate * |displacement|) ^ order := by
  let box : Set (Fin dimension → ℝ) := Set.pi univ (fun _ ↦ Icc lower upper)
  have hbox : IsCompact box := by
    rw [show box = {point | ∀ index, point index ∈ Icc lower upper} from by
      ext point; simp [box, Pi.le_def, forall_and]]
    exact
      (isCompact_pi_infinite (fun _ : Fin dimension ↦ isCompact_Icc (a := lower) (b := upper)))
  let insert := Fin.insertNth (α := fun _ ↦ ℝ) index
  let slice (point : (E × (Fin dimension → ℝ)) × ℝ) := (point.1.1, insert point.2 point.1.2)
  have hsmooth : ContDiff ℝ ∞ slice := contDiff_insertNth index
  have hsliceSupport (parameter : E × (Fin dimension → ℝ))
      (hparameter : parameter ∈ parameters ×ˢ box) :
      tsupport (fun value ↦ amplitude (slice (parameter, value))) ⊆ Icc lower upper := by
    apply closure_minimal _ isClosed_Icc
    intro value hvalue
    simpa only [slice, insert, Fin.insertNth_apply_same] using
      (hsupport parameter.1 hparameter.1 hvalue) index (mem_univ index)
  obtain ⟨radius, hradius, bound, hbound, hslice⟩ := exists_norm_integral_exp_add_linear_le
    (hparameters.prod hbox) lower upper order (hamplitude.comp hsmooth)
    (hphase.comp hsmooth) hsliceSupport
  refine ⟨radius, hradius, bound * volume.real box, by positivity, ?_⟩
  intro parameter hparameter rate displacement hrate hdisp fullPhase offset hfull heq
  let integrand (point : Fin (dimension + 1) → ℝ) :=
    Complex.exp ((fullPhase point : ℂ) * Complex.I) * amplitude (parameter, point)
  have hcont : Continuous integrand := by
    unfold integrand
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hfull).mul
      continuous_const)).mul (hamplitude.continuous.comp (continuous_const.prodMk continuous_id))
  have hcompact : HasCompactSupport integrand := by
    have hcomp : IsCompact (Set.pi univ (fun _ : Fin (dimension + 1) ↦ Icc lower upper)) := by
      rw [show (Set.pi univ (fun _ : Fin (dimension + 1) ↦ Icc lower upper)) =
        {point | ∀ index, point index ∈ Icc lower upper} from by
          ext point; simp [Pi.le_def, forall_and]]
      exact
        (isCompact_pi_infinite (fun _ : Fin (dimension + 1) ↦
          isCompact_Icc (a := lower) (b := upper)))
    apply hcomp.of_isClosed_subset isClosed_closure
    exact closure_minimal ((support_mul_subset_right _ _).trans (hsupport parameter hparameter))
      (isClosed_set_pi fun _ _ ↦ isClosed_Icc)
  let coordinates := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (dimension + 1) ↦ ℝ) index
  have hpres : MeasurePreserving coordinates.symm :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (dimension + 1) ↦ ℝ) index).symm
  have hcoord (point : ℝ × (Fin dimension → ℝ)) :
      coordinates.symm point = insert point.1 point.2 := rfl
  change ‖∫ point, integrand point‖ ≤ _
  rw [← hpres.integral_comp' integrand]
  change ‖∫ point : ℝ × (Fin dimension → ℝ), (integrand ∘ coordinates.symm) point ∂
    (volume : Measure ℝ).prod volume‖ ≤ _
  rw [integral_prod_symm _ (hpres.integrable_comp_of_integrable
    (hcont.integrable_of_hasCompactSupport hcompact))]
  simp_rw [Function.comp_apply, hcoord]
  have hzero (other : Fin dimension → ℝ) (hother : other ∉ box) (value : ℝ) :
      integrand (insert value other) = 0 := by
    by_contra hne
    have hmem := hsupport parameter hparameter (show insert value other ∈
        support (fun point ↦ amplitude (parameter, point)) from by
      intro hz
      exact hne (by simp [integrand, hz]))
    exact hother (fun coord _ ↦ by
      simpa only [insert, Fin.insertNth_apply_succAbove] using
        hmem (index.succAbove coord) (mem_univ _))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := box) (fun other hother ↦ by
    simp only [hzero other hother, integral_zero])]
  refine (norm_setIntegral_le_of_norm_le_const hbox.measure_lt_top (fun other hother ↦ ?_)).trans_eq
    (by rw [div_mul_eq_mul_div])
  have hrewrite : (∫ value, integrand (insert value other)) =
      ∫ value : ℝ, Complex.exp ((↑(rate * (displacement * value +
        phase (slice ((parameter, other), value))) + offset other) : ℂ) * Complex.I) *
        amplitude (slice ((parameter, other), value)) := by
    apply integral_congr_ae
    filter_upwards with value
    by_cases hmem : insert value other ∈ support (fun point ↦ amplitude (parameter, point))
    · simp only [integrand, heq _ hmem, insert, Fin.insertNth_apply_same, Fin.removeNth_insertNth,
        slice]
    · have hz : amplitude (parameter, insert value other) = 0 := notMem_support.mp hmem
      simp only [integrand, slice, hz, mul_zero]
  rw [hrewrite]
  exact hslice (parameter, other) ⟨hparameter, hother⟩ hrate hdisp

theorem exists_norm_integral_exp_le_of_large_displacement {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {parameters : Set E}
    (hparameters : IsCompact parameters) {dimension : ℕ} (lower upper : ℝ) (order : ℕ)
    {amplitude : E × (Fin (dimension + 1) → ℝ) → ℂ}
    {phase : Fin (dimension + 1) → E × (Fin (dimension + 1) → ℝ) → ℝ}
    (hamplitude : ContDiff ℝ ∞ amplitude) (hphase : ∀ index, ContDiff ℝ ∞ (phase index))
    (hsupport : ∀ parameter ∈ parameters,
      support (fun point ↦ amplitude (parameter, point)) ⊆
        Set.pi univ (fun _ ↦ Icc lower upper)) :
    ∃ radius : ℝ, 1 ≤ radius ∧ ∃ bound : ℝ, 0 ≤ bound ∧
      ∀ parameter ∈ parameters, ∀ {rate : ℝ} {rates displacement : Fin (dimension + 1) → ℝ},
        0 < rate → (∀ index, rate ≤ rates index) → radius ≤ ‖displacement‖ →
        ∀ {fullPhase : (Fin (dimension + 1) → ℝ) → ℝ}, Continuous fullPhase →
          (∀ index, ∃ offset : (Fin dimension → ℝ) → ℝ,
            ∀ point ∈ support (fun point ↦ amplitude (parameter, point)),
              fullPhase point = rates index *
                (displacement index * point index + phase index (parameter, point)) +
                  offset (index.removeNth point)) →
          ‖∫ point, Complex.exp ((fullPhase point : ℂ) * Complex.I) *
            amplitude (parameter, point)‖ ≤ bound / (rate * ‖displacement‖) ^ order := by
  classical
  choose radii hradii bounds hbounds hestimate using fun index ↦
    exists_norm_integral_exp_le_of_large_coordinate hparameters index lower upper order
      hamplitude (hphase index) hsupport
  let radius := 1 + ∑ index, radii index
  let bound := ∑ index, bounds index
  have hrad index : 0 ≤ radii index := zero_le_one.trans (hradii index)
  have hradius : 1 ≤ radius := by
    dsimp [radius]
    linarith [Finset.sum_nonneg (fun index _ ↦ hrad index :
      ∀ index ∈ Finset.univ, 0 ≤ radii index)]
  refine ⟨radius, hradius, bound, Finset.sum_nonneg (fun index _ ↦ hbounds index), ?_⟩
  intro parameter hparameter rate rates displacement hrate hrates hdisp fullPhase hfull hoffset
  obtain ⟨index, hindex⟩ : ∃ index, |displacement index| = ‖displacement‖ := by
    by_contra! h
    have hlt : ∀ index, ‖displacement index‖ < ‖displacement‖ := fun index ↦
      lt_of_le_of_ne (norm_le_pi_norm displacement index)
        (by simpa only [Real.norm_eq_abs] using h index)
    exact (lt_irrefl _ <| (pi_norm_lt_iff
      (zero_lt_one.trans_le (hradius.trans hdisp))).mpr hlt)
  have hr : radii index ≤ |displacement index| := by
    rw [hindex]
    exact (le_trans (Finset.single_le_sum (fun coordinate _ ↦ hrad coordinate)
      (Finset.mem_univ index)) (by dsimp [radius]; linarith)).trans hdisp
  obtain ⟨offset, hoffset⟩ := hoffset index
  have hpos : 0 < ‖displacement‖ := zero_lt_one.trans_le (hradius.trans hdisp)
  calc
    _ ≤ bounds index / (rates index * |displacement index|) ^ order :=
      hestimate index parameter hparameter (hrate.trans_le (hrates index)) hr hfull hoffset
    _ ≤ _ := by
      rw [hindex]
      exact div_le_div₀ (Finset.sum_nonneg (fun coordinate _ ↦ hbounds coordinate))
        (Finset.single_le_sum (fun coordinate _ ↦ hbounds coordinate) (Finset.mem_univ index))
        (by positivity)
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hrates index) hpos.le) _)

end Erdos352
