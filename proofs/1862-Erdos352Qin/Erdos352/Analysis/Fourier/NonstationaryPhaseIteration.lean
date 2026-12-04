module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace Erdos352

private theorem integral_exp_mul_eq_neg_of_mul_speed_eq {phase inverse amplitude : ℝ → ℂ}
    (hphase : ContDiff ℝ ∞ phase) (hinverse : ContDiff ℝ ∞ inverse)
    (hamplitude : ContDiff ℝ ∞ amplitude) (hcompact : HasCompactSupport amplitude)
    (hspeed : ∀ point ∈ tsupport amplitude, inverse point * deriv phase point = 1) :
    (∫ point : ℝ, Complex.exp (phase point) * amplitude point) =
      -∫ point : ℝ, Complex.exp (phase point) * deriv (amplitude * inverse) point := by
  have hproduct : ContDiff ℝ ∞ (amplitude * inverse) := hamplitude.mul hinverse
  have hprodSupport : HasCompactSupport (amplitude * inverse) := hcompact.mul_right
  have hderiv : Continuous (deriv (amplitude * inverse)) :=
    hproduct.continuous_deriv (by simp)
  have hphaseDeriv : Continuous (deriv phase) := hphase.continuous_deriv (by simp)
  have hexp : Continuous (fun point ↦ Complex.exp (phase point)) :=
    Complex.continuous_exp.comp hphase.continuous
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun point _ ↦ (hproduct.differentiable (by simp) point).hasDerivAt)
    (fun point _ ↦ (hphase.differentiable (by simp) point).hasDerivAt.cexp)
    ((hproduct.continuous.mul (hexp.mul hphaseDeriv)).integrable_of_hasCompactSupport
      hprodSupport.mul_right)
    ((hderiv.mul hexp).integrable_of_hasCompactSupport hprodSupport.deriv.mul_right)
    ((hproduct.continuous.mul hexp).integrable_of_hasCompactSupport hprodSupport.mul_right)
  simp_rw [mul_comm (deriv (amplitude * inverse) _) (Complex.exp _)] at hparts
  rw [← hparts]
  apply integral_congr_ae
  filter_upwards with point
  change Complex.exp (phase point) * amplitude point =
    amplitude point * inverse point * (Complex.exp (phase point) * deriv phase point)
  by_cases hp : point ∈ tsupport amplitude
  · rw [mul_mul_mul_comm, mul_assoc, hspeed point hp, mul_one, mul_comm]
  · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul, zero_mul, mul_zero]

private noncomputable def phaseAmplitudeIterate {E : Type*} (inverse : E × ℝ → ℂ) :
    ℕ → (E × ℝ → ℂ) → E × ℝ → ℂ
  | 0, amplitude => amplitude
  | order + 1, amplitude => fun point ↦
      deriv (fun value ↦ phaseAmplitudeIterate inverse order amplitude (point.1, value) *
        inverse (point.1, value)) point.2

private theorem contDiff_phaseAmplitudeIterate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {inverse amplitude : E × ℝ → ℂ} (hinverse : ContDiff ℝ ∞ inverse)
    (hamplitude : ContDiff ℝ ∞ amplitude) (order : ℕ) :
    ContDiff ℝ ∞ (phaseAmplitudeIterate inverse order amplitude) := by
  induction order with
  | zero => exact hamplitude
  | succ order ih =>
    let fn := phaseAmplitudeIterate inverse order amplitude * inverse
    have hfn : ContDiff ℝ ∞ fn := ih.mul hinverse
    have heq (point : E × ℝ) : phaseAmplitudeIterate inverse (order + 1) amplitude point =
        fderiv ℝ fn point (0, 1) := by
      let slice : ℝ →L[ℝ] E × ℝ := (0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ)
      have hs (value : ℝ) : HasDerivAt (fun term ↦ (point.1, term)) (0, 1) value := by
        simpa [slice] using (slice.hasDerivAt (x := value)).const_add (point.1, 0)
      exact ((hfn.differentiable (by simp) point).hasFDerivAt.comp_hasDerivAt point.2
        (hs point.2)).deriv
    rw [show phaseAmplitudeIterate inverse (order + 1) amplitude =
      (fun point ↦ fderiv ℝ fn point (0, 1)) from funext heq]
    exact (hfn.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem tsupport_phaseAmplitudeIterate_subset {E : Type*} {inverse amplitude : E × ℝ → ℂ}
    (parameter : E) (order : ℕ) :
    tsupport (fun value ↦ phaseAmplitudeIterate inverse order amplitude (parameter, value)) ⊆
      tsupport (fun value ↦ amplitude (parameter, value)) := by
  induction order with
  | zero => exact Subset.rfl
  | succ order ih =>
    change tsupport (deriv (fun value ↦
      phaseAmplitudeIterate inverse order amplitude (parameter, value) *
        inverse (parameter, value))) ⊆ _
    exact tsupport_deriv_subset.trans (tsupport_mul_subset_left.trans ih)

theorem exists_norm_integral_exp_mul_le_of_normalized_inverse {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {parameters : Set E}
    (hparameters : IsCompact parameters) (lower upper : ℝ) (order : ℕ)
    {amplitude inverse : E × ℝ → ℂ} (hamplitude : ContDiff ℝ ∞ amplitude)
    (hinverse : ContDiff ℝ ∞ inverse)
    (hsupport : ∀ parameter ∈ parameters,
      tsupport (fun point ↦ amplitude (parameter, point)) ⊆ Icc lower upper) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ parameter ∈ parameters, ∀ {phase : ℝ → ℂ},
      ContDiff ℝ ∞ phase → (∀ point ∈ Icc lower upper, ‖Complex.exp (phase point)‖ ≤ 1) →
      ∀ {rate : ℝ}, 0 < rate →
        (∀ point ∈ tsupport (fun value ↦ amplitude (parameter, value)),
          inverse (parameter, point) * deriv phase point = rate) →
        ‖∫ point : ℝ, Complex.exp (phase point) * amplitude (parameter, point)‖ ≤
          bound / rate ^ order := by
  let step := fun (index : ℕ) (parameter : E) (point : ℝ) ↦
    phaseAmplitudeIterate inverse index amplitude
    (parameter, point)
  obtain ⟨bound, hbound⟩ := (hparameters.prod isCompact_Icc).exists_bound_of_continuousOn
    (contDiff_phaseAmplitudeIterate hinverse hamplitude order).continuous.continuousOn
  refine ⟨max bound 0 * volume.real (Icc lower upper), by positivity, ?_⟩
  intro parameter hparameter phase hphase hexp rate hrate hspeed
  have hslice : ContDiff ℝ ∞ (fun point : ℝ ↦ (parameter, point)) :=
    contDiff_const.prodMk contDiff_id
  have hsmooth (index : ℕ) : ContDiff ℝ ∞ (step index parameter) :=
    (contDiff_phaseAmplitudeIterate hinverse hamplitude index).comp hslice
  have hsub (index : ℕ) : tsupport (step index parameter) ⊆
      tsupport (fun value ↦ amplitude (parameter, value)) :=
    tsupport_phaseAmplitudeIterate_subset parameter index
  have hsupp (index : ℕ) : tsupport (step index parameter) ⊆ Icc lower upper :=
    (hsub index).trans (hsupport parameter hparameter)
  have hinv : ContDiff ℝ ∞ (fun point ↦ (rate : ℂ)⁻¹ * inverse (parameter, point)) :=
    contDiff_const.mul (hinverse.comp hslice)
  have hstep (index : ℕ) :
      (∫ point : ℝ, Complex.exp (phase point) * step index parameter point) =
        -((rate : ℂ)⁻¹ * ∫ point : ℝ, Complex.exp (phase point) *
          step (index + 1) parameter point) := by
    rw [integral_exp_mul_eq_neg_of_mul_speed_eq hphase hinv (hsmooth index)
        (isCompact_Icc.of_isClosed_subset isClosed_closure (hsupp index))]
    · congr 1
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with point
      have hdiff : Differentiable ℝ (fun value : ℝ ↦
          step index parameter value * inverse (parameter, value)) :=
        ((hsmooth index).mul (hinverse.comp hslice)).differentiable (by simp)
      have hderiv := hdiff point
      have heq := (hderiv.hasDerivAt.const_mul ((rate : ℂ)⁻¹)).deriv
      change Complex.exp (phase point) *
        deriv (fun value ↦ step index parameter value *
          ((rate : ℂ)⁻¹ * inverse (parameter, value))) point = _
      simp_rw [mul_left_comm (step index parameter _) ((rate : ℂ)⁻¹), heq]
      change Complex.exp (phase point) * ((rate : ℂ)⁻¹ * step (index + 1) parameter point) = _
      ring
    · intro point hp
      rw [mul_assoc, hspeed point (hsub index hp), inv_mul_cancel₀ (by exact_mod_cast hrate.ne')]
  have hiterate (index : ℕ) :
      ‖∫ point : ℝ, Complex.exp (phase point) * amplitude (parameter, point)‖ =
        ‖∫ point : ℝ, Complex.exp (phase point) * step index parameter point‖ / rate ^ index := by
    induction index with
    | zero => simp [step, phaseAmplitudeIterate]
    | succ index ih =>
      rw [ih, hstep index, norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hrate, pow_succ]
      field_simp
  rw [hiterate order]
  gcongr
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc lower upper) (fun point hp ↦
    show Complex.exp (phase point) * step order parameter point = 0 by
      rw [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hp (hsupp order hmem)), mul_zero])]
  refine norm_setIntegral_le_of_norm_le_const_ae isCompact_Icc.measure_lt_top ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with point hp
  rw [norm_mul]
  exact (mul_le_mul (hexp point hp) ((hbound (parameter, point) ⟨hparameter, hp⟩).trans
    (le_max_left _ _)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem exists_contDiff_eqOn_inv_abs_ge {threshold : ℝ} (hthreshold : 0 < threshold) :
    ∃ inverse : ℝ → ℝ, ContDiff ℝ ∞ inverse ∧
      EqOn inverse Inv.inv {value | threshold ≤ |value|} := by
  let bump : ContDiffBump (0 : ℝ) := ⟨threshold / 2, threshold, by positivity, by linarith⟩
  let inverse : ℝ → ℝ := fun value ↦ (1 - bump value) / value
  refine ⟨inverse, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro value
    by_cases hzero : value = 0
    · subst value
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [bump.eventuallyEq_one] with value hv
      change bump value = 1 at hv
      simp [inverse, hv]
    · exact (contDiffAt_const.sub bump.contDiffAt).div contDiffAt_id hzero
  · intro value hv
    have hzero := bump.zero_of_le_dist (by simpa [Real.dist_eq, bump] using hv)
    simp [inverse, hzero, one_div]

theorem exists_norm_integral_exp_add_linear_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {parameters : Set E}
    (hparameters : IsCompact parameters) (lower upper : ℝ) (order : ℕ)
    {amplitude : E × ℝ → ℂ} {phase : E × ℝ → ℝ}
    (hamplitude : ContDiff ℝ ∞ amplitude) (hphase : ContDiff ℝ ∞ phase)
    (hsupport : ∀ parameter ∈ parameters,
      tsupport (fun point ↦ amplitude (parameter, point)) ⊆ Icc lower upper) :
    ∃ radius : ℝ, 1 ≤ radius ∧ ∃ bound : ℝ, 0 ≤ bound ∧
      ∀ parameter ∈ parameters, ∀ {rate displacement offset : ℝ},
        0 < rate → radius ≤ |displacement| →
        ‖∫ point : ℝ, Complex.exp ((↑(rate * (displacement * point +
            phase (parameter, point)) + offset) : ℂ) * Complex.I) *
            amplitude (parameter, point)‖ ≤ bound / (rate * |displacement|) ^ order := by
  let speed (point : E × ℝ) := fderiv ℝ phase point (0, 1)
  have hsmoothSpeed : ContDiff ℝ ∞ speed :=
    (hphase.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  obtain ⟨speedBound, hspeedBound⟩ := (hparameters.prod isCompact_Icc).exists_bound_of_continuousOn
    hsmoothSpeed.continuous.continuousOn
  let radius := 2 * max speedBound 1
  have hradius : 1 ≤ radius := by linarith [le_max_right speedBound 1]
  obtain ⟨reciprocal, hreciprocal, hreciprocalEq⟩ :=
    exists_contDiff_eqOn_inv_abs_ge (by norm_num : (0 : ℝ) < 1 / 2)
  let params := parameters ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ))
  let amp (point : (E × (ℝ × ℝ)) × ℝ) := amplitude (point.1.1, point.2)
  let inverse (point : (E × (ℝ × ℝ)) × ℝ) : ℂ :=
    (reciprocal (point.1.2.1 + point.1.2.2 * speed (point.1.1, point.2)) : ℝ) *
      (-Complex.I)
  have hsmoothAmp : ContDiff ℝ ∞ amp := hamplitude.comp (by fun_prop)
  have hsmoothInv : ContDiff ℝ ∞ inverse := by
    have hinner : ContDiff ℝ ∞ (fun point : (E × (ℝ × ℝ)) × ℝ ↦
        point.1.2.1 + point.1.2.2 * speed (point.1.1, point.2)) := by fun_prop
    unfold inverse
    exact ((Complex.ofRealCLM.contDiff.comp (hreciprocal.comp hinner)).mul contDiff_const)
  obtain ⟨bound, hbound, hestimate⟩ := exists_norm_integral_exp_mul_le_of_normalized_inverse
    (hparameters.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact params) lower upper order
      hsmoothAmp hsmoothInv (fun parameter hp ↦ hsupport parameter.1 hp.1)
  refine ⟨radius, hradius, bound, hbound, ?_⟩
  intro parameter hparameter rate displacement offset hrate hdisplacement
  have hpos : 0 < |displacement| := lt_of_lt_of_le zero_lt_one (hradius.trans hdisplacement)
  have hone : 1 ≤ |displacement| := hradius.trans hdisplacement
  let signTerm := displacement / |displacement|
  let invTerm := |displacement|⁻¹
  have hsign : |signTerm| = 1 := by simp [signTerm, abs_div, hpos.ne']
  have hinv : 0 ≤ invTerm := inv_nonneg.mpr hpos.le
  have hinvOne : invTerm ≤ 1 := inv_le_one_of_one_le₀ hone
  have hparams : (parameter, signTerm, invTerm) ∈ params := by
    refine ⟨hparameter, ?_, ⟨by linarith, hinvOne⟩⟩
    exact abs_le.mp hsign.le
  let phaseSlice (point : ℝ) : ℂ :=
    (↑(rate * (displacement * point + phase (parameter, point)) + offset) : ℂ) * Complex.I
  have hslice : ContDiff ℝ ∞ (fun point : ℝ ↦ phase (parameter, point)) :=
    hphase.comp (contDiff_const.prodMk contDiff_id)
  have hsmooth : ContDiff ℝ ∞ phaseSlice := by
    unfold phaseSlice
    exact (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul ((contDiff_const.mul contDiff_id).add hslice)).add
        contDiff_const)).mul contDiff_const
  refine hestimate _ hparams hsmooth (fun point _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    (mul_pos hrate hpos) ?_
  intro point hpoint
  have hp : point ∈ Icc lower upper := hsupport parameter hparameter hpoint
  have hspeed : |speed (parameter, point)| ≤ speedBound :=
    hspeedBound _ ⟨hparameter, hp⟩
  have hsmall : |invTerm * speed (parameter, point)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hinv]
    change |displacement|⁻¹ * _ ≤ _
    rw [inv_mul_eq_div, div_le_iff₀ hpos]
    have htwice : 2 * speedBound ≤ |displacement| :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans hdisplacement
    linarith
  have hnonzero : 1 / 2 ≤ |signTerm + invTerm * speed (parameter, point)| := by
    have h := abs_sub_le (signTerm + invTerm * speed (parameter, point)) 0
      (invTerm * speed (parameter, point))
    rw [add_sub_cancel_right, hsign, sub_zero, zero_sub, abs_neg] at h
    linarith only [h, hsmall]
  have hsliceDeriv : HasDerivAt (fun value ↦ phase (parameter, value)) (speed (parameter, point))
      point := by
    let slice : ℝ →L[ℝ] E × ℝ := (0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ)
    have hpointSlice : HasDerivAt (fun value : ℝ ↦ (parameter, value)) (0, 1) point := by
      simpa [slice] using (slice.hasDerivAt (x := point)).const_add (parameter, 0)
    exact (hphase.differentiable (by simp) (parameter, point)).hasFDerivAt.comp_hasDerivAt
      point hpointSlice
  have hphaseDeriv : deriv phaseSlice point =
      (↑(rate * (displacement + speed (parameter, point))) : ℂ) * Complex.I := by
    have hreal := (((hasDerivAt_id' point).const_mul displacement).add hsliceDeriv).const_mul rate
    have hcomplex := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt point (hreal.add_const offset)
    simpa [phaseSlice] using (hcomplex.mul_const Complex.I).deriv
  have hrew : signTerm + invTerm * speed (parameter, point) =
      (displacement + speed (parameter, point)) / |displacement| := by
    dsimp only [signTerm, invTerm]
    simp only [div_eq_mul_inv]
    ring
  change (↑(reciprocal (signTerm + invTerm * speed (parameter, point))) : ℂ) *
    (-Complex.I) * deriv phaseSlice point = _
  rw [hreciprocalEq (show signTerm + invTerm * speed (parameter, point) ∈
    {value : ℝ | 1 / 2 ≤ |value|} from hnonzero), hphaseDeriv, hrew]
  have hsum : displacement + speed (parameter, point) ≠ 0 := by
    rw [hrew] at hnonzero
    intro hz
    norm_num [hz] at hnonzero
  push_cast
  calc
    _ = ((↑(displacement + speed (parameter, point)) : ℂ) / ↑|displacement|)⁻¹ *
          ((↑rate : ℂ) * ↑(displacement + speed (parameter, point))) := by
      push_cast
      calc
        _ = ((↑displacement + ↑(speed (parameter, point))) / (↑|displacement| : ℂ))⁻¹ *
            (↑rate * (↑displacement + ↑(speed (parameter, point)))) *
            (-Complex.I * Complex.I) := by ring
        _ = _ := by simp [neg_mul, Complex.I_mul_I]
    _ = _ := by
      push_cast
      field_simp [show (↑|displacement| : ℂ) ≠ 0 by exact_mod_cast hpos.ne',
        show (↑displacement + ↑(speed (parameter, point)) : ℂ) ≠ 0 by exact_mod_cast hsum]

end Erdos352
