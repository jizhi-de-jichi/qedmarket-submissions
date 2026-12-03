import Brennan.Quadratic
import OAI.Analysis.IntegralMeans.Spectrum

/-! Port of the inverse-square integral-means estimate. The bounded-image
lower bound uses a quadratic witness in place of the unbounded Koebe map. -/

noncomputable section

namespace BrennanConjecture.Port

open Complex Filter MeasureTheory Set Topology OAI.Brennan

private abbrev boundaryFilter := 𝓝[Iio 1] (1 : ℝ)

private def boundaryMean (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∫ θ in Ioc (-Real.pi) Real.pi,
    ‖deriv f (r • exp (Complex.I * θ))‖ ^ (-2 : ℝ)

private def boundarySlope (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  Real.log (boundaryMean f r) / Real.log (1 / (1 - r))

private theorem schlicht_of_normalized {f : ℂ → ℂ} (hf : IsUnivalentNormalized f) :
    Schlicht f := by
  have hDisk : disk = unitDisk := by ext z; simp [disk, unitDisk, Metric.mem_ball, dist_zero_right]
  refine ⟨⟨?_, ?_⟩, hf.map_zero, hf.deriv_zero⟩
  · rw [hDisk]
    exact hf.analyticOn.differentiableOn
  · rw [hDisk]
    exact hf.injOn

private theorem boundaryMean_eq (f : ℂ → ℂ) (r : ℝ) :
    boundaryMean f r = (2 * Real.pi) * integralMean f (-2) r := by
  unfold boundaryMean integralMean
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul,
    intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]
  simp only [Complex.real_smul, mul_comm Complex.I]

private theorem spectrum_eq_limsup (f : ℂ → ℂ) :
    integralMeansSpectrum f (-2) = limsup (boundarySlope f) boundaryFilter := by
  unfold integralMeansSpectrum
  apply limsup_congr
  filter_upwards [eventually_radius] with r hr
  change Real.log (boundaryMean f r) / |Real.log (1 - r)| = boundarySlope f r
  rw [boundarySlope, one_div, Real.log_inv,
    abs_of_nonpos (Real.log_nonpos (by linarith [hr.2]) (by linarith [hr.1]))]

private theorem quadratic_arc_inverse_lower {r θ : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1)
    (hθ : |θ| ≤ 1 - r) :
    1 / (4 * (1 - r) ^ 2) ≤ ‖deriv quadratic (circlePoint r θ)‖ ^ (-2 : ℝ) := by
  have hr0 : 0 ≤ r := by linarith
  have hd : 0 < 1 - r := sub_pos.mpr hr1
  have he : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
    simpa [mul_comm] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ))
  have hbound : ‖1 - circlePoint r θ‖ ≤ 2 * (1 - r) := by
    have hident : (1 : ℂ) - circlePoint r θ =
        ((1 - r : ℝ) : ℂ) - (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1) := by
      simp only [circlePoint, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hident]
    calc
      _ ≤ ‖((1 - r : ℝ) : ℂ)‖ + ‖(r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1)‖ :=
        norm_sub_le _ _
      _ ≤ (1 - r) + r * |θ| := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hd, abs_of_nonneg hr0]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he hr0)
      _ ≤ 2 * (1 - r) := by nlinarith [abs_nonneg θ]
  have hq := schlicht_of_normalized quadratic_normalized
  have hn := norm_pos_iff.mpr (univalent_deriv_ne_zero Metric.isOpen_ball hq.1
    (circlePoint_mem_disk hr0 hr1 θ))
  have hderivbound : ‖deriv quadratic (circlePoint r θ)‖ ≤ 2 * (1-r) := by
    rw [(quadratic_hasDerivAt (circlePoint r θ)).deriv]
    exact hbound
  have hb := Real.rpow_le_rpow_of_nonpos hn hderivbound (by norm_num : (-2 : ℝ) ≤ 0)
  refine (show 1 / (4 * (1 - r) ^ 2) = (2 * (1 - r)) ^ (-2 : ℝ) by
    rw [Real.rpow_neg (by positivity), Real.rpow_two]; ring).trans_le hb

private theorem quadratic_boundary_lower {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1) :
    1 / (2 * (1 - r)) ≤ boundaryMean quadratic r := by
  let F : ℝ → ℝ := fun θ => ‖deriv quadratic (circlePoint r θ)‖ ^ (-2 : ℝ)
  have hF := (continuous_circle_deriv_rpow (schlicht_of_normalized quadratic_normalized).1
    (by linarith : 0 ≤ r) hr1 (-2)).intervalIntegrable (μ := volume)
  have hpart := intervalIntegral.integral_mono_on (by linarith : -(1-r) ≤ 1-r)
    (intervalIntegrable_const (a := -(1-r)) (b := 1-r) (c := 1 / (4 * (1-r)^2)))
    (hF (-(1-r)) (1-r)) (fun θ hθ => quadratic_arc_inverse_lower hr hr1 (abs_le.mpr hθ))
  have heq : (∫ _ in -(1-r)..(1-r), 1 / (4 * (1-r)^2)) = 1 / (2 * (1-r)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  rw [heq] at hpart
  have hlarge := intervalIntegral.integral_mono_interval
    (by linarith [Real.pi_gt_three] : -Real.pi ≤ -(1-r)) (by linarith : -(1-r) ≤ 1-r)
    (by linarith [Real.pi_gt_three] : 1-r ≤ Real.pi)
    (Eventually.of_forall (fun θ => Real.rpow_nonneg (norm_nonneg (deriv quadratic (circlePoint r θ))) (-2)))
    (hF (-Real.pi) Real.pi)
  rw [boundaryMean_eq, integralMean, ← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]
  exact hpart.trans hlarge

private theorem boundaryMean_general_lower {f : ℂ → ℂ} (hf : Schlicht f) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) :
    (2 * Real.pi / 4) * (1 - r) ^ 6 ≤ boundaryMean f r := by
  have hd := sub_pos.mpr hr1
  let F : ℝ → ℝ := fun θ => ‖deriv f (circlePoint r θ)‖ ^ (-2 : ℝ)
  have hF := (continuous_circle_deriv_rpow hf.1 hr hr1 (-2)).intervalIntegrable (μ := volume)
  have hpoint (θ : ℝ) : (1 - r) ^ 6 / 4 ≤ F θ := by
    have hz := circlePoint_mem_disk hr hr1 θ
    have hnorm : ‖circlePoint r θ‖ ≤ r := by
      rw [circlePoint, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
      simp [Complex.norm_exp, Complex.mul_re]
    have hb := schlicht_deriv_compact_bound hf hr1 hnorm
    have hp := norm_pos_iff.mpr (univalent_deriv_ne_zero Metric.isOpen_ball hf.1 hz)
    have h := Real.rpow_le_rpow_of_nonpos hp hb (by norm_num : (-2 : ℝ) ≤ 0)
    refine (show (1 - r) ^ 6 / 4 = (2 / (1 - r) ^ 3) ^ (-2 : ℝ) by
      rw [Real.rpow_neg (by positivity), Real.rpow_two]
      field_simp [hd.ne']
      ring).trans_le h
  have hint := intervalIntegral.integral_mono_on (neg_le_self Real.pi_pos.le)
    intervalIntegrable_const (hF (-Real.pi) Real.pi) (fun θ _ => hpoint θ)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  rw [boundaryMean_eq, integralMean, ← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]
  change (2 * Real.pi / 4) * (1-r)^6 ≤ ∫ θ in -Real.pi..Real.pi, F θ
  rw [show (2 * Real.pi / 4) * (1-r)^6 = (Real.pi - -Real.pi) * ((1-r)^6 / 4) by ring]
  exact hint

private theorem log_power_lower {M C a r : ℝ} (hC : 0 < C) (hr : 0 < r) (hr1 : r < 1)
    (h : C * (1 - r) ^ (-a) ≤ M) :
    Real.log C / Real.log (1 / (1 - r)) + a ≤ Real.log M / Real.log (1 / (1 - r)) := by
  have hd : 0 < 1 - r := sub_pos.mpr hr1
  have hl : 0 < Real.log (1 / (1 - r)) := Real.log_pos ((one_lt_div hd).mpr (by linarith))
  have hm := Real.log_le_log (mul_pos hC (Real.rpow_pos_of_pos hd _)) h
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hd _).ne', Real.log_rpow hd] at hm
  rw [le_div_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
  rw [one_div, Real.log_inv, mul_neg]
  simpa only [neg_mul] using hm

private theorem log_slope_tendsto (C a : ℝ) :
    Tendsto (fun r : ℝ => Real.log C / Real.log (1 / (1 - r)) + a)
      boundaryFilter (𝓝 a) := by
  simpa [Function.comp_def] using (tendsto_log_boundary.const_div_atTop (Real.log C)).add_const a

private theorem boundarySlope_upper_eventually {f : ℂ → ℂ} (hf : Schlicht f) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, boundarySlope f ≤ᶠ[boundaryFilter]
      (fun r => Real.log C / Real.log (1 / (1 - r)) + (1 + ε)) := by
  obtain ⟨C, hC, hbound⟩ := uniform_inverse_square_bound ε hε
  refine ⟨2 * Real.pi * C, ?_⟩
  filter_upwards [eventually_radius] with r hr
  have hpos := integralMean_pos hf.1 (by linarith [hr.1]) hr.2 (-2)
  have hm : 0 < boundaryMean f r := by rw [boundaryMean_eq]; positivity
  apply log_power_upper hm (by positivity) (by linarith [hr.1]) hr.2
  rw [boundaryMean_eq, show -(1 + ε) = -1 - ε by ring,
    mul_assoc (2 * Real.pi) C]
  exact mul_le_mul_of_nonneg_left (hbound f hf r hr.1 hr.2) (by positivity)

private theorem boundarySlope_cobounded {f : ℂ → ℂ} (hf : Schlicht f) :
    boundaryFilter.IsCoboundedUnder (· ≤ ·) (boundarySlope f) := by
  let C := 2 * Real.pi / 4
  have ht := log_slope_tendsto C (-6)
  apply IsCoboundedUnder.of_frequently_ge (a := -7)
  apply Eventually.frequently
  filter_upwards [(tendsto_order.mp ht).1 (-7) (by norm_num), eventually_radius] with r hl hr
  apply hl.le.trans
  apply log_power_lower (by dsimp [C]; positivity) (by linarith [hr.1]) hr.2
  rw [neg_neg, show (1-r) ^ (6 : ℝ) = (1-r) ^ (6 : ℕ) from Real.rpow_natCast _ 6]
  exact boundaryMean_general_lower hf (by linarith [hr.1]) hr.2

private theorem boundarySlope_bounded {f : ℂ → ℂ} (hf : Schlicht f) :
    boundaryFilter.IsBoundedUnder (· ≤ ·) (boundarySlope f) := by
  obtain ⟨C, h⟩ := boundarySlope_upper_eventually hf (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨b, hb⟩ := (log_slope_tendsto C (1 + 1)).isBoundedUnder_le.eventually_le
  exact isBoundedUnder_of_eventually_le (h.trans hb)

private theorem spectrum_le_one {f : ℂ → ℂ} (hf : IsUnivalentNormalized f) :
    integralMeansSpectrum f (-2) ≤ 1 := by
  rw [spectrum_eq_limsup]
  have hsch := schlicht_of_normalized hf
  by_contra! h
  let ε := (limsup (boundarySlope f) boundaryFilter - 1) / 2
  obtain ⟨C, hu⟩ := boundarySlope_upper_eventually hsch (show 0 < ε by dsimp [ε]; linarith)
  have ht := log_slope_tendsto C (1 + ε)
  have he := limsup_le_limsup hu (boundarySlope_cobounded hsch) ht.isBoundedUnder_le
  rw [ht.limsup_eq] at he
  dsimp [ε] at he
  linarith

private theorem quadratic_spectrum_ge_one : 1 ≤ integralMeansSpectrum quadratic (-2) := by
  rw [spectrum_eq_limsup]
  have ht := log_slope_tendsto (1 / 2) 1
  rw [← ht.limsup_eq]
  apply limsup_le_limsup _ ht.isCoboundedUnder_le
    (boundarySlope_bounded (schlicht_of_normalized quadratic_normalized))
  filter_upwards [eventually_radius] with r hr
  apply log_power_lower (by norm_num) (by linarith [hr.1]) hr.2
  convert quadratic_boundary_lower hr.1 hr.2 using 1
  rw [Real.rpow_neg (by linarith [hr.2]), Real.rpow_one]
  field_simp [(sub_pos.mpr hr.2).ne']

theorem bounded_spectrum_eq_one : universalSpectrumBounded (-2) = 1 := by
  let S : Set ℝ := {β | ∃ f : ℂ → ℂ, IsUnivalentNormalized f ∧
    Bornology.IsBounded (f '' unitDisk) ∧ β = integralMeansSpectrum f (-2)}
  have hmem : integralMeansSpectrum quadratic (-2) ∈ S :=
    ⟨quadratic, quadratic_normalized, quadratic_bounded, rfl⟩
  have hbound : ∀ b ∈ S, b ≤ 1 := by
    rintro _ ⟨f, hf, _, rfl⟩
    exact spectrum_le_one hf
  change sSup S = 1
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hbound)
    (quadratic_spectrum_ge_one.trans (le_csSup ⟨1, hbound⟩ hmem))

end BrennanConjecture.Port

theorem BrennanConjecture.brennan_universalSpectrumBounded :
    BrennanConjecture.universalSpectrumBounded (-2) = 1 :=
  BrennanConjecture.Port.bounded_spectrum_eq_one
