import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Compatibility with the pinned Qedmarket Mathlib. The later API requires
explicit measurability witnesses for these inequalities. -/
open MeasureTheory
open scoped ENNReal

namespace OAI.Port

variable {α V W F G : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
variable [ENorm V] [TopologicalSpace V] [ENorm W] [TopologicalSpace W]
variable [NormedAddCommGroup F] [NormedAddCommGroup G]

theorem eLpNorm_eq_lintegral_rpow_enorm_toReal
    (hp₀ : p ≠ 0) (hpTop : p ≠ ∞) {f : α → V} (_hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ = (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
  MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hpTop

theorem eLpNorm_one_eq_lintegral_enorm {f : α → V} (_hf : AEStronglyMeasurable f μ) :
    eLpNorm f 1 μ = ∫⁻ x, ‖f x‖ₑ ∂μ :=
  MeasureTheory.eLpNorm_one_eq_lintegral_enorm

theorem eLpNorm_exponent_top {f : α → V} (_hf : AEStronglyMeasurable f μ) :
    eLpNorm f ∞ μ = eLpNormEssSup f μ :=
  MeasureTheory.eLpNorm_exponent_top

theorem eLpNorm_congr_norm_ae {f : α → F} {g : α → G}
    (_hf : AEStronglyMeasurable f μ) (_hg : AEStronglyMeasurable g μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ = ‖g x‖) : eLpNorm f p μ = eLpNorm g p μ :=
  MeasureTheory.eLpNorm_congr_norm_ae h

theorem eLpNorm_congr_enorm_ae {f : α → V} {g : α → W}
    (_hf : AEStronglyMeasurable f μ) (_hg : AEStronglyMeasurable g μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ = ‖g x‖ₑ) : eLpNorm f p μ = eLpNorm g p μ :=
  MeasureTheory.eLpNorm_congr_enorm_ae h

theorem eLpNorm_mono_ae {f : α → F} {g : α → G} (_hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) : eLpNorm f p μ ≤ eLpNorm g p μ :=
  MeasureTheory.eLpNorm_mono_ae h

theorem eLpNorm_mono_ae_real {f : α → F} {g : α → ℝ} (_hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x) : eLpNorm f p μ ≤ eLpNorm g p μ :=
  MeasureTheory.eLpNorm_mono_ae_real h

end OAI.Port
