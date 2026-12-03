import Conjectures.ErdosPinnedDistanceHullDirections
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Pair directions at a node exclude spatial ties outside each positive-mass atom. -/

namespace ErdosPinnedDistances.HullSampling
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- The equality remains closed even when two normalized sites coalesce. -/
theorem fixed_direction_closed {T : Type*} [TopologicalSpace T] {X Y D : T → Plane}
    (hx : Continuous X) (hy : Continuous Y) (hd : Continuous D) :
    IsClosed {w | X w-Y w = dist (X w) (Y w) • D w} :=
  isClosed_eq (hx.sub hy) ((hx.dist hy).smul hd)

theorem fixed_direction_limit {T : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
    {X Y D : T → Plane} (hx : Continuous X) (hy : Continuous Y) (hd : Continuous D)
    {μ : ProbabilityMeasure T} {μs : ℕ → ProbabilityMeasure T} (hl : Tendsto μs atTop (𝓝 μ))
    (he : ∀ n, ∀ᵐ w ∂(μs n : Measure T), X w-Y w = dist (X w) (Y w) • D w) :
    ∀ᵐ w ∂(μ : Measure T), X w-Y w = dist (X w) (Y w) • D w := by
  let R := {w | X w-Y w = dist (X w) (Y w) • D w}
  have H := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl (fixed_direction_closed hx hy hd).isOpen_compl
  have h0 (n : ℕ) : (μs n : Measure T) Rᶜ = 0 := he n
  change (μ : Measure T) Rᶜ ≤ atTop.liminf (fun n => (μs n : Measure T) Rᶜ) at H
  change (μ : Measure T) Rᶜ = 0
  simpa [h0] using H

theorem distinct_projected_pair {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (X Y D : T → Plane) (hD : Measurable D) (law : Measure Plane) (habs : μ.map D ≪ law)
    (e : Plane ≃ₗᵢ[ℝ] Plane) (n : ℝ × ℝ) (hnull : law (axisKernel e.toLinearEquiv n) = 0)
    (he : ∀ᵐ w ∂μ, X w-Y w = dist (X w) (Y w) • D w) :
    ∀ᵐ w ∂μ, X w ≠ Y w → project n (e (X w)) ≠ project n (e (Y w)) := by
  have hs : ∀ᵐ w ∂μ, D w ∉ axisKernel e.toLinearEquiv n := by
    have H := habs hnull
    rw [Measure.map_apply hD (measurableSet_axisKernel e n)] at H
    apply ae_iff.mpr
    simp only [not_not]
    exact H
  filter_upwards [he,hs] with w hw hh hne hproj
  apply hh
  have hδ := (dist_pos.mpr hne).ne'
  refine ⟨fun h => hne (sub_eq_zero.mp (by simpa [h] using hw)),?_⟩
  have H := congrArg (fun v : Plane => project n (e v)) hw
  simp only [map_sub,map_smul,project,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at H
  change project n (e (D w)) = 0
  have hh : dist (X w) (Y w)*project n (e (D w))=0 := by
    simp only [project] at hproj ⊢
    linarith
  exact (mul_eq_zero.mp hh).resolve_left hδ

/-- If two independent samples almost surely have different projections whenever their
spatial positions differ, the projection fiber of an atom has no extra mass. -/
theorem projection_fiber_at_atom {T : Type*} [MeasurableSpace T] (μ : Measure T) [IsFiniteMeasure μ]
    {X : T → Plane} (hX : Measurable X) (V : Plane → ℝ)
    (hpair : ∀ᵐ q ∂μ.prod μ, X q.1 ≠ X q.2 → V (X q.1) ≠ V (X q.2)) {z : Plane}
    (hz : μ {w | X w = z} ≠ 0) : {w | X w = z} =ᵐ[μ] {w | V (X w) = V z} := by
  let E := {w | X w = z}
  have hE : MeasurableSet E := measurableSet_eq_fun hX measurable_const
  let : NeBot (ae (μ.restrict E)) := ae_restrict_neBot.mpr hz
  obtain ⟨w,hw,hp⟩ := ((ae_restrict_mem hE).and ((Measure.ae_ae_of_ae_prod hpair).filter_mono ae_restrict_le)).exists
  change X w = z at hw
  filter_upwards [hp] with v hv
  apply propext
  constructor
  · intro h; exact congrArg V h
  · intro h
    by_contra hne
    exact hv (hw ▸ Ne.symm hne) (hw ▸ Eq.symm h)

end
end ErdosPinnedDistances.HullSampling
