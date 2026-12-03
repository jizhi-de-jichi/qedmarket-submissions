import Conjectures.ErdosPinnedDistanceHullRootRanks
import Conjectures.ErdosPinnedDistanceCarrierChains
import Mathlib.MeasureTheory.Measure.Regular

/-! A sector-comparable spatial marginal lies on a graph of Lipschitz constant one half
in an explicit orthonormal coordinate system. -/

namespace ErdosPinnedDistances.HullSampling
open MeasureTheory Filter Set
noncomputable section
open Classical

private def centerSlope : Fin 8 → ℝ := ![-2,-1/2,1/2,2,-2,-1/2,1/2,2]

private theorem absBound {x y : ℝ} (h : (-y ≤ x ∧ x ≤ y) ∨ (y ≤ x ∧ x ≤ -y)) : |x| ≤ |y| := by
  rcases h with H | H
  · exact (abs_le.mpr H).trans (le_abs_self y)
  · exact (abs_le.mpr ⟨by linarith [H.1],H.2⟩).trans (neg_le_abs y)

private theorem sector_inequality (i : Fin 8) (p q : Plane) (h : sectorComparable (LinearEquiv.refl ℝ Plane) i p q) :
    2*|(p 1-q 1)-centerSlope i*(p 0-q 0)| ≤ |(p 0-q 0)+centerSlope i*(p 1-q 1)| := by
  have twice (x : ℝ) : 2*|x| = |2*x| := by rw [abs_mul]; norm_num
  rcases h with h | h
  all_goals
    rcases h with ⟨h₁,h₂⟩
    fin_cases i <;> norm_num [sectorRanks,centerSlope,project,sectorNormals] at h₁ h₂ ⊢ <;>
      rw [twice] <;>
      apply absBound <;> first | exact Or.inl ⟨by linarith,by linarith⟩ | exact Or.inr ⟨by linarith,by linarith⟩

def graphFrame (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) : Plane ≃ₗᵢ[ℝ] Plane := e.trans (turn (centerSlope i))

theorem sector_graph_slope (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) {p q : Plane}
    (h : sectorComparable e.toLinearEquiv i p q) :
    2*|graphFrame e i p 1-graphFrame e i q 1| ≤ |graphFrame e i p 0-graphFrame e i q 0| := by
  have H := sector_inequality i (e p) (e q) h
  let t := centerSlope i
  have ht : 0 < Real.sqrt (1+t^2) := Real.sqrt_pos.mpr (by positivity)
  change 2*|(turn t (e p)) 1-(turn t (e q)) 1| ≤ |(turn t (e p)) 0-(turn t (e q)) 0|
  simp only [turn_apply₀,turn_apply₁,← sub_div,abs_div,abs_of_pos ht,← mul_div_assoc,
    div_le_div_iff_of_pos_right ht]
  convert H using 2 <;> congr 1 <;> dsimp [t] <;> ring

theorem sectorComparable_closed (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) :
    IsClosed {q : Plane × Plane | sectorComparable e.toLinearEquiv i q.1 q.2} := by
  have pr (v : ℝ × ℝ) : Continuous (fun x : Plane => project v (e x)) :=
    (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp e.continuous)).add
      (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp e.continuous))
  have hr : Continuous (sectorRanks e.toLinearEquiv i) := (pr _).prodMk (pr _).neg
  exact (isClosed_le (hr.comp continuous_fst) (hr.comp continuous_snd)).union
    (isClosed_le (hr.comp continuous_snd) (hr.comp continuous_fst))

theorem support_sector_chain (μ : Measure Plane) [IsFiniteMeasure μ] (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8)
    (h : ∀ᵐ q ∂μ.prod μ, sectorComparable e.toLinearEquiv i q.1 q.2) :
    ∀ x ∈ μ.support, ∀ y ∈ μ.support, sectorComparable e.toLinearEquiv i x y := by
  intro x hx y hy
  change (x,y) ∈ {q : Plane × Plane | sectorComparable e.toLinearEquiv i q.1 q.2}
  apply (μ.prod μ).support_subset_of_isClosed (sectorComparable_closed e i) h
  apply (Measure.mem_support_iff_forall _).mpr
  intro s hs
  obtain ⟨U,V,hU,hxU,hV,hyV,hsub⟩ := mem_nhds_prod_iff'.mp hs
  have a := (Measure.mem_support_iff_forall _).mp hx U (hU.mem_nhds hxU)
  have b := (Measure.mem_support_iff_forall _).mp hy V (hV.mem_nhds hyV)
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Measure.prod_prod]
  exact pos_iff_ne_zero.mpr (mul_ne_zero a.ne' b.ne')

theorem horizontal_graph_piece {μ : Measure Plane} [IsFiniteMeasure μ] (e : Plane ≃ₗᵢ[ℝ] Plane)
    (i : Fin 8) (h : ∀ᵐ q ∂μ.prod μ, sectorComparable e.toLinearEquiv i q.1 q.2) {H : Set Plane}
    (hH : H ⊆ μ.support) : HorizontalChain ((graphFrame e i).toIsometryEquiv '' H) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have hs := sector_graph_slope e i (support_sector_chain μ e i h x (hH hx) y (hH hy))
  change |graphFrame e i x 1-graphFrame e i y 1| ≤ |graphFrame e i x 0-graphFrame e i y 0|
  linarith [abs_nonneg (graphFrame e i x 1-graphFrame e i y 1)]

/-- A positive diffuse part of a sector-comparable marked marginal gives a compact
graph piece with positive mass and no atoms of the ambient spatial law. -/
theorem positive_compact_graph {σ ν : Measure Plane} [IsFiniteMeasure σ] [IsFiniteMeasure ν]
    (hdom : σ ≤ ν) (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8)
    (h : ∀ᵐ q ∂σ.prod σ, sectorComparable e.toLinearEquiv i q.1 q.2)
    (hd : 0 < σ {x | ν {x}=0}) : ∃ H : Set Plane, IsCompact H ∧ 0 < ν H ∧
      (∀ x ∈ H, ν {x}=0) ∧ HorizontalChain ((graphFrame e i).toIsometryEquiv '' H) := by
  let A := {x : Plane | ν {x}=0}
  have hA : MeasurableSet A := by
    have H := Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id
    have Eq : A = {x : Plane | 0 < ν {u | id u=x}}ᶜ := by ext x; simp [A]
    rw [Eq]
    exact H.measurableSet.compl
  have hmass : 0 < σ (σ.support ∩ A) := by
    exact hd.trans_eq (σ.measure_inter_eq_of_ae (t := σ.support) (s := A) σ.support_mem_ae).symm
  obtain ⟨H,hH,hK,hm⟩ := (Measure.isClosed_support.measurableSet.inter hA).exists_lt_isCompact hmass
  exact ⟨H,hK,hm.trans_le (hdom H),fun x hx => (hH hx).2,
    horizontal_graph_piece e i h (fun x hx => (hH hx).1)⟩

end
end ErdosPinnedDistances.HullSampling
