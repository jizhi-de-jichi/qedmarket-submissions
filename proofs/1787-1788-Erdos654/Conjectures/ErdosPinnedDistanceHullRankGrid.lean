import Conjectures.ErdosPinnedDistanceHullRankInterval
import Conjectures.ErdosPinnedDistanceWeakEmpirical
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! Finite projection ranks, their equally spaced marginal law, and its weak limit. -/

namespace ErdosPinnedDistances.HullSampling
open MeasureTheory Filter Set Finset
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
open Classical

def unitRankLaw : ProbabilityMeasure ℝ := ⟨uniformRankInterval 0 1, ⟨by
  simp [uniformRankInterval,Real.volume_Icc]⟩⟩

private theorem unitRank_coe : (unitRankLaw : Measure ℝ) = volume.restrict (Ico 0 1) := by
  simp [unitRankLaw,uniformRankInterval,restrict_Ico_eq_restrict_Icc]

private theorem index_law (n : ℕ) (hn : 0<n) :
    (unitRankLaw : Measure ℝ).map (fun x : ℝ => ⌊x*n⌋₊) =
      (empirical (range n) (by exact nonempty_range_iff.mpr hn.ne') id : Measure ℕ) := by
  apply Measure.ext_of_singleton
  intro k
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have hm : Measurable (fun x : ℝ => ⌊x*n⌋₊) := (measurable_id.mul_const (n:ℝ)).nat_floor
  rw [unitRank_coe,Measure.map_apply hm (measurableSet_singleton k),
    Measure.restrict_apply (hm (measurableSet_singleton k))]
  rw [empirical_apply _ _ _ _ (measurableSet_singleton k)]
  by_cases hk : k<n
  · have hI : (fun x : ℝ => ⌊x*n⌋₊) ⁻¹' {k} ∩ Ico 0 1 = Ico ((k:ℝ)/n) ((k+1:ℝ)/n) := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_Ico]
      constructor
      · rintro ⟨hx,hx0,_⟩
        have hf := (Nat.floor_eq_iff (mul_nonneg hx0 pos.le)).mp hx
        exact ⟨(div_le_iff₀ pos).mpr hf.1,(lt_div_iff₀ pos).mpr hf.2⟩
      · rintro ⟨hx,hy⟩
        have hx0 := (div_nonneg (Nat.cast_nonneg k) pos.le).trans hx
        have hk' : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
        exact ⟨(Nat.floor_eq_iff (mul_nonneg hx0 pos.le)).mpr
          ⟨(div_le_iff₀ pos).mp hx,(lt_div_iff₀ pos).mp hy⟩,hx0,hy.trans_le ((div_le_one pos).mpr hk')⟩
    rw [hI,Real.volume_Ico]
    rw [show ((k:ℝ)+1)/n-k/n=1/n by ring,ENNReal.ofReal_div_of_pos pos]
    simp [hk]
  · have hI : (fun x : ℝ => ⌊x*n⌋₊) ⁻¹' {k} ∩ Ico 0 1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hx0,hx1⟩
      have H : (k:ℝ) ≤ x*n := (Nat.floor_eq_iff (mul_nonneg hx0 pos.le)).mp hx |>.1
      have hk' : (n:ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_gt hk
      nlinarith
    rw [hI]
    simp [hk]

theorem tendsto_rank_grid (N : ℕ → ℕ) (hN : ∀ n, 0<N n) (hlim : Tendsto N atTop atTop) :
    Tendsto (fun n => empirical (range (N n)) (nonempty_range_iff.mpr (hN n).ne')
      (fun k => (k:ℝ)/N n)) atTop (𝓝 unitRankLaw) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have he (n : ℕ) : (∫ x, f (⌊x*(N n)⌋₊/(N n):ℝ) ∂(unitRankLaw : Measure ℝ)) =
      ∫ x, f x ∂(empirical (range (N n)) (nonempty_range_iff.mpr (hN n).ne')
        (fun k => (k:ℝ)/N n) : Measure ℝ) := by
    rw [← integral_map (by fun_prop : AEMeasurable (fun x : ℝ => ⌊x*(N n)⌋₊) _) (f := fun k : ℕ => f ((k:ℝ)/N n)) (by fun_prop),
      index_law (N n) (hN n),empirical_integral,empirical_integral]
    rfl
  simp_rw [← he]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro n
    exact (f.continuous.measurable.comp (((measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_id.mul_const (N n : ℝ)).nat_floor).div_const _)).aestronglyMeasurable
  · exact integrable_const _
  · intro n; exact Eventually.of_forall fun x => f.norm_coe_le_norm _
  · rw [unitRank_coe]
    filter_upwards [ae_restrict_mem (measurableSet_Ico (a := (0:ℝ)) (b := 1))] with x hx
    exact f.continuous.continuousAt.tendsto.comp
      ((tendsto_nat_floor_mul_div_atTop hx.1).comp (tendsto_natCast_atTop_atTop.comp hlim))

end
end ErdosPinnedDistances.HullSampling
