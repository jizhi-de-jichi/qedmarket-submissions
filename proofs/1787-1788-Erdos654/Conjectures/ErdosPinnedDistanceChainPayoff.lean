import Conjectures.ErdosPinnedDistanceHullMarkedRoot
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening

/-! Single-atom descent for a positive-mass chain. The same neighborhood and the same
linear inequality are used at every depth. -/

namespace ErdosPinnedDistances
open HullSampling MeasureTheory Set Filter Metric
open scoped ENNReal Topology
noncomputable section
open Classical

def chainPayoff (μ : Measure RankSquare) (C U : Set RankSquare) : Prop :=
  20000 * μ (U \ C) < μ C

theorem chainPayoff_neighborhood (ρ : ProbabilityMeasure RankSquare) {C : Set RankSquare}
    (hc : IsClosed C) (hm : 0 < (ρ : Measure RankSquare) C) :
    ∃ U : Set RankSquare, ∃ r : ℝ, IsOpen U ∧ 0 < r ∧ thickening r C ⊆ U ∧ chainPayoff ρ C U := by
  let ν : Measure RankSquare := ρ
  have hpos : 0 < ν.real C := (ENNReal.toReal_pos hm.ne' (measure_ne_top _ _))
  let e := ν.real C / 40000
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨U,hCU,hU,hsmall⟩ := C.exists_isOpen_lt_add (μ := ν) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨r,hr,hrU⟩ := hc.isCompact.exists_cthickening_subset_open hU hCU
  refine ⟨U,r,hU,hr,(thickening_subset_cthickening _ _).trans hrU,?_⟩
  change 20000 * ν (U \ C) < ν C
  rw [← ENNReal.toReal_lt_toReal (by finiteness) (measure_ne_top _ _),ENNReal.toReal_mul]
  have hsr := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by finiteness)).mpr hsmall
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he.le] at hsr
  have hsub : ν (U \ C) = ν U - ν C := measure_sdiff hCU hc.measurableSet.nullMeasurableSet (measure_ne_top _ _)
  rw [hsub,ENNReal.toReal_sub_of_le (measure_mono hCU) (measure_ne_top _ _)]
  norm_num only [ENNReal.toReal_ofNat]
  change ν.real U < ν.real C + e at hsr
  change _ * (ν.real U - ν.real C) < ν.real C
  dsimp [e] at hsr
  linarith

/-- If the marked mass is carried by countably many spatial sites, at least one
of them retains the strict inequality against the penalty measure. -/
theorem positive_atom_of_payoff {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (m p : Measure X) {A : Set X} (hA : A.Countable) (hfull : m A = m univ)
    (h : 20000 * p univ < m univ) :
    ∃ z ∈ A, 20000 * p {z} < m {z} := by
  by_contra! hn
  have decomp (ν : Measure X) : ν A = ∑' z : A, ν {(z:X)} := by
    have eq : (⋃ z ∈ A, ({z} : Set X)) = A := by ext x; simp
    simpa only [eq] using (measure_biUnion (μ := ν) (f := fun z => ({z} : Set X)) hA
      (fun x _ y _ hxy => by simpa using hxy) (fun z _ => measurableSet_singleton z))
  have H : m A ≤ 20000 * p A := by
    rw [decomp m,decomp p,← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (fun z => hn z z.2)
  exact h.not_ge ((hfull ▸ H).trans (mul_le_mul_right (measure_mono (subset_univ A)) _))

/-- A short rank box meeting the chain lies in its fixed neighborhood. -/
theorem short_rank_box {C U B : Set RankSquare} {r p : ℝ} (hs : thickening r C ⊆ U)
    (hp : p < r) (hB : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ p)
    (ρ : ProbabilityMeasure RankSquare) (hfull : B ∈ ae (ρ : Measure RankSquare))
    (hw : chainPayoff ρ C U) :
    (ρ : Measure RankSquare) Cᶜ ≤ (1/10000:ℝ≥0∞) := by
  have hm : 0 < (ρ : Measure RankSquare) C := lt_of_le_of_lt (by positivity) hw
  obtain ⟨z,hz,hzB⟩ := ((frequently_ae_mem_iff.mpr hm.ne').and_eventually hfull).exists
  have hBU : B ⊆ U := fun x hx => hs (mem_thickening_iff.mpr ⟨z,hz,(hB x hx z hzB).trans_lt hp⟩)
  have hU : U ∈ ae (ρ : Measure RankSquare) := Filter.mem_of_superset hfull hBU
  have he : (U \ C) =ᵐ[(ρ : Measure RankSquare)] Cᶜ := by
    filter_upwards [hU] with x hx
    exact propext ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  have heq : (ρ : Measure RankSquare) (U \ C) = (ρ : Measure RankSquare) Cᶜ := measure_congr he
  have lim : 20000 * (ρ : Measure RankSquare) Cᶜ ≤ 1 := calc
    _ = 20000 * (ρ : Measure RankSquare) (U \ C) := congrArg (20000 * ·) heq.symm
    _ ≤ (ρ : Measure RankSquare) C := hw.le
    _ ≤ 1 := prob_le_one
  have hlim := ENNReal.toReal_mono (by simp) lim
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)]
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_div] at hlim ⊢
  linarith

end
end ErdosPinnedDistances
