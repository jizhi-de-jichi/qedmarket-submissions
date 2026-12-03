import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Simultaneous control of a shrinking child disk and its threefold enlargement. -/

namespace ErdosPinnedDistances
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal
noncomputable section
open Classical

private theorem atom_window {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : ProbabilityMeasure X} {s : ℕ → ProbabilityMeasure X}
    (h : Tendsto s atTop (𝓝 μ)) (z : X) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∀ᶠ n in atTop,
      (μ : Measure X).real {z} - ε ≤ (s n : Measure X).real (closedBall z r) ∧
      (s n : Measure X).real (closedBall z (3*r)) ≤ (μ : Measure X).real {z} + ε := by
  let m := (μ : Measure X).real {z}
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hm' : ENNReal.ofReal m = (μ : Measure X) {z} :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hu : (μ : Measure X) {z} < ENNReal.ofReal (m+ε) := by
    rw [← hm']; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hm |>.mpr (by linarith)
  obtain ⟨U,hz,hU,hμU⟩ := ({z} : Set X).exists_isOpen_lt_of_lt _ hu
  obtain ⟨t,ht,hsub⟩ := Metric.isOpen_iff.mp hU z (hz (mem_singleton z))
  let r := min (ε/2) (t/4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hr' : r < ε := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have h3 : 3*r < t := by dsimp [r]; linarith [min_le_right (ε/2) (t/4)]
  have hclosed : closedBall z (3*r) ⊆ U := fun _ hy => hsub (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt h3))
  have upper := eventually_lt_of_limsup_lt ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h
    (isClosed_closedBall (x := z) (ε := 3*r))).trans_lt ((measure_mono hclosed).trans_lt hμU))
  have lower : ∀ᶠ n in atTop, m-ε ≤ (s n : Measure X).real (closedBall z r) := by
    by_cases hmε : 0 < m-ε
    · have hlow : ENNReal.ofReal (m-ε) < (μ : Measure X) {z} := by
        rw [← hm']; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hmε.le |>.mpr (by linarith)
      have hl := eventually_lt_of_lt_liminf (hlow.trans_le ((measure_mono
        (singleton_subset_iff.mpr (mem_ball_self hr))).trans
        (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h (isOpen_ball (x := z) (ε := r)))))
      filter_upwards [hl] with n hn
      have h' := ENNReal.toReal_mono (measure_ne_top _ _) (hn.le.trans (measure_mono ball_subset_closedBall))
      rw [ENNReal.toReal_ofReal hmε.le] at h'
      exact h'
    · exact Eventually.of_forall fun _ => (le_of_not_gt hmε).trans ENNReal.toReal_nonneg
  refine ⟨r,hr,hr',?_⟩
  filter_upwards [lower,upper] with n hn hn'
  have hu' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn'.le
  rw [ENNReal.toReal_ofReal (add_nonneg hm he.le)] at hu'
  exact ⟨hn,hu'⟩

/-- Every weak limit admits a subsequence and shrinking closed disks around z
whose inner and outer masses both converge to the mass of z. This also applies to atoms. -/
theorem shrinking_disk_atom_mass {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : ProbabilityMeasure X} {s : ℕ → ProbabilityMeasure X}
    (h : Tendsto s atTop (𝓝 μ)) (z : X) :
    ∃ (φ : ℕ → ℕ) (r : ℕ → ℝ), StrictMono φ ∧ (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun n => (s (φ n) : Measure X).real (closedBall z (r n))) atTop (𝓝 ((μ : Measure X).real {z})) ∧
      Tendsto (fun n => (s (φ n) : Measure X).real (closedBall z (3*r n))) atTop (𝓝 ((μ : Measure X).real {z})) := by
  let ε (k : ℕ) := 1/((k:ℝ)+1)
  have he (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  choose r hr hs H using fun k => atom_window h z (he k)
  choose N hN using fun k => eventually_atTop.mp (H k)
  let φ : ℕ → ℕ := fun n => n + ∑ i ∈ Finset.range (n+1), N i
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n => by
    dsimp [φ]; rw [Finset.sum_range_succ (n := n+1)]; omega
  have hn (k : ℕ) : N k ≤ φ k := by
    dsimp [φ]; rw [Finset.sum_range_succ]; omega
  have e0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lo : Tendsto (fun k => (μ : Measure X).real {z} - ε k) atTop (𝓝 ((μ : Measure X).real {z})) := by
    simpa using (tendsto_const_nhds (x := (μ : Measure X).real {z})).sub e0
  have hi : Tendsto (fun k => (μ : Measure X).real {z} + ε k) atTop (𝓝 ((μ : Measure X).real {z})) := by
    simpa using (tendsto_const_nhds (x := (μ : Measure X).real {z})).add e0
  have nest (k : ℕ) : (s (φ k) : Measure X).real (closedBall z (r k)) ≤
      (s (φ k) : Measure X).real (closedBall z (3*r k)) :=
    measureReal_mono (closedBall_subset_closedBall (by linarith [hr k]))
  refine ⟨φ,r,hφ,hr,squeeze_zero (fun k => (hr k).le) (fun k => (hs k).le) e0,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun k => (hN k _ (hn k)).1)
      (fun k => (nest k).trans (hN k _ (hn k)).2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
      (fun k => (hN k _ (hn k)).1.trans (nest k)) (fun k => (hN k _ (hn k)).2)

end
end ErdosPinnedDistances
