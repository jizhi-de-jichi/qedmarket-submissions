import Conjectures.ErdosPinnedDistanceNormalizeNode
import Conjectures.ErdosPinnedDistanceHullRootRanks
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Tight rescaling of a near-extremal node with inherited compact ranks. -/

namespace ErdosPinnedDistances
open Finset Filter MeasureTheory Metric Set HullSampling
open scoped Topology ENNReal
noncomputable section
open Classical

private theorem node_tail_error {P : ℕ → Finset Plane} (h : NearExtremal P) :
    Tendsto (fun n => 2*(10^15*((P n).card:ℝ)^(-(1/9):ℝ) +
        2*(((P n).card:ℝ)+exceptionalPairs (P n))/((P n).card:ℝ)^2)) atTop (𝓝 0) := by
  have grow : Tendsto (fun n => ((P n).card:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.growth
  have power := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/9)).comp grow
  have inv := tendsto_inv_atTop_zero.comp grow
  have hsum := (((power.const_mul (10^15:ℝ)).add ((inv.add h.exceptional).const_mul (2:ℝ))).const_mul (2:ℝ))
  simp only [add_zero,mul_zero] at hsum
  apply hsum.congr'
  filter_upwards [h.growth.eventually_ge_atTop 1] with n hn
  have hp : ((P n).card:ℝ)≠0 := (Nat.cast_pos.mpr hn).ne'
  dsimp only [Function.comp_apply]
  field_simp

private theorem empirical_real_apply {I X : Type*} [MeasurableSpace X] (P : Finset I) (hne : P.Nonempty)
    (g : I → X) {B : Set X} (hm : MeasurableSet B) :
    (empirical P hne g : Measure X).real B = ((P.filter (fun x => g x ∈ B)).card:ℝ)/P.card := by
  rw [Measure.real,empirical_apply _ _ _ _ hm,ENNReal.toReal_div]
  simp

private theorem tight_empirical_of_eventual {I X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : ℕ → Finset I) (hne : ∀ n, (P n).Nonempty) (g : ℕ → I → X)
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ᶠ n in atTop,
      (empirical (P n) (hne n) (g n) : Measure X).real Kᶜ ≤ ε) :
    IsTightMeasureSet {((m : ProbabilityMeasure X):Measure X) | m ∈ range (fun n => empirical (P n) (hne n) (g n))} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases ht : ε=⊤
  · exact ⟨∅,isCompact_empty,fun _ _ => ht ▸ le_top⟩
  have pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' ht
  obtain ⟨K,hK,hlim⟩ := h ε.toReal pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlim
  let early := (Finset.range N).biUnion fun n => (P n).image (g n)
  let C := K ∪ (early:Set X)
  have cc : IsCompact C := hK.union early.finite_toSet.isCompact
  refine ⟨C,cc,?_⟩
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  by_cases hn : N ≤ n
  · apply (measure_mono (compl_subset_compl.mpr (subset_union_left (t := (early:Set X))))).trans
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ht).mp (hN n hn)
  · have all : ∀ᵐ x ∂(empirical (P n) (hne n) (g n):Measure X), x ∈ C := by
      apply empirical_ae; intro x hx
      exact Or.inr (mem_biUnion.mpr ⟨n,mem_range.mpr (lt_of_not_ge hn),mem_image_of_mem _ hx⟩)
    exact (ae_iff.mp all).le.trans (bot_le)

private theorem augmented_node_tight {P : ℕ → Finset Plane} (near : NearExtremal P)
    (hne : ∀ n, (P n).Nonempty) (o : ℕ → Plane) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n)
    (core : ∀ n, (((P n).filter (fun x => d n < dist x (o n))).card:ℝ)/(P n).card ≤ (1/(10:ℝ)^16)^3)
    (rank : ℕ → Plane → RankSquare) :
    IsTightMeasureSet {((m : ProbabilityMeasure (Plane × RankSquare)):Measure (Plane × RankSquare)) |
      m ∈ range (fun n => empirical (P n) (hne n) (fun x => (normalizeSite (o n) (d n) x,rank n x)))} := by
  let g n (x : Plane) := (normalizeSite (o n) (d n) x,rank n x)
  apply tight_empirical_of_eventual P hne g
  intro ε hε
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)
  obtain ⟨j,hj⟩ := (hp.eventually_lt_const (show 0 < ε/2 by positivity)).exists
  let R : ℝ := 1+2*(j:ℝ)
  let K := closedBall (0:Plane) R ×ˢ (univ:Set RankSquare)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_univ
  refine ⟨K,hK,?_⟩
  filter_upwards [(node_tail_error near).eventually_lt_const (show 0 < ε/2 by positivity)] with n herr
  have H := normalized_disk_tail (P n) (near.noFour n) (o n) (hd n).le (hne n).card_pos (core n) j
  rw [empirical_real_apply (P n) (hne n) (g n) hK.isClosed.measurableSet.compl]
  have eq x : g n x ∈ Kᶜ ↔ R*d n < dist x (o n) := by
    change ¬(dist (normalizeSite (o n) (d n) x) 0 ≤ R ∧ rank n x ∈ (univ:Set RankSquare)) ↔ _
    simp only [Set.mem_univ,and_true,not_le,dist_normalizeSite _ (hd n),smul_zero,zero_add]
    exact lt_div_iff₀ (hd n)
  apply le_trans _ (H.trans (by linarith only [hj,herr]))
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx
  obtain ⟨hx,hmem⟩ := hx
  exact Finset.mem_filter.mpr ⟨hx,(eq x).mp hmem⟩


/-- Simultaneous spatial and rank compactness for each node. The planar marginal is
a probability measure and every singleton has mass bounded by the same constant. -/
theorem normalize_node_compact {P : ℕ → Finset Plane} (near : NearExtremal P)
    (hcard : ∀ n, 2 ≤ (P n).card) (hne : ∀ n, (P n).Nonempty)
    (rank : ℕ → Plane → RankSquare) (ρ : ProbabilityMeasure RankSquare)
    (hrank : Tendsto (fun n => empirical (P n) (hne n) (rank n)) atTop (𝓝 ρ)) :
    ∃ (o : ℕ → Plane) (d : ℕ → ℝ) (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Plane × RankSquare)),
      (∀ n, 0 < d n) ∧ StrictMono φ ∧
      Tendsto (fun k => empirical (P (φ k)) (hne (φ k)) (fun x => (normalizeSite (o (φ k)) (d (φ k)) x,rank (φ k) x))) atTop (𝓝 μ) ∧
      μ.map measurable_snd.aemeasurable = ρ ∧ ∀ z : Plane, (μ.map measurable_fst.aemeasurable:Measure Plane).real {z} ≤ nodeCap := by
  choose o d hd core cap using fun n => choose_node_scale (P n) (hcard n)
  let A := Plane × RankSquare
  let g n (x : Plane) := (normalizeSite (o n) (d n) x,rank n x)
  let U n := empirical (P n) (hne n) (g n)
  have tight := augmented_node_tight near hne o d hd core rank
  have compact : IsCompact (closure (range U)) := isCompact_closure_of_isTightMeasureSet tight
  obtain ⟨μ,_,φ,hφ,hw⟩ := compact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have ranklim := (ProbabilityMeasure.continuous_map (continuous_snd (X := Plane) (Y := RankSquare))).continuousAt.tendsto.comp hw
  have ranklim' : Tendsto (fun k => empirical (P (φ k)) (hne (φ k)) (rank (φ k))) atTop (𝓝 (μ.map measurable_snd.aemeasurable)) := by
    apply ranklim.congr
    intro k
    exact empirical_map_eq (P (φ k)) (hne (φ k)) (g (φ k)) measurable_snd
  refine ⟨o,d,φ,μ,hd,hφ,hw,tendsto_nhds_unique ranklim' (hrank.comp hφ.tendsto_atTop),?_⟩
  intro z
  let B : Set A := Prod.fst ⁻¹' ball z (1/2)
  have hB : IsOpen B := isOpen_ball.preimage continuous_fst
  have all (k) : ((U (φ k)):Measure A) B ≤ ENNReal.ofReal nodeCap := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal nodeCap_mem.1.le]
    change (U (φ k):Measure A).real B ≤ _
    rw [show U (φ k) = empirical (P (φ k)) (hne (φ k)) (g (φ k)) from rfl,empirical_real_apply _ _ _ hB.measurableSet]
    exact cap (φ k) z
  have lim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw hB
  have hle : (μ:Measure A) B ≤ ENNReal.ofReal nodeCap := by
    refine lim.trans (liminf_le_of_le (by isBoundedDefault) ?_)
    intro t ht; obtain ⟨n,hn⟩ := ht.exists; exact hn.trans (all n)
  have rect : (μ.map measurable_fst.aemeasurable:Measure Plane) {z} ≤ (μ:Measure A) B := by
    change ((μ:Measure A).map Prod.fst) {z} ≤ _
    rw [Measure.map_apply measurable_fst (measurableSet_singleton z)]
    exact measure_mono (preimage_mono (singleton_subset_iff.mpr (mem_ball_self (by norm_num))))
  simpa only [Measure.real,ENNReal.toReal_ofReal nodeCap_mem.1.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (rect.trans hle)

end
end ErdosPinnedDistances
