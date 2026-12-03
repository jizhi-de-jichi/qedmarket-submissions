import Conjectures.ErdosPinnedDistanceHullProduct
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Upper semicontinuity of the expected largest chain in a fixed sample. -/

namespace ErdosPinnedDistances.HullSampling
open Finset MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
open Classical

def chainLength {X : Type*} (R : Set (X × X)) {m : ℕ} (v : Fin m → X) : ℕ :=
  (univ.powerset.filter fun T : Finset (Fin m) =>
    ∀ j ∈ T, ∀ k ∈ T, (v j,v k) ∈ R).sup card

theorem selected_chain {X : Type*} (R : Set (X × X)) {m : ℕ} (v : Fin m → X) :
    ∃ T : Finset (Fin m), T.card = chainLength R v ∧ ∀ j ∈ T, ∀ k ∈ T, (v j,v k) ∈ R := by
  let C := univ.powerset.filter fun T : Finset (Fin m) => ∀ j ∈ T, ∀ k ∈ T, (v j,v k) ∈ R
  have h : C.Nonempty := ⟨∅,by simp [C]⟩
  obtain ⟨T,hT,he⟩ := exists_mem_eq_sup' h card
  exact ⟨T,he.symm.trans (sup'_eq_sup h _),(mem_filter.mp hT).2⟩

theorem chainLength_le {X : Type*} (R : Set (X × X)) {m : ℕ} (v : Fin m → X) :
    chainLength R v ≤ m := by
  obtain ⟨T,hT,_⟩ := selected_chain R v
  rw [← hT]
  simpa using T.card_le_univ

theorem isClosed_chainLength_ge {X : Type*} [TopologicalSpace X] {R : Set (X × X)}
    (hR : IsClosed R) (m k : ℕ) : IsClosed {v : Fin m → X | k ≤ chainLength R v} := by
  let C := (univ : Finset (Finset (Fin m))).filter (k ≤ ·.card)
  have he : {v : Fin m → X | k ≤ chainLength R v} = ⋃ T ∈ C,
      ⋂ j ∈ T, ⋂ b ∈ T, (fun v : Fin m → X => (v j,v b)) ⁻¹' R := by
    ext v
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter,Set.mem_preimage]
    constructor
    · intro h
      obtain ⟨T,hT,hchain⟩ := selected_chain R v
      exact ⟨T,mem_filter.mpr ⟨mem_univ _,hT ▸ h⟩,hchain⟩
    · rintro ⟨T,hT,hchain⟩
      apply (mem_filter.mp hT).2.trans
      exact Finset.le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hchain⟩)
  rw [he]
  exact isClosed_biUnion_finset fun T _ => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_iInter fun b => isClosed_iInter fun _ =>
      hR.preimage ((continuous_apply j).prodMk (continuous_apply b))

theorem chainLength_layer {X : Type*} (R : Set (X × X)) {m : ℕ} (v : Fin m → X) :
    (chainLength R v : ℝ) = ∑ k ∈ range m,
      ({w : Fin m → X | k+1 ≤ chainLength R w} : Set _).indicator 1 v := by
  let l := chainLength R v
  have hle : l ≤ m := chainLength_le R v
  have he : (range m).filter (fun k => k+1 ≤ l) = range l := by ext k; simp; omega
  simp only [Set.indicator_apply,Set.mem_ofPred_eq,Pi.one_apply]
  change (l : ℝ) = ∑ k ∈ range m, if k+1 ≤ l then 1 else 0
  rw [← sum_filter,he]
  simp

theorem integral_chainLength {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] {R : Set (X × X)} (hR : IsClosed R) (m : ℕ)
    (μ : Measure (Fin m → X)) [IsFiniteMeasure μ] :
    (∫ v, (chainLength R v : ℝ) ∂μ) = ∑ k ∈ range m, μ.real {v | k+1 ≤ chainLength R v} := by
  simp_rw [chainLength_layer R]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun k _ => integral_indicator_one (isClosed_chainLength_ge hR m (k+1)).measurableSet
  · exact fun k _ => (integrable_const (1:ℝ)).indicator (isClosed_chainLength_ge hR m (k+1)).measurableSet

theorem closed_expected_chain_limit {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {R : Set (X × X)} (hR : IsClosed R) {m : ℕ}
    {μ : ProbabilityMeasure (Fin m → X)} {μs : ℕ → ProbabilityMeasure (Fin m → X)}
    (hw : Tendsto μs atTop (𝓝 μ)) {c : ℝ}
    (hc : ∃ᶠ n in atTop, c ≤ ∫ v, (chainLength R v : ℝ) ∂(μs n : Measure (Fin m → X))) :
    c ≤ ∫ v, (chainLength R v : ℝ) ∂(μ : Measure (Fin m → X)) := by
  simp_rw [integral_chainLength hR] at hc ⊢
  apply le_of_forall_pos_le_add
  intro ε hε
  let e := ε/(m+1)
  have he : 0 < e := by dsimp [e]; positivity
  have step (k : ℕ) : ∀ᶠ n in atTop,
      (μs n : Measure (Fin m → X)).real {v | k+1 ≤ chainLength R v} ≤
        (μ : Measure (Fin m → X)).real {v | k+1 ≤ chainLength R v} + e := by
    let B := {v : Fin m → X | k+1 ≤ chainLength R v}
    have Hu := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw (isClosed_chainLength_ge hR m (k+1))
    have H := Hu.trans_lt (ENNReal.lt_add_right (measure_ne_top (μ : Measure (Fin m → X)) B) (ENNReal.ofReal_pos.mpr he).ne')
    filter_upwards [Filter.eventually_lt_of_limsup_lt H] with n hn
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩) hn.le
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal he.le] at h
  obtain ⟨n,hl,hu⟩ := (hc.and_eventually ((range m).eventually_all.mpr fun k _ => step k)).exists
  refine hl.trans ((sum_le_sum hu).trans ?_)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  apply add_le_add_right
  dsimp [e]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < m+1)]
  nlinarith

end
end ErdosPinnedDistances.HullSampling
