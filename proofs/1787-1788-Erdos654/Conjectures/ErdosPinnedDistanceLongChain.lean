import Conjectures.ErdosPinnedDistanceRankSplit
import Conjectures.ErdosPinnedDistanceHullProductWeak
import Mathlib.Probability.Independence.InfinitePi

/-! A positive linear expected longest-chain length gives a positive-mass closed chain. -/

namespace ErdosPinnedDistances
open Finset Filter Set MeasureTheory ProbabilityTheory HullSampling
open scoped Topology ENNReal NNReal
noncomputable section
open Classical

private theorem first_sample_eq {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (ω : ℕ → X) (k : ℕ) : empirical (univ : Finset (Fin (k+1))) (by simp) (fun i => ω i) =
      initialEmpirical (fun i v => v i) ω k := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  simp only [initialEmpirical,empirical_integral,card_univ,Fintype.card_fin,card_range]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (ω i))]

private theorem deterministic_chain_limit {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {R : Set (X × X)} (hR : IsClosed R)
    (ρ : ProbabilityMeasure X) (ω : ℕ → X) (d : ℝ) (hd : 0 < d)
    (hω : Tendsto (initialEmpirical (fun i v => v i) ω) atTop (𝓝 ρ))
    (hlong : ∃ᶠ k : ℕ in atTop, d ≤ (chainLength R (fun i : Fin (k+1) => ω i):ℝ)/((k:ℝ)+1)) :
    ∃ S : Set X, IsClosed S ∧ 0 < (ρ : Measure X) S ∧ ∀ x ∈ S, ∀ y ∈ S, (x,y) ∈ R := by
  obtain ⟨φ,hφ,hsel⟩ := exists_seq_forall_of_frequently hlong
  let m k := φ k + 1
  let v (k) (i : Fin (m k)) := ω i
  choose T hlen hT using fun k => selected_chain R (v k)
  have hfrac (k : ℕ) : d ≤ ((T k).card:ℝ)/(m k:ℝ) := by simpa [hlen,m,v] using hsel k
  have mpos (k : ℕ) : 0 < (m k:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hne (k : ℕ) : (T k).Nonempty := by
    by_contra! he
    have hf := hfrac k
    rw [he] at hf
    simp at hf
    linarith
  let C k := (univ : Finset (Fin (m k))) \ T k
  let σ k := empirical (T k) (hne k) (v k)
  let τ k := if hc : (C k).Nonempty then empirical (C k) hc (v k) else σ k
  let w (k : ℕ) : Set.Icc (0:ℝ≥0) 1 := ⟨(T k).card/(m k:ℝ≥0),by
    refine ⟨by positivity,(div_le_one (by exact_mod_cast Nat.succ_pos (φ k))).mpr ?_⟩
    exact Nat.cast_le.mpr (by simpa using Finset.card_le_univ (T k))⟩
  have hw (k : ℕ) : (⟨d,hd.le⟩ : ℝ≥0) ≤ (w k : ℝ≥0) := by exact hfrac k
  have hmix (k : ℕ) : (w k : ℝ≥0) • (σ k).toFiniteMeasure + (1-(w k:ℝ≥0)) • (τ k).toFiniteMeasure =
      (initialEmpirical (fun i v => v i) ω (φ k)).toFiniteMeasure := by
    rw [← first_sample_eq]
    simpa [σ,τ,C,w,v,m] using (split_empirical (univ : Finset (Fin (m k))) (T k)
      (subset_univ _) (hne k) (v k))
  have hm : Tendsto (fun k => (w k : ℝ≥0) • (σ k).toFiniteMeasure + (1-(w k:ℝ≥0)) • (τ k).toFiniteMeasure)
      atTop (𝓝 ρ.toFiniteMeasure) := by
    simp_rw [hmix]
    exact (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).continuous.continuousAt.tendsto.comp (hω.comp hφ)
  have hp (k : ℕ) : ((σ k : Measure X).prod (σ k : Measure X)) Rᶜ = 0 := by
    change ∀ᵐ z ∂((σ k : Measure X).prod (σ k : Measure X)), z ∈ R
    apply (Measure.ae_prod_iff_ae_ae (p := fun z : X × X => z ∈ R) hR.measurableSet).mpr
    apply empirical_ae
    intro i hi
    exact empirical_ae _ _ _ (fun j hj => hT k i hi j hj)
  obtain ⟨S,hS,hsize,hrel⟩ := exists_closed_chain_of_empirical R hR σ τ ρ.toFiniteMeasure
    ⟨d,hd.le⟩ w hw hm hp
  refine ⟨S,hS,lt_of_lt_of_le ?_ hsize,hrel⟩
  exact ENNReal.coe_pos.mpr (show (0:ℝ≥0) < ⟨d,hd.le⟩ from hd)

/-- A positive expected longest-chain proportion along unbounded iid sample sizes
forces a closed chain carrying positive mass of the population distribution. -/
theorem positive_chain_of_iid {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {R : Set (X × X)} (hR : IsClosed R)
    (ρ : ProbabilityMeasure X) {d : ℝ} (hd : 0 < d)
    (h : ∃ᶠ m : ℕ in atTop, d*m ≤ ∫ v, (chainLength R v:ℝ) ∂(sampleLaw m ρ : Measure (Fin m → X))) :
    ∃ S : Set X, IsClosed S ∧ 0 < (ρ : Measure X) S ∧ ∀ x ∈ S, ∀ y ∈ S, (x,y) ∈ R := by
  let P := Measure.infinitePi (fun _ : ℕ => (ρ : Measure X))
  let ev (i : ℕ) (ω : ℕ → X) := ω i
  have law (i : ℕ) : HasLaw (ev i) (ρ : Measure X) P := (measurePreserving_eval_infinitePi (fun _ : ℕ => (ρ : Measure X)) i).hasLaw
  have ind : iIndepFun ev P := iIndepFun_infinitePi (X := fun (_ : ℕ) (x : X) => x) (fun _ => measurable_id)
  have hw := ae_initialEmpirical_tendsto ρ P ev law (fun _ _ hne => ind.indepFun hne)
  let sample (m : ℕ) (ω : ℕ → X) (j : Fin m) := ev j ω
  have sm (m : ℕ) : Measurable (sample m) := measurable_pi_iff.mpr (fun j => measurable_pi_apply (j:ℕ))
  have joint (m : ℕ) : HasLaw (sample m) (sampleLaw m ρ : Measure (Fin m → X)) P := by
    constructor
    · exact (sm m).aemeasurable
    · have he := (ind.precomp (Fin.val_injective (n := m))).map_fun_eq_pi_map
          (fun j : Fin m => (law (j:ℕ)).aemeasurable)
      change P.map (sample m) = Measure.pi _
      exact he.trans (congrArg Measure.pi (funext fun j => (law (j:ℕ)).map_eq))
  have meas (m : ℕ) : Measurable (fun v : Fin m → X => (chainLength R v:ℝ)) := by
    simp_rw [chainLength_layer R]
    exact Finset.measurable_fun_sum _ fun k _ => measurable_const.indicator (isClosed_chainLength_ge hR _ _).measurableSet
  let f (n : ℕ) (ω : ℕ → X) := (chainLength R (sample (n+1) ω):ℝ)/((n:ℝ)+1)
  have hf (n : ℕ) : Measurable (f n) := ((meas _).comp (sm _)).div_const _
  have hb (n : ℕ) (ω : ℕ → X) : f n ω ∈ Set.Icc 0 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), (div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast chainLength_le R (sample (n+1) ω)
  have he (n : ℕ) : ∫ ω, f n ω ∂P =
      (∫ v, (chainLength R v:ℝ) ∂(sampleLaw (n+1) ρ : Measure (Fin (n+1) → X)))/((n:ℝ)+1) := by
    dsimp only [f]; rw [integral_div]; exact congrArg (fun a : ℝ => a/((n:ℝ)+1))
      ((joint (n+1)).integral_comp (meas _).aestronglyMeasurable)
  have hm : ∃ᶠ n in atTop, d ≤ ∫ ω, f n ω ∂P := by
    rw [frequently_atTop] at h ⊢
    intro k
    obtain ⟨m,hm,hm'⟩ := h (k+1)
    cases m with
    | zero => omega
    | succ n =>
      refine ⟨n,by omega,?_⟩
      rw [he,le_div_iff₀ (by positivity)]
      simpa using hm'
  obtain ⟨ω,hω,hlong⟩ := exists_frequently_large_sample P hd f hf hb hm hw
  exact deterministic_chain_limit hR ρ ω _ (half_pos hd) hω hlong

end
end ErdosPinnedDistances
