import Conjectures.ErdosPinnedDistanceIncidenceRichLines
import Conjectures.ErdosPinnedDistanceWeakEmpirical
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Low-richness base sides cannot converge to coincident nonatomic labels. The finite
marked measure counts ordered good quadruples with a specified base pair, divided by
`|P|²`, and allows arbitrary position maps into the limit space. -/

namespace ErdosPinnedDistances
open Finset MeasureTheory Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction
noncomputable section
open Classical

private def lowAxisWeight (P : Finset Plane) (K : ℕ) (a b : Plane) :=
  if lineOccupancy P (baseAxis (a,b)) ≤ K then ∑ x ∈ P, completions P x a b else 0

private theorem lowAxisWeight_le (P : Finset Plane) (K : ℕ) (a b : Plane) : lowAxisWeight P K a b ≤ K := by
  unfold lowAxisWeight; split
  · rename_i h; exact (base_pair_completions_le_axis P P a b).trans h
  · exact Nat.zero_le _

/-- The finite distribution of a specified low-richness base pair among good circles,
scaled by the number of all ordered site pairs. -/
def lowAxisMarginal {X : Type*} [MeasurableSpace X] (P : Finset Plane) (K : ℕ) (g : Plane → X) :
    FiniteMeasure (X × X) :=
  ⟨((P.card:ℝ≥0)^2)⁻¹ • ∑ a ∈ P, ∑ b ∈ P, (lowAxisWeight P K a b:ℝ≥0) • Measure.dirac (g a,g b),inferInstance⟩

theorem lowAxis_test_domination {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X]
    (P : Finset Plane) (hP : P.Nonempty) (K : ℕ) (g : Plane → X) (f : X × X →ᵇ ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∫ z, f z ∂(lowAxisMarginal P K g : Measure (X × X)) ≤
      K*∫ z, f z ∂((empirical P hP g : Measure X).prod (empirical P hP g : Measure X)) := by
  rw [empirical_prod_integral]
  change (∫ z, f z ∂(((P.card:ℝ≥0)^2)⁻¹ • ∑ a ∈ P, ∑ b ∈ P, (lowAxisWeight P K a b:ℝ≥0) • Measure.dirac (g a,g b))) ≤ _
  rw [integral_smul_nnreal_measure,integral_finsetSum_measure (fun _ _ => f.integrable _)]
  simp_rw [integral_finsetSum_measure (fun _ _ => f.integrable _),integral_smul_nnreal_measure,integral_dirac]
  simp only [NNReal.smul_def,smul_eq_mul,NNReal.coe_inv,NNReal.coe_pow,NNReal.coe_natCast]
  rw [div_eq_mul_inv,mul_left_comm]
  calc
    _ ≤ ((P.card:ℝ)^2)⁻¹ * ∑ a ∈ P, ∑ b ∈ P, ((K:ℝ)*f (g a,g b)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (by exact_mod_cast lowAxisWeight_le P K a b) (hf _)
    _ = _ := by simp_rw [← mul_sum]; ring

/-- The product site law gives zero mass to the diagonal over a closed set which
contains none of its point masses. -/
theorem nonatomic_diagonal_null {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [SecondCountableTopology X] [T2Space X] (μ : ProbabilityMeasure X)
    {H : Set X} (hH : IsClosed H) (hAtom : ∀ x ∈ H, (μ:Measure X) {x} = 0) :
    ((μ:Measure X).prod (μ:Measure X)) {z : X × X | z.1 ∈ H ∧ z.1=z.2} = 0 := by
  have hF : IsClosed {z : X × X | z.1 ∈ H ∧ z.1=z.2} := (hH.preimage continuous_fst).inter (isClosed_eq continuous_fst continuous_snd)
  rw [Measure.prod_apply hF.measurableSet]; apply lintegral_eq_zero_of_ae_eq_zero
  apply ae_of_all; intro x
  change (μ:Measure X) (Prod.mk x ⁻¹' {z : X × X | z.1 ∈ H ∧ z.1=z.2}) = 0
  by_cases hx : x ∈ H
  · have hset : Prod.mk x ⁻¹' {z : X × X | z.1 ∈ H ∧ z.1=z.2} = {x} := by ext y; simp [hx,eq_comm]
    rw [hset]; exact hAtom x hx
  · have hset : Prod.mk x ⁻¹' {z : X × X | z.1 ∈ H ∧ z.1=z.2} = ∅ := by ext y; simp [hx]
    simp [hset]

/-- For any weakly convergent subsequence of the concrete empirical site and marked
base-pair measures, a bounded-richness marked pair cannot coincide on `H`. -/
theorem low_axis_limit_diagonal_null {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]
    (P : ℕ → Finset Plane) (hP : ∀ n, (P n).Nonempty) (g : ℕ → Plane → X) (K : ℕ)
    {μ : ProbabilityMeasure X} {ν : FiniteMeasure (X × X)}
    (hμ : Tendsto (fun n => empirical (P n) (hP n) (g n)) atTop (𝓝 μ))
    (hν : Tendsto (fun n => lowAxisMarginal (P n) K (g n)) atTop (𝓝 ν))
    {H : Set X} (hH : IsClosed H) (hAtom : ∀ x ∈ H, (μ:Measure X) {x} = 0) :
    (ν:Measure (X × X)) {z : X × X | z.1 ∈ H ∧ z.1=z.2} = 0 := by
  let F := {z : X × X | z.1 ∈ H ∧ z.1=z.2}
  let prodMeasure := (μ:Measure X).prod (μ:Measure X)
  have hF : IsClosed F := (hH.preimage continuous_fst).inter (isClosed_eq continuous_fst continuous_snd)
  have htest (f : X × X →ᵇ ℝ) (hf : ∀ z, 0 ≤ f z) : (∫ z, f z ∂ν) ≤ K*∫ z, f z ∂prodMeasure := by
    have hprod := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hμ.prodMk_nhds hμ)
    have hInt := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprod f
    exact le_of_tendsto_of_tendsto' (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hν f)
      (tendsto_const_nhds.mul hInt) (fun n => lowAxis_test_domination (P n) (hP n) K (g n) f hf)
  let δ (n : ℕ) : ℝ := 1/(n+1)
  have hδ (n) : 0 < δ n := by dsimp [δ]; positivity
  let f (n : ℕ) : X × X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => ((thickenedIndicator (hδ n) F z:ℝ≥0):ℝ),NNReal.continuous_coe.comp (thickenedIndicator (hδ n) F).continuous⟩
  have lim (m : Measure (X × X)) [IsFiniteMeasure m] :
      Tendsto (fun n => ∫ z, f n z ∂m) atTop (𝓝 (m.real F)) :=
    tendsto_integral_thickenedIndicator_of_isClosed m hF hδ tendsto_one_div_add_atTop_nhds_zero_nat
  have hh : (ν:Measure _).real F ≤ K*prodMeasure.real F :=
    le_of_tendsto_of_tendsto' (lim _) (tendsto_const_nhds.mul (lim _)) (fun n => htest (f n) (fun _ => NNReal.coe_nonneg _))
  have hz : prodMeasure F = 0 := nonatomic_diagonal_null μ hH hAtom
  have hzR : prodMeasure.real F = 0 := by simp [Measure.real_def,hz]
  rw [hzR,mul_zero] at hh
  exact (measureReal_eq_zero_iff (by finiteness : (ν:Measure (X × X)) F ≠ ⊤)).mp (le_antisymm hh (measureReal_nonneg))

/-- Jointly extract the site law and the low-richness submeasure, including the
nonatomic diagonal exclusion on the extracted sequence. -/
theorem extract_low_axis_marginal {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X]
    (P : ℕ → Finset Plane) (hP : ∀ n, (P n).Nonempty) (g : ℕ → Plane → X) (K : ℕ) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X) (ν : FiniteMeasure (X × X)), StrictMono φ ∧
      Tendsto (fun n => empirical (P (φ n)) (hP (φ n)) (g (φ n))) atTop (𝓝 μ) ∧
      Tendsto (fun n => lowAxisMarginal (P (φ n)) K (g (φ n))) atTop (𝓝 ν) ∧
      ∀ H : Set X, IsClosed H → (∀ x ∈ H, (μ:Measure X) {x} = 0) →
      (ν:Measure (X × X)) {z : X × X | z.1 ∈ H ∧ z.1=z.2} = 0 := by
  let Q n := lowAxisMarginal (P n) K (g n)
  let U n := empirical (P n) (hP n) (g n)
  have : Nonempty (X × X) := ⟨(g 0 0,g 0 0)⟩
  have hmass (n : ℕ) : (Q n).mass ≤ (K:ℝ≥0) := by
    have hh := lowAxis_test_domination (P n) (hP n) K (g n) (BoundedContinuousFunction.const (X × X) 1) (by simp)
    simp only [BoundedContinuousFunction.const_apply,integral_const,smul_eq_mul,mul_one] at hh
    change ((Q n):Measure (X × X)).real Set.univ ≤ _ at hh
    rw [Measure.real_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal] at hh
    simp [Measure.real_def] at hh
    exact_mod_cast hh
  let T := ↥(Set.Icc (0:ℝ≥0) (K:ℝ≥0))
  let m (n : ℕ) : T := ⟨(Q n).mass,bot_le,hmass n⟩
  obtain ⟨⟨μ,π,v⟩,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq (fun n => (U n,(Q n).normalize,m n))
  have hμ : Tendsto (fun n => U (φ n)) atTop (𝓝 μ) := continuous_fst.continuousAt.tendsto.comp hlim
  have hπ : Tendsto (fun n => (Q (φ n)).normalize) atTop (𝓝 π) := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hv : Tendsto (fun n => (Q (φ n)).mass) atTop (𝓝 (v:ℝ≥0)) :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hlim
  let ν := (v:ℝ≥0) • π.toFiniteMeasure
  have hν : Tendsto (fun n => Q (φ n)) atTop (𝓝 ν) := by
    have H := hv.smul (ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp hπ)
    simpa only [Function.comp_apply,← FiniteMeasure.self_eq_mass_smul_normalize] using H
  refine ⟨φ,μ,ν,hφ,hμ,hν,?_⟩
  intro H hH hAtom
  exact low_axis_limit_diagonal_null (fun n => P (φ n)) (fun n => hP (φ n)) (fun n => g (φ n)) K hμ hν hH hAtom

end
end ErdosPinnedDistances
