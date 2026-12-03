import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic

/-! A linearly ordered, uniform rank splits its interval at the masses of spatial fibers. -/

namespace ErdosPinnedDistances.HullSampling
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section

/-- Lebesgue probability on the interval beginning at `a` with positive length `p`. -/
def uniformRankInterval (a p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/p) • volume.restrict (Icc a (a+p))

private theorem rankInterval_cdf (a : ℝ) {p u : ℝ} (hp : 0 < p) (hu : u ∈ Icc a (a+p)) :
    (uniformRankInterval a p).real (Iic u) = (u-a)/p ∧
    (uniformRankInterval a p).real (Iio u) = (u-a)/p := by
  have hc : Iic u ∩ Icc a (a+p) = Icc a u := by ext x; simp; grind
  have ho : Iio u ∩ Icc a (a+p) = Ico a u := by ext x; simp; grind
  simp only [uniformRankInterval,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/p),measureReal_restrict_apply measurableSet_Iic,
    measureReal_restrict_apply measurableSet_Iio,hc,ho,Real.volume_real_Icc_of_le hu.1]
  have H : volume.real (Ico a u) = u-a := by
    simp [measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hu.1)]
  rw [H]
  constructor <;> ring

private theorem rankInterval_ae (a p : ℝ) : Icc a (a+p) ∈ ae (uniformRankInterval a p) := by
  rw [mem_ae_iff,uniformRankInterval]
  simp [Measure.restrict_apply measurableSet_Icc.compl]

theorem rankInterval_fiber {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U V : Ω → ℝ} (hU : Measurable U) (hV : Measurable V) {a p : ℝ} (hp : 0 < p)
    (hu : μ.map U = uniformRankInterval a p)
    (hord : ∀ᵐ q ∂μ.prod μ, (V q.1 < V q.2 → U q.1 ≤ U q.2) ∧ (V q.2 < V q.1 → U q.2 ≤ U q.1))
    (t : ℝ) {E : Set Ω} (hE : E =ᵐ[μ] {x | V x = t}) :
    let b := a + p*μ.real {x | V x < t}
    let q := p*μ.real E
    Icc b (b+q) ⊆ Icc a (a+p) ∧
      (μ.restrict E).map U = ENNReal.ofReal (1/p) • volume.restrict (Icc b (b+q)) := by
  let L := {x | V x < t}
  let F := {x | V x = t}
  let K := {x | V x ≤ t}
  let b := a + p*μ.real L
  let q := p*μ.real E
  let J := Icc b (b+q)
  have hF : MeasurableSet F := measurableSet_eq_fun hV measurable_const
  have hmass : μ.real K = μ.real L + μ.real E := by
    have hk : K = L ∪ F := by ext x; simp [L,F,K,le_iff_lt_or_eq]
    have hd : Disjoint L F := Set.disjoint_left.mpr (fun x hx hy => (ne_of_lt hx) hy)
    rw [hk,measureReal_union hd hF,measureReal_congr hE]
  have hbound : μ.real K ≤ 1 := (measureReal_mono (Set.subset_univ K)).trans_eq (by simp)
  have hL : 0 ≤ μ.real L := measureReal_nonneg
  have hq : 0 ≤ q := mul_nonneg hp.le measureReal_nonneg
  have hsub : J ⊆ Icc a (a+p) := by
    apply Icc_subset_Icc
    · dsimp [b]; linarith [mul_nonneg hp.le hL]
    · dsimp [b,q]; nlinarith [mul_nonneg hp.le (sub_nonneg.mpr (hmass ▸ hbound))]
  have hsupport : ∀ᵐ x ∂μ, U x ∈ Icc a (a+p) := by
    apply (mem_ae_map_iff hU.aemeasurable measurableSet_Icc).mp
    rw [hu]
    exact rankInterval_ae _ _
  have hinc : E ≤ᵐ[μ] U ⁻¹' J := by
    filter_upwards [Measure.ae_ae_of_ae_prod hord,hsupport,hE] with x hx hxr hxE
    intro xE
    have hxt : V x = t := Eq.mp hxE xE
    have hlow : μ.real L ≤ μ.real (U ⁻¹' Iic (U x)) := by
      apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
      filter_upwards [hx] with y hy hyl
      exact hy.2 (hxt ▸ hyl)
    have hhigh : μ.real (U ⁻¹' Iio (U x)) ≤ μ.real K := by
      apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
      filter_upwards [hx] with y hy hyr
      change V y ≤ t
      by_contra! HH
      exact (not_lt_of_ge (hy.1 (hxt ▸ HH))) hyr
    rw [← map_measureReal_apply hU measurableSet_Iic,hu,(rankInterval_cdf a hp hxr).1] at hlow
    rw [← map_measureReal_apply hU measurableSet_Iio,hu,(rankInterval_cdf a hp hxr).2,hmass] at hhigh
    change b ≤ U x ∧ U x ≤ b+q
    dsimp [b,q]
    constructor
    · linarith [(le_div_iff₀ hp).mp hlow]
    · nlinarith [(div_le_iff₀ hp).mp hhigh]
  have hslice : (μ.map U).restrict J = ENNReal.ofReal (1/p) • volume.restrict J := by
    rw [hu,uniformRankInterval,Measure.restrict_smul,Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr hsub]
  have hmeq : μ (U ⁻¹' J) = μ E := by
    apply (measureReal_eq_measureReal_iff (μ := μ) (ν := μ)).mp
    rw [← map_measureReal_apply hU measurableSet_Icc]
    have H := congrArg (fun ν : Measure ℝ => ν.real Set.univ) hslice
    simp only [measureReal_restrict_apply_univ,measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/p)] at H
    rw [H,Real.volume_real_Icc_of_le (by linarith : b ≤ b+q)]
    dsimp [q]
    field_simp
    ring
  have hrestrict : μ.restrict E = μ.restrict (U ⁻¹' J) := by
    apply Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono_ae hinc)
    simpa using hmeq.symm
  refine ⟨hsub,?_⟩
  change (μ.restrict E).map U = ENNReal.ofReal (1/p) • volume.restrict J
  rw [hrestrict,← Measure.restrict_map hU measurableSet_Icc]
  exact hslice

/-- Under conditioning on a positive-mass fiber, the complete rank marginal is again
uniform. The child's interval length is its conditional mass times the parent length. -/
theorem uniform_rank_on_atom {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U V : Ω → ℝ} (hU : Measurable U) (hV : Measurable V) {a p : ℝ} (hp : 0 < p)
    (hu : μ.map U = uniformRankInterval a p)
    (hord : ∀ᵐ q ∂μ.prod μ, (V q.1 < V q.2 → U q.1 ≤ U q.2) ∧ (V q.2 < V q.1 → U q.2 ≤ U q.1))
    (t : ℝ) {E : Set Ω} (hE : E =ᵐ[μ] {x | V x = t}) (hm : 0 < μ.real E) :
    let b := a + p*μ.real {x | V x < t}
    let q := p*μ.real E
    Icc b (b+q) ⊆ Icc a (a+p) ∧ (ProbabilityTheory.cond μ E).map U = uniformRankInterval b q := by
  obtain ⟨hsub,he⟩ := rankInterval_fiber μ hU hV hp hu hord t hE
  refine ⟨hsub,?_⟩
  have hi : (μ E)⁻¹ = ENNReal.ofReal (μ.real E)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hm,ofReal_measureReal]
  rw [ProbabilityTheory.cond,Measure.map_smul,he,smul_smul,hi,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),uniformRankInterval]
  congr 2
  ring

/-- Both ranks at a child spatial atom inherit nested uniform intervals. The formula
applies whenever each parent's projected fiber has zero extra mass outside the atom. -/
theorem uniform_rank_box_on_atom {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U V : Fin 2 → Ω → ℝ) (hU : ∀ i, Measurable (U i)) (hV : ∀ i, Measurable (V i))
    (a : Fin 2 → ℝ) {p : ℝ} (hp : 0 < p) (hu : ∀ i, μ.map (U i) = uniformRankInterval (a i) p)
    (hord : ∀ i, ∀ᵐ q ∂μ.prod μ, (V i q.1 < V i q.2 → U i q.1 ≤ U i q.2) ∧
      (V i q.2 < V i q.1 → U i q.2 ≤ U i q.1))
    (t : Fin 2 → ℝ) {E : Set Ω} (hE : ∀ i, E =ᵐ[μ] {x | V i x = t i}) (hm : 0 < μ.real E) :
    ∃ b : Fin 2 → ℝ, ∀ i, Icc (b i) (b i+p*μ.real E) ⊆ Icc (a i) (a i+p) ∧
      (ProbabilityTheory.cond μ E).map (U i) = uniformRankInterval (b i) (p*μ.real E) :=
  ⟨fun i => a i + p*μ.real {x | V i x < t i},fun i =>
    uniform_rank_on_atom μ (hU i) (hV i) hp (hu i) (hord i) (t i) (hE i) hm⟩

end
end ErdosPinnedDistances.HullSampling
