import Conjectures.ErdosPinnedDistanceLimit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Algebra

/-! The projection calculation for an isotropic continuous lift of the limiting site law. -/

namespace ErdosPinnedDistances
open MeasureTheory Finset
open scoped RealInnerProductSpace
noncomputable section

private theorem integrable_on_compact_range {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → X} (hY : Measurable Y)
    {K : Set X} (hK : IsCompact K) (hk : ∀ᵐ ω ∂μ, Y ω ∈ K) (f : C(X,ℝ)) :
    Integrable (fun ω => f (Y ω)) μ := by
  obtain ⟨M,hM⟩ := (hK.image (continuous_norm.comp f.continuous)).bddAbove
  apply Integrable.of_bound ((f.continuous.measurable.comp hY).aestronglyMeasurable) M
  exact hk.mono fun ω hω => hM ⟨_,hω,rfl⟩

private def expectation {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Y : Ω → X) (hY : Measurable Y)
    {K : Set X} (hK : IsCompact K) (hk : ∀ᵐ ω ∂μ, Y ω ∈ K) : C(X,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ ω, f (Y ω) ∂μ
  map_add' f g := integral_add (integrable_on_compact_range hY hK hk f)
    (integrable_on_compact_range hY hK hk g)
  map_smul' c _ := integral_const_mul c _

abbrev QuadSpace := Fin 4 → Plane

def atCoordinate (i : Fin 4) (f : C(Plane,ℝ)) : C(QuadSpace,ℝ) :=
  f.comp ⟨fun z => z i, continuous_apply i⟩

namespace LimitLaw
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure Plane}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Z : Fin 4 → Ω → Plane}

private def jointExpectation (H : LimitLaw μ ν Z) (hc : IsCompact ν.support) :
    C(QuadSpace,ℝ) →ₗ[ℝ] ℝ :=
  expectation μ (fun ω i => Z i ω) (measurable_pi_iff.mpr (fun i => (H.marginal i).measurable))
    (isCompact_univ_pi fun _ => hc)
    ((ae_all_iff.mpr H.in_support).mono fun _ h i _ => h i)

def siteExpectation (ν : Measure Plane) [IsProbabilityMeasure ν]
    (hc : IsCompact ν.support) : C(Plane,ℝ) →ₗ[ℝ] ℝ :=
  expectation ν id measurable_id hc ν.support_mem_ae

private theorem expect_one (H : LimitLaw μ ν Z) (hc : IsCompact ν.support) (i : Fin 4)
    (f : C(Plane,ℝ)) :
    H.jointExpectation hc (atCoordinate i f) = siteExpectation ν hc f := by
  change ∫ ω, f (Z i ω) ∂μ = ∫ z, f z ∂ν
  rw [← (H.marginal i).map_eq, integral_map (H.marginal i).measurable.aemeasurable
    f.continuous.aestronglyMeasurable]

private theorem expect_two (H : LimitLaw μ ν Z) (hc : IsCompact ν.support) (i j : Fin 4)
    (hij : i ≠ j) (f g : C(Plane,ℝ)) :
    H.jointExpectation hc (atCoordinate i f * atCoordinate j g) =
      siteExpectation ν hc f * siteExpectation ν hc g := by
  let F (p : Plane × Plane) : ℝ := f p.1 * g p.2
  have hF : Continuous F := (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)
  change ∫ ω, F (Z i ω,Z j ω) ∂μ = _
  rw [← integral_map (H.pair i j hij).measurable.aemeasurable hF.aestronglyMeasurable,
    (H.pair i j hij).map_eq]
  exact integral_prod_mul f g

/-- The three whitened bases have a mean whose expected squared norm is exactly k/3.
The bases only need pairwise independence. -/
theorem whitened_mean_energy (H : LimitLaw μ ν Z) (hc : IsCompact ν.support) {k : ℕ}
    (G : Fin k → C(Plane,ℝ)) (hmean : ∀ i, ∫ z, G i z ∂ν = 0)
    (hunit : ∀ i, ∫ z, (G i z)^2 ∂ν = 1) :
    ∫ ω, ∑ i, ((G i (Z 1 ω) + G i (Z 2 ω) + G i (Z 3 ω))/3)^2 ∂μ = (k:ℝ)/3 := by
  let J := H.jointExpectation hc
  let M (i : Fin k) : C(QuadSpace,ℝ) := (1/3 : ℝ) •
    (atCoordinate 1 (G i) + atCoordinate 2 (G i) + atCoordinate 3 (G i))
  have heq : (∫ ω, ∑ i, ((G i (Z 1 ω) + G i (Z 2 ω) + G i (Z 3 ω))/3)^2 ∂μ) =
      J (∑ i, (M i)^2) := by
    apply integral_congr_ae
    filter_upwards with ω
    simp [M,ContinuousMap.sum_apply,atCoordinate,div_eq_mul_inv,mul_comm,mul_add]
  rw [heq]
  rw [map_sum]
  have perCoord (i : Fin k) : J ((M i)^2) = 1/3 := by
    let A (j : Fin 4) := atCoordinate j (G i)
    have diag (j : Fin 4) : J (A j ^ 2) = 1 := by
      have he : A j ^ 2 = atCoordinate j ((G i)^2) := rfl
      rw [he,H.expect_one]; exact hunit i
    have cross (j l : Fin 4) (hjl : j ≠ l) : J (A j * A l) = 0 := by
      rw [H.expect_two hc j l hjl (G i) (G i)]
      change (∫ z, G i z ∂ν) * _ = _
      rw [hmean,zero_mul]
    have he : M i ^ 2 = (1/9 : ℝ) • (A 1^2 + A 2^2 + A 3^2 +
        (2:ℝ) • (A 1 * A 2 + A 1 * A 3 + A 2 * A 3)) := by
      ext z
      simp only [M,A,ContinuousMap.pow_apply,ContinuousMap.smul_apply,
        ContinuousMap.add_apply,ContinuousMap.mul_apply,smul_eq_mul]
      ring
    rw [he]
    simp only [map_smul,map_add,smul_eq_mul,diag,cross 1 2 (by decide),cross 1 3 (by decide),
      cross 2 3 (by decide)]
    norm_num
  simp_rw [perCoord]
  simp
  ring

/-- The common projection on a unit direction determined by the pin has second moment one. -/
theorem whitened_projection_energy (H : LimitLaw μ ν Z) (hc : IsCompact ν.support) {k : ℕ}
    (G e : Fin k → C(Plane,ℝ)) (hcov : ∀ i j, ∫ z, G i z * G j z ∂ν = if i=j then 1 else 0)
    (he : ∀ z ∈ ν.support, ∑ i, (e i z)^2 = 1) :
    ∫ ω, (∑ i, e i (Z 0 ω) * G i (Z 1 ω))^2 ∂μ = 1 := by
  let J := H.jointExpectation hc
  let E := siteExpectation ν hc
  let A (i : Fin k) := atCoordinate 0 (e i) * atCoordinate 1 (G i)
  have heq : (∫ ω, (∑ i, e i (Z 0 ω) * G i (Z 1 ω))^2 ∂μ) = J ((∑ i, A i)^2) := by
    apply integral_congr_ae
    filter_upwards with ω
    simp [A,ContinuousMap.sum_apply,atCoordinate]
  rw [heq]
  rw [sq,Fintype.sum_mul_sum,map_sum]
  simp_rw [map_sum]
  have hterm (i j : Fin k) : J (A i * A j) = if i=j then E ((e i)^2) else 0 := by
    have hmul : A i * A j = atCoordinate 0 (e i * e j) * atCoordinate 1 (G i * G j) := by
      ext z
      change (e i (z 0) * G i (z 1)) * (e j (z 0) * G j (z 1)) =
        (e i (z 0) * e j (z 0)) * (G i (z 1) * G j (z 1))
      ring
    rw [hmul,H.expect_two hc 0 1 (by decide)]
    have hc' : siteExpectation ν hc (G i * G j) = if i=j then 1 else 0 := hcov i j
    rw [hc']
    split
    · rename_i hij; subst j; simp [sq,E]
    · simp
  simp_rw [hterm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  rw [← map_sum]
  change ∫ z, (∑ i, (e i)^2 : C(Plane,ℝ)) z ∂ν = 1
  calc
    _ = ∫ _ : Plane, (1:ℝ) ∂ν := integral_congr_ae ((show ∀ᵐ z ∂ν, z ∈ ν.support from ν.support_mem_ae).mono fun z hz => by
      simpa only [ContinuousMap.sum_apply,ContinuousMap.pow_apply] using he z hz)
    _ = 1 := by simp

/-- Dimension saturation in the whitened lift. Equality in the mean squared projection
forces the support lift to be parallel to the pin direction at every support point. -/
theorem whitened_support_parallel (H : LimitLaw μ ν Z) (hc : IsCompact ν.support)
    {k : ℕ} (hk : k ≤ 3) (G e : Fin k → C(Plane,ℝ))
    (hmean : ∀ i, ∫ z, G i z ∂ν = 0)
    (hcov : ∀ i j, ∫ z, G i z * G j z ∂ν = if i=j then 1 else 0)
    (he : ∀ z ∈ ν.support, ∑ i, (e i z)^2 = 1)
    (hproj : ∀ᵐ ω ∂μ, ∀ j : Fin 3, ∑ i, e i (Z 0 ω) * G i (Z j.succ ω) =
      ∑ i, e i (Z 0 ω) * G i (Z 1 ω)) :
    k = 3 ∧ ∀ z ∈ ν.support, ∀ i, G i z = (∑ j, e j z * G j z) * e i z := by
  let M (i : Fin k) (z : QuadSpace) := (G i (z 1)+G i (z 2)+G i (z 3))/3
  let t (z : QuadSpace) := ∑ i, e i (z 0) * M i z
  let E (z : QuadSpace) := ∑ i, (M i z)^2
  let D (z : QuadSpace) := ∑ i, (M i z - t z * e i (z 0))^2
  let tuple (ω : Ω) (j : Fin 4) := Z j ω
  have hM (i : Fin k) : Continuous (M i) := by unfold M; fun_prop
  have ht : Continuous t := by unfold t; fun_prop
  have hE : Continuous E := by unfold E; fun_prop
  have integr (f : QuadSpace → ℝ) (hf : Continuous f) : Integrable (fun ω => f (tuple ω)) μ :=
    integrable_on_compact_range (measurable_pi_iff.mpr (fun i => (H.marginal i).measurable))
      (isCompact_univ_pi fun _ => hc) ((ae_all_iff.mpr H.in_support).mono fun _ h i _ => h i) ⟨f,hf⟩
  have hunit (i : Fin k) : ∫ z, (G i z)^2 ∂ν = 1 := by simpa [sq] using hcov i i
  have enE : ∫ ω, E (tuple ω) ∂μ = (k : ℝ)/3 := H.whitened_mean_energy hc G hmean hunit
  have teq : ∀ᵐ ω ∂μ, t (tuple ω) = ∑ i, e i (Z 0 ω) * G i (Z 1 ω) := by
    filter_upwards [hproj] with ω h
    change ∑ i, e i (Z 0 ω) * ((G i (Z 1 ω)+G i (Z 2 ω)+G i (Z 3 ω))/3) = _
    simp_rw [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib]
    have h₂ := h 1; have h₃ := h 2
    change (∑ i, e i (Z 0 ω) * G i (Z 2 ω)) = _ at h₂
    change (∑ i, e i (Z 0 ω) * G i (Z 3 ω)) = _ at h₃
    rw [h₂,h₃]; ring
  have enT : ∫ ω, (t (tuple ω))^2 ∂μ = 1 :=
    (integral_congr_ae (teq.mono (fun _ h => congrArg (·^2) h))).trans
      (H.whitened_projection_energy hc G e hcov he)
  have diff : ∀ᵐ ω ∂μ, D (tuple ω) = E (tuple ω) - (t (tuple ω))^2 := by
    filter_upwards [H.in_support 0] with ω hω
    let z := tuple ω
    change ∑ i, (M i z - t z * e i (z 0))^2 = ∑ i, (M i z)^2 - (t z)^2
    have identity (i : Fin k) : (M i z - t z*e i (z 0))^2 =
        (M i z)^2 - (2*t z)*(e i (z 0)*M i z) + (t z)^2*(e i (z 0))^2 := by ring
    simp_rw [identity,sum_add_distrib,sum_sub_distrib,← mul_sum]
    rw [he _ hω]
    change _ - (2 * t z) * t z + (t z)^2 * 1 = _
    ring
  have hD : Continuous D := by unfold D; fun_prop
  have dint := integr D hD
  have integralD : ∫ ω, D (tuple ω) ∂μ = (k:ℝ)/3-1 := by
    rw [integral_congr_ae diff,integral_sub (integr E hE) (integr (fun z => (t z)^2) (ht.pow 2)),enE,enT]
  have hpos (z : QuadSpace) : 0 ≤ D z := sum_nonneg fun _ _ => sq_nonneg _
  have hval : 0 ≤ ∫ ω, D (tuple ω) ∂μ := integral_nonneg (fun ω => hpos (tuple ω))
  rw [integralD] at hval
  have h3 : 3 ≤ k := by exact_mod_cast (show (3:ℝ) ≤ k by linarith)
  have heq := le_antisymm hk h3
  refine ⟨heq, fun z hz i => ?_⟩
  have hzero : ∀ᵐ ω ∂μ, D (tuple ω) = 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall (fun ω => hpos (tuple ω))) dint).mp
    rw [integralD,heq]; norm_num
  have hdiag := H.diagonal_of_closed (S := {q | D q = 0}) (isClosed_eq hD continuous_const) hzero hz
  change ∑ j, (M j (fun _ => z) - t (fun _ => z)*e j z)^2 = 0 at hdiag
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hdiag i (mem_univ i)
  have hm (j : Fin k) : M j (fun _ => z) = G j z := by dsimp [M]; ring
  dsimp only [t] at hi
  simp_rw [hm] at hi
  exact sub_eq_zero.mp ((sq_eq_zero_iff).mp hi)

end LimitLaw
end
end ErdosPinnedDistances
