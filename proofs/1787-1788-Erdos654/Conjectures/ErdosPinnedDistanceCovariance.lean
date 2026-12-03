import Conjectures.ErdosPinnedDistanceLiftSpan
import Conjectures.ErdosPinnedDistanceMoments
import Mathlib.Analysis.Matrix.Order

/-! Nondegeneracy and whitening of the actual centered paraboloid lift. -/

namespace ErdosPinnedDistances
open MeasureTheory Matrix Finset
open scoped MatrixOrder
noncomputable section
open Classical

abbrev Vec3 := Fin 3 → ℝ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

def paraboloidLift : Fin 3 → C(Plane,ℝ) :=
  let x : C(Plane,ℝ) := ⟨fun p => p 0, PiLp.continuous_apply 2 _ 0⟩
  let y : C(Plane,ℝ) := ⟨fun p => p 1, PiLp.continuous_apply 2 _ 1⟩
  ![x,y,x^2+y^2]

def linearTest (F : Fin 3 → C(Plane,ℝ)) (v : Vec3) : C(Plane,ℝ) := ∑ i, v i • F i

def gramMatrix (E : C(Plane,ℝ) →ₗ[ℝ] ℝ) (F : Fin 3 → C(Plane,ℝ)) : Mat3 :=
  fun i j => E (F i * F j)

theorem linearTest_apply (F : Fin 3 → C(Plane,ℝ)) (v : Vec3) (p : Plane) :
    linearTest F v p = v ⬝ᵥ (fun i => F i p) := by
  simp [linearTest,dotProduct,ContinuousMap.sum_apply]

theorem gramMatrix_form (E : C(Plane,ℝ) →ₗ[ℝ] ℝ) (F : Fin 3 → C(Plane,ℝ)) (u v : Vec3) :
    E (linearTest F u * linearTest F v) = u ⬝ᵥ (gramMatrix E F *ᵥ v) := by
  unfold linearTest
  rw [Fintype.sum_mul_sum,map_sum]
  simp_rw [map_sum]
  unfold dotProduct mulVec gramMatrix
  simp only [dotProduct,Finset.mul_sum]
  apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he : (u i • F i)*(v j • F j) = (u i * v j) • (F i * F j) := by
    ext p; simp; ring
  rw [he,map_smul,smul_eq_mul]
  ring

def centeredLift (E : C(Plane,ℝ) →ₗ[ℝ] ℝ) (i : Fin 3) : C(Plane,ℝ) :=
  paraboloidLift i - ContinuousMap.const Plane (E (paraboloidLift i))

namespace LimitLaw
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure Plane}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Z : Fin 4 → Ω → Plane}

omit [IsProbabilityMeasure μ] in
theorem centeredLift_mean (hc : IsCompact ν.support) (i : Fin 3) :
    siteExpectation ν hc (centeredLift (siteExpectation ν hc) i) = 0 := by
  unfold centeredLift
  rw [map_sub]
  have he (r : ℝ) : siteExpectation ν hc (ContinuousMap.const Plane r) = r := by
    change ∫ _ : Plane, r ∂ν = r
    simp
  rw [he,sub_self]

/-- The geometric support obstructions force positive definiteness of the covariance of
the three actual centered lift coordinates, including for atomic or mixed limiting laws. -/
theorem covariance_posDef (H : LimitLaw μ ν Z) (hc : IsCompact ν.support)
    (hK : ν.support.Nontrivial) :
    (gramMatrix (siteExpectation ν hc) (centeredLift (siteExpectation ν hc))).PosDef := by
  let E := siteExpectation ν hc
  let F := centeredLift E
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact Matrix.IsHermitian.ext (fun i j => by simp [gramMatrix,mul_comm])
  intro v hv
  simp only [star_trivial]
  rw [← gramMatrix_form]
  let f := linearTest F v
  change 0 < ∫ p, f p * f p ∂ν
  have hnon : ∀ p, 0 ≤ f p * f p := fun _ => mul_self_nonneg _
  by_contra! hle
  have hz : ∫ p, f p * f p ∂ν = 0 := le_antisymm hle (integral_nonneg hnon)
  have hi : Integrable (fun p => f p * f p) ν := by
    obtain ⟨M,hM⟩ := (hc.image (continuous_norm.comp (f*f).continuous)).bddAbove
    exact Integrable.of_bound (f*f).continuous.aestronglyMeasurable M
      ((show ∀ᵐ p ∂ν, p ∈ ν.support from ν.support_mem_ae).mono fun p hp => hM ⟨p,hp,rfl⟩)
  have hae := (integral_eq_zero_iff_of_nonneg hnon hi).mp hz
  have hs : ν.support ⊆ {p | f p = 0} := by
    apply ν.support_subset_of_isClosed (isClosed_eq f.continuous continuous_const)
    filter_upwards [hae] with p hp
    exact mul_self_eq_zero.mp hp
  have hspan := H.lift_affinely_spans hK (u := v 0) (v := v 1) (w := v 2)
    (t := ∑ i, v i * E (paraboloidLift i)) (by
      intro p hp
      have h := hs hp
      change linearTest F v p = 0 at h
      rw [linearTest_apply] at h
      simp only [dotProduct,Fin.sum_univ_three,F,centeredLift,ContinuousMap.sub_apply,
        ContinuousMap.const_apply,paraboloidLift] at h ⊢
      change v 0 * (p 0 - _) + v 1 * (p 1 - _) + v 2 * (p 0^2+p 1^2 - _) = 0 at h
      linarith only [h])
  apply hv
  ext i; fin_cases i <;> first | exact hspan.1 | exact hspan.2.1 | exact hspan.2.2

end LimitLaw

/-- Symmetric whitening and dewhitening matrices for a positive definite real covariance. -/
theorem exists_whitening {S : Mat3} (hS : S.PosDef) :
    ∃ T W : Mat3, Tᵀ = T ∧ Wᵀ = W ∧ T * T = S ∧ T * W = 1 ∧ W * T = 1 ∧
      W * S * Wᵀ = 1 := by
  let T := CFC.sqrt S
  have hs : T * T = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have ht : Tᵀ = T := Matrix.isHermitian_iff_isSymm.mp (CFC.sqrt_nonneg S).posSemidef.isHermitian
  have hu : IsUnit T.det := by
    have hh : IsUnit (T.det * T.det) := by rw [← Matrix.det_mul,hs]; exact hS.isUnit.map Matrix.detMonoidHom
    exact isUnit_of_mul_isUnit_left hh
  let W := T⁻¹
  have hw : Wᵀ = W := by change T⁻¹ᵀ = T⁻¹; rw [Matrix.transpose_nonsing_inv,ht]
  have h₁ : T * W = 1 := Matrix.mul_nonsing_inv T hu
  have h₂ : W * T = 1 := Matrix.nonsing_inv_mul T hu
  exact ⟨T,W,ht,hw,hs,h₁,h₂,by rw [hw,← hs,← Matrix.mul_assoc,h₂,Matrix.one_mul,h₁]⟩

end
end ErdosPinnedDistances
