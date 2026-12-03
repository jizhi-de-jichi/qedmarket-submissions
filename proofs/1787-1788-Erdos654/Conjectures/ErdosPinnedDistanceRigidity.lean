import Conjectures.ErdosPinnedDistanceCovariance

/-! Impossibility of the nontrivial compact equal-distance limit with all six pair laws
equal to the product of the site law. This proves the continuous part of the first branch. -/

namespace ErdosPinnedDistances
open Matrix MeasureTheory Finset
noncomputable section
open Classical

private def normal (p : Plane) : Vec3 := ![-2*p 0,-2*p 1,1]

private theorem normal_variation {x y z : Plane} (m : Vec3) (h : dist x y = dist x z) :
    normal x ⬝ᵥ (fun i => paraboloidLift i y - m i) =
      normal x ⬝ᵥ (fun i => paraboloidLift i z - m i) := by
  have he := congrArg (·^2) h
  change dist x y ^ 2 = dist x z ^ 2 at he
  rw [distance_sq_coordinates,distance_sq_coordinates] at he
  simp only [dotProduct,Fin.sum_univ_three]
  change (-2*x 0)*(y 0-m 0) + (-2*x 1)*(y 1-m 1) + 1*(y 0^2+y 1^2-m 2) =
    (-2*x 0)*(z 0-m 0) + (-2*x 1)*(z 1-m 1) + 1*(z 0^2+z 1^2-m 2)
  linarith only [he]

private theorem row_covariance (S W : Mat3) (i j : Fin 3) :
    W i ⬝ᵥ (S *ᵥ W j) = (W*S*Wᵀ) i j := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  rfl

private theorem normalSet_of_matrix {Q : Mat3} (hs : Qᵀ = Q) (m : Vec3) {x : Plane}
    {t : ℝ} (h : Q *ᵥ (fun i => paraboloidLift i x - m i) = t • normal x) :
    coordinates x ∈ normalSet (Q 0 0) (Q 0 1) (Q 1 1) (Q 0 2) (Q 1 2) (Q 2 2)
      (-(Q *ᵥ m) 0) (-(Q *ᵥ m) 1) (-(Q *ᵥ m) 2) := by
  have symm (i j : Fin 3) : Q j i = Q i j := congrFun (congrFun hs i) j
  have rows (i : Fin 3) : Q i 0*x 0 + Q i 1*x 1 + Q i 2*(x 0^2+x 1^2) -
      (Q *ᵥ m) i = t * normal x i := by
    have hi := congrFun h i
    change ∑ j, Q i j * (paraboloidLift j x - m j) = _ at hi
    simp only [mul_sub, sum_sub_distrib] at hi
    rw [Fin.sum_univ_three] at hi
    exact hi
  have h0 := rows 0; have h1 := rows 1; have h2 := rows 2
  rw [symm 0 1] at h1
  rw [symm 0 2,symm 1 2] at h2
  change _ = t*(-2*x 0) at h0
  change _ = t*(-2*x 1) at h1
  change _ = t*1 at h2
  change (_ + -(Q *ᵥ m) 0) + 2*x 0*(_ + -(Q *ᵥ m) 2) = 0 ∧
    (_ + -(Q *ᵥ m) 1) + 2*x 1*(_ + -(Q *ᵥ m) 2) = 0
  dsimp only [coordinates,radiusSq]
  constructor
  · linear_combination h0 + 2 * x 0 * h2
  · linear_combination h1 + 2 * x 1 * h2

/-- No compactly supported, nontrivial site law admits the limiting configuration in the
general-position proof. All covariance, normalization and support hypotheses are discharged. -/
theorem LimitLaw.impossible_of_compact_support {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure Plane} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Z : Fin 4 → Ω → Plane} (H : LimitLaw μ ν Z) (hc : IsCompact ν.support)
    (hK : ν.support.Nontrivial) : False := by
  let E := LimitLaw.siteExpectation ν hc
  let F := centeredLift E
  let S := gramMatrix E F
  have hS : S.PosDef := H.covariance_posDef hc hK
  obtain ⟨T,W,_,hW,_,hTW,hWT,hcov⟩ := exists_whitening hS
  let G (i : Fin 3) := linearTest F (W i)
  let d (x : Plane) := T *ᵥ normal x
  have hd (i : Fin 3) : Continuous (fun x => d x i) := by
    change Continuous (fun x => ∑ j, T i j * normal x j)
    simp only [Fin.sum_univ_three]
    change Continuous (fun x : Plane => T i 0*(-2*x 0)+T i 1*(-2*x 1)+T i 2*1)
    fun_prop
  let length (x : Plane) := Real.sqrt (∑ i, (d x i)^2)
  have hlen (x : Plane) : 0 < length x := by
    apply Real.sqrt_pos.mpr
    by_contra! hn
    have hz := le_antisymm hn (sum_nonneg (fun _ _ => sq_nonneg _))
    have hd0 : d x = 0 := by
      funext i
      exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i (mem_univ _))
    have he := congrArg W.mulVec hd0
    change W *ᵥ T *ᵥ normal x = W *ᵥ 0 at he
    rw [mulVec_mulVec,hWT,one_mulVec,mulVec_zero] at he
    exact one_ne_zero (congrFun he 2)
  have lenC : Continuous length := by unfold length; fun_prop
  let e (i : Fin 3) : C(Plane,ℝ) := ⟨fun x => d x i / length x, (hd i).div lenC (fun x => (hlen x).ne')⟩
  have hmean (i : Fin 3) : ∫ z, G i z ∂ν = 0 := by
    change E (∑ j, W i j • F j) = 0
    rw [map_sum]
    simp only [map_smul, show ∀ j, E (F j) = 0 from LimitLaw.centeredLift_mean hc, smul_zero, sum_const_zero]
  have hcov' (i j : Fin 3) : ∫ z, G i z * G j z ∂ν = if i=j then 1 else 0 := by
    change E (linearTest F (W i) * linearTest F (W j)) = _
    rw [gramMatrix_form,row_covariance,show W * gramMatrix E F * Wᵀ = 1 from hcov]
    rfl
  have he (x : Plane) (_ : x ∈ ν.support) : ∑ i, (e i x)^2 = 1 := by
    change ∑ i, (d x i / length x)^2 = 1
    simp_rw [div_pow,← sum_div]
    have hsq : (length x)^2 = ∑ i, (d x i)^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    exact (div_eq_one_iff_eq (pow_ne_zero _ (hlen x).ne')).mpr hsq.symm
  let m (i : Fin 3) := E (paraboloidLift i)
  have pairing (x y : Plane) :
      ∑ i, e i x * G i y = (normal x ⬝ᵥ (fun i => paraboloidLift i y - m i)) / length x := by
    change (∑ i, (d x i / length x) * linearTest F (W i) y) = _
    simp_rw [div_mul_eq_mul_div,← sum_div,linearTest_apply]
    congr 1
    change (T *ᵥ normal x) ⬝ᵥ (W *ᵥ (fun i => F i y)) = _
    rw [dotProduct_mulVec,← mulVec_transpose,hW,mulVec_mulVec,hWT,one_mulVec]
    rfl
  have hp : ∀ᵐ ω ∂μ, ∀ j : Fin 3, ∑ i, e i (Z 0 ω) * G i (Z j.succ ω) =
      ∑ i, e i (Z 0 ω) * G i (Z 1 ω) := by
    filter_upwards [H.radii] with ω hr
    intro j
    rw [pairing,pairing]
    congr 1
    apply normal_variation
    fin_cases j <;> first | rfl | exact hr.1.symm | exact hr.2.symm
  have hpar := (H.whitened_support_parallel hc (by decide) G e hmean hcov' he hp).2
  let Q := Wᵀ * W
  have hinj : Function.Injective W.mulVec := by
    intro v w h
    have hh := congrArg T.mulVec h
    simpa only [mulVec_mulVec,hTW,one_mulVec] using hh
  have hpos : Q.PosDef := by
    simpa [Q] using Matrix.PosDef.conjTranspose_mul_self W hinj
  apply H.normality_impossible hK (hf := (hpos.diag_pos (i := 2)).ne')
  intro x hx
  let c := (∑ j, e j x * G j x) / length x
  have proj : W *ᵥ (fun i => F i x) = c • (T *ᵥ normal x) := by
    funext i
    have hh := hpar x hx i
    change linearTest F (W i) x = _ at hh
    rw [linearTest_apply] at hh
    exact hh.trans (by change _ * (d x i / length x) = c * d x i; dsimp [c]; ring)
  apply normalSet_of_matrix (Q := Q) (m := m) (Matrix.isHermitian_iff_isSymm.mp hpos.isHermitian)
  have hh := congrArg W.mulVec proj
  simpa only [Q,hW,mulVec_smul,mulVec_mulVec,hWT,one_mulVec,F,m,centeredLift,ContinuousMap.sub_apply,ContinuousMap.const_apply] using hh

end
end ErdosPinnedDistances
