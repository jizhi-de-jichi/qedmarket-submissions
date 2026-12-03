import Conjectures.ErdosPinnedDistanceIncidenceEmpiricalLocalization

/-! The compact weak-limit weight and finite-radius weight in the collision obstruction. -/

namespace ErdosPinnedDistances
open Set
open scoped BoundedContinuousFunction
noncomputable section

/-- The finite weight expressed in the original pin and distance before normalization. -/
def normalizedRadialWeight (a : Plane) (R : ℝ) (g : Plane → Plane) (scale : ℝ)
    (x : Plane) (r : ℝ) :=
  Real.exp (-(dist (g x) a/R))*carrierCut (scale*r/((1/100)*R))

theorem normalizedRadialWeight_nonneg (a : Plane) (R : ℝ) (g : Plane → Plane) (s : ℝ)
    (x : Plane) (r : ℝ) : 0 ≤ normalizedRadialWeight a R g s x r :=
  mul_nonneg (Real.exp_pos _).le (carrierCut_nonneg _)

theorem normalizedRadialWeight_le_one (a : Plane) {R : ℝ} (hR : 0 < R) (g : Plane → Plane) (s : ℝ)
    (x : Plane) (r : ℝ) : normalizedRadialWeight a R g s x r ≤ 1 := calc
  _ ≤ Real.exp (-(dist (g x) a/R))*1 := mul_le_mul_of_nonneg_left (carrierCut_le_one _) (Real.exp_pos _).le
  _ ≤ _ := by rw [mul_one,Real.exp_le_one_iff]; exact neg_nonpos.mpr (div_nonneg dist_nonneg hR.le)

theorem normalizedRadialWeight_swap (a : Plane) {R : ℝ} (hR : 0 < R) (g : Plane → Plane) (s : ℝ)
    (hd : ∀ x y, dist (g x) (g y) = s*dist x y) (x y : Plane) :
    normalizedRadialWeight a R g s x (dist x y) ≤ (51/50:ℝ)*normalizedRadialWeight a R g s y (dist y x) := by
  have numeric : Real.exp (1/100:ℝ) ≤ 51/50 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1/100:ℝ))) (Real.exp_pos (1/100:ℝ)).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    linarith
  have swap := carrierWeight_swap (a := a) (x := g x) (y := g y) hR (show (0:ℝ) < 1/100 by norm_num)
    carrierCut_nonneg (fun _ h => carrierCut_zero h)
  simp only [carrierWeight,hd] at swap
  exact swap.trans (mul_le_mul_of_nonneg_right numeric (normalizedRadialWeight_nonneg a R g s y _))

theorem compactQuadWeight_of_similarity (a : Plane) (R : ℝ) (g : Plane → Plane) (s : ℝ)
    (hd : ∀ x y, dist (g x) (g y) = s*dist x y) (q : SamplePoint) :
    compactQuadWeight a R (fun i => OnePoint.some (g (sampleCoord q i))) =
      normalizedRadialWeight a R g s q.1 (dist q.1 q.2.1) := by
  change Real.exp (-(dist (g q.1) a/R))*carrierCut (dist (g q.1) (g q.2.1)/_) = _
  rw [hd]
  rfl

theorem compactQuadWeight_le_one (a : Plane) {R : ℝ} (hR : 0 < R) (q : Fin 4 → OnePoint Plane) :
    compactQuadWeight a R q ≤ 1 := by
  unfold compactQuadWeight
  cases q 0 <;> cases q (0:Fin 3).succ
  all_goals try exact zero_le_one
  rename_i x y
  change Real.exp (-(dist x a/R))*carrierCut (dist x y/_) ≤ _
  exact (mul_le_mul_of_nonneg_left (carrierCut_le_one _) (Real.exp_pos _).le).trans
    (by rw [mul_one,Real.exp_le_one_iff]; exact neg_nonpos.mpr (div_nonneg dist_nonneg hR.le))

end
end ErdosPinnedDistances
