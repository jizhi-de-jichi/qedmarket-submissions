/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Orientation
public import FormalConjecturesForMathlib.Geometry.P2d

public section

open scoped EuclideanGeometry

namespace EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)]

@[expose] noncomputable def triangleArea (first second third : P) : ℝ :=
  positiveOrientation.areaForm (first -ᵥ third) (second -ᵥ third) / 2

theorem triangle_area_eq_triangleArea (a b c : P) :
    triangle_area a b c = triangleArea a b c := rfl

theorem triangleArea_swap (first second third : P) :
    triangleArea second first third = -triangleArea first second third := by
  unfold triangleArea
  rw [positiveOrientation.areaForm_swap (second -ᵥ third) (first -ᵥ third), neg_div]

theorem affineIndependent_of_triangleArea_ne_zero {first second third : P}
    (harea : triangleArea first second third ≠ 0) :
    AffineIndependent ℝ ![first, second, third] := by
  let points : Fin 3 → P := ![first, second, third]
  let base := Fin.last 2
  change AffineIndependent ℝ points
  rw [affineIndependent_iff_linearIndependent_vsub ℝ points base]
  have hfamily :
      (fun index : { index // index ≠ base } ↦ (points index -ᵥ points base : V)) ∘
        finSuccAboveEquiv base = ![first -ᵥ third, second -ᵥ third] := by
    funext index
    fin_cases index <;> rfl
  refine (linearIndependent_equiv' (finSuccAboveEquiv base) hfamily).mp ?_
  by_contra hdependent
  apply harea
  rw [triangleArea, Orientation.areaForm_to_volumeForm,
    AlternatingMap.map_linearDependent _ _ hdependent, zero_div]

theorem triangleArea_eq_det (first second third : ℝ²) :
    triangleArea first second third =
      ((second 0 - first 0) * (third 1 - first 1) -
        (second 1 - first 1) * (third 0 - first 0)) / 2 := by
  rw [triangleArea, Orientation.areaForm_to_volumeForm,
    positiveOrientation.volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ) rfl,
    Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr, vsub_eq_sub, PiLp.sub_apply]
  ring

example : triangleArea (!₂[0, 0] : ℝ²) !₂[2, 0] !₂[0, 1] = 1 := by
  rw [triangleArea_eq_det]
  norm_num

end EuclideanGeometry
