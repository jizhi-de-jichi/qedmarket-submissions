module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod

public section

open MeasureTheory

namespace Erdos352

@[expose] noncomputable def planePoint (point : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[point.1, point.2]

@[expose] noncomputable def planeEquiv : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (PiLp.homeomorph 2 _).symm.toMeasurableEquiv

theorem planeEquiv_apply (point : ℝ × ℝ) : planeEquiv point = planePoint point := rfl

theorem measurePreserving_planeEquiv : MeasurePreserving planeEquiv := by
  have hcoordinates : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) :=
    measurePreserving_finTwoArrow volume
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp hcoordinates.symm

theorem measurePreserving_plane_sub_left (offset : ℝ × ℝ) :
    MeasurePreserving (fun point : ℝ × ℝ ↦ offset - point) volume volume :=
  (Measure.measurePreserving_sub_left (volume : Measure ℝ) offset.1).prod
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) offset.2)

theorem isCompact_preimage_planePoint {region : Set (EuclideanSpace ℝ (Fin 2))}
    (hregion : IsCompact region) : IsCompact (planePoint ⁻¹' region) := by
  let coordinates (point : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (point 0, point 1)
  have hinverse (point : EuclideanSpace ℝ (Fin 2)) : planePoint (coordinates point) = point := by
    ext index
    fin_cases index <;> rfl
  have hpreimage : planePoint ⁻¹' region = coordinates '' region := by
    ext point
    constructor
    · intro hpoint
      exact ⟨planePoint point, hpoint, by cases point; rfl⟩
    · rintro ⟨vector, hvector, rfl⟩
      change planePoint (coordinates vector) ∈ region
      rwa [hinverse]
  rw [hpreimage]
  have hfirst : Continuous (fun point : EuclideanSpace ℝ (Fin 2) ↦ point 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hsecond : Continuous (fun point : EuclideanSpace ℝ (Fin 2) ↦ point 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact hregion.image (hfirst.prodMk hsecond)

end Erdos352
