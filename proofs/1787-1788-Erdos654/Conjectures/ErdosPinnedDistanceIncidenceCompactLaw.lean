import Conjectures.ErdosPinnedDistanceIncidenceCompactCircles
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-! The finite part of a compactified limiting law has the exact rectangle identities
needed by the localization theorem, even when the site law loses mass at infinity. -/

namespace ErdosPinnedDistances
open Set MeasureTheory Topology Filter
open scoped ENNReal
noncomputable section
open Classical

def compactPlaneSphere : OnePoint Plane ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp [Plane,finrank_euclideanSpace])

/-- A compatible spherical metric for weak compactness on the one-point plane. -/
scoped instance compactPlaneMetric : MetricSpace (OnePoint Plane) :=
  Topology.IsEmbedding.comapMetricSpace compactPlaneSphere compactPlaneSphere.isEmbedding

scoped instance compactPlaneMeasurable : MeasurableSpace (OnePoint Plane) := borel _
scoped instance compactPlaneBorel : BorelSpace (OnePoint Plane) := ⟨rfl⟩
scoped instance compactPlaneSecondCountable : SecondCountableTopology (OnePoint Plane) :=
  compactPlaneSphere.isEmbedding.secondCountableTopology

theorem radial_of_finite_quad {p : Fin 4 → Plane}
    (hp : compactCircleSites p ∈ closure (compactCircleSites '' radialSiteSet)) : p ∈ radialSiteSet := by
  have h : p ∈ compactCircleSites ⁻¹' closure (compactCircleSites '' radialSiteSet) := hp
  rwa [← compactCircleSites_openEmbedding.isEmbedding.closure_eq_preimage_closure_image,
    radialSiteSet_closed.closure_eq] at h

/-- Pull the limiting site law and radial four-site law back to finite plane coordinates. -/
def finiteCarrierPinLaw (μ : Measure (OnePoint Plane)) (ν : Measure (Fin 4 → OnePoint Plane))
    (circ : ∀ᵐ q ∂ν, q ∈ closure (compactCircleSites '' radialSiteSet))
    (ind : ∀ (i : Fin 3) (s t : Set (OnePoint Plane)), MeasurableSet s → MeasurableSet t →
      ν.real {q | q 0 ∈ s ∧ q i.succ ∈ t} = μ.real s * μ.real t) :
    CarrierPinLaw (ν.comap compactCircleSites) (μ.comap OnePoint.some) where
  pin p := p 0
  base i p := p i.succ
  pin_meas := measurable_pi_apply _
  base_meas _ := measurable_pi_apply _
  rectangle i s t hs ht := by
    let e := (OnePoint.isOpenEmbedding_coe (X := Plane)).measurableEmbedding
    let f := compactCircleSites_openEmbedding.measurableEmbedding
    let S := OnePoint.some '' s
    let T := OnePoint.some '' t
    let A := {p : Fin 4 → Plane | p 0 ∈ s ∧ p i.succ ∈ t}
    let B := {q : Fin 4 → OnePoint Plane | q 0 ∈ S ∧ q i.succ ∈ T}
    have hAB : compactCircleSites '' A =ᵐ[ν] B := by
      filter_upwards [circ] with q hq
      apply propext
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨⟨p 0,hp.1,rfl⟩,⟨p i.succ,hp.2,rfl⟩⟩
      · rintro ⟨⟨x,hx,hpin⟩,⟨y,hy,hbase⟩⟩
        obtain ⟨p,_,rfl⟩ := all_finite_of_finite_pin_base hq hpin.symm hbase.symm
        exact ⟨p,⟨OnePoint.coe_injective hpin ▸ hx,OnePoint.coe_injective hbase ▸ hy⟩,rfl⟩
    calc
      _ = ν.real (compactCircleSites '' A) := congrArg ENNReal.toReal (f.comap_apply ν A)
      _ = ν.real B := congrArg ENNReal.toReal (measure_congr hAB)
      _ = μ.real S * μ.real T := ind i S T (e.measurableSet_image' hs) (e.measurableSet_image' ht)
      _ = _ := by simp only [Measure.real,e.comap_apply,S,T]
  radial := by
    rw [ae_iff,compactCircleSites_openEmbedding.measurableEmbedding.comap_apply]
    apply measure_mono_null _ (ae_iff.mp circ)
    rintro q ⟨p,hp,rfl⟩ hq
    exact hp (radial_of_finite_quad hq)

end
end ErdosPinnedDistances
