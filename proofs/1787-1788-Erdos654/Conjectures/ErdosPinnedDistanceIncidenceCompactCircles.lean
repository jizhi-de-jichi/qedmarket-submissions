import Conjectures.ErdosPinnedDistanceIncidenceLocalizationDensity
import Conjectures.ErdosPinnedDistanceIncidenceWeightExtension

/-! Finite pin and base coordinates force all four limiting coordinates to be finite. -/

namespace ErdosPinnedDistances
open Set MeasureTheory Topology Filter
noncomputable section
open Classical

/-- Embed the four labeled sites coordinatewise in the one-point compactification. -/
def compactCircleSites (p : Fin 4 → Plane) (i : Fin 4) : OnePoint Plane := p i

theorem compactCircleSites_openEmbedding : Topology.IsOpenEmbedding compactCircleSites :=
  .piMap (fun _ : Fin 4 => OnePoint.isOpenEmbedding_coe)

/-- The common-radius relation allows coincidences in a limiting quadruple. -/
def radialSiteSet : Set (Fin 4 → Plane) :=
  {p | ∀ i : Fin 3, dist (p 0) (p (0:Fin 3).succ) = dist (p 0) (p i.succ)}

theorem radialSiteSet_closed : IsClosed radialSiteSet := by
  rw [radialSiteSet,ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_eq <;> fun_prop

/-- Testing with the continuous compactified localization weights preserves equality
across the three base labels, even at a point of the closure. -/
theorem compact_weight_radial {q : Fin 4 → OnePoint Plane}
    (hq : q ∈ closure (compactCircleSites '' radialSiteSet)) (a : Plane) {R τ : ℝ}
    (hR : 0 < R) (hτ : 0 < τ) (i j : Fin 3) :
    compactCarrierWeight a R τ carrierCut (q 0,q i.succ) =
      compactCarrierWeight a R τ carrierCut (q 0,q j.succ) := by
  let W := compactCarrierWeight a R τ carrierCut
  have hW : Continuous W := continuous_compactCarrierWeight a hR hτ carrierCut_continuous
    carrierCut_nonneg carrierCut_le_one fun _ h => carrierCut_zero h
  have he (k : Fin 3) : Continuous (fun z : Fin 4 → OnePoint Plane => W (z 0,z k.succ)) :=
    hW.comp ((continuous_apply _).prodMk (continuous_apply _))
  apply closure_minimal (t := {z : Fin 4 → OnePoint Plane | W (z 0,z i.succ) = W (z 0,z j.succ)})
    ?_ (isClosed_eq (he i) (he j)) hq
  rintro z ⟨p,hp,rfl⟩
  exact carrierWeight_radial ((hp i).symm.trans (hp j))

/-- On the common-radius closure, a finite pin and one finite base belong to a
fully finite limiting quadruple which still satisfies the three radius equations. -/
theorem all_finite_of_finite_pin_base {q : Fin 4 → OnePoint Plane}
    (hq : q ∈ closure (compactCircleSites '' radialSiteSet)) {i : Fin 3} {x y : Plane}
    (hp : q 0 = OnePoint.some x) (hb : q i.succ = OnePoint.some y) :
    ∃ p ∈ radialSiteSet, compactCircleSites p = q := by
  let R := dist x y + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have norm : compactCarrierWeight x R 4 carrierCut (q 0,q i.succ) = 1 := by
    rw [hp,hb]
    change Real.exp (-(dist x x / R))*carrierCut (dist x y/(4*R)) = 1
    rw [dist_self,zero_div,neg_zero,Real.exp_zero,one_mul,carrierCut_plateau]
    rw [div_le_iff₀ (by positivity)]
    dsimp [R]
    linarith [dist_nonneg (x := x) (y := y)]
  have bases (j : Fin 3) : ∃ z : Plane, q j.succ = OnePoint.some z := by
    have eq := compact_weight_radial hq x hR (show (0:ℝ) < 4 by norm_num) i j
    cases hj : q j.succ with
    | coe z => exact ⟨z,rfl⟩
    | infty =>
      rw [norm,hp,hj] at eq
      exact False.elim (one_ne_zero eq)
  have coords (j : Fin 4) : ∃ z : Plane, q j = OnePoint.some z :=
    Fin.cases ⟨x,hp⟩ bases j
  choose p hp' using coords
  have e : compactCircleSites p = q := funext fun j => (hp' j).symm
  refine ⟨p,?_,e⟩
  have mem : p ∈ compactCircleSites ⁻¹' closure (compactCircleSites '' radialSiteSet) := by
    change compactCircleSites p ∈ closure (compactCircleSites '' radialSiteSet)
    rwa [e]
  rwa [← compactCircleSites_openEmbedding.isEmbedding.closure_eq_preimage_closure_image,
    radialSiteSet_closed.closure_eq] at mem

end
end ErdosPinnedDistances
