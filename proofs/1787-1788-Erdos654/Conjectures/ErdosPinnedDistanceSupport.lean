import Conjectures.ErdosPinnedDistanceLimit
import Conjectures.ErdosPinnedDistanceParaboloid

/-! The critical point identity from the whitened paraboloid lift suffices for the
contradiction, including singularities of the quartic critical equations. -/

namespace ErdosPinnedDistances
open MeasureTheory
noncomputable section
open Classical

def coordinates (p : Plane) : ℝ × ℝ := (p 0,p 1)

private theorem coordinates_injective : Function.Injective coordinates := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem LimitLaw.normality_impossible {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure Plane} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Z : Fin 4 → Ω → Plane} (H : LimitLaw μ ν Z) (hK : ν.support.Nontrivial)
    {a b c d e f l m n : ℝ} (hf : f ≠ 0)
    (hn : ∀ p ∈ ν.support, coordinates p ∈ normalSet a b c d e f l m n) : False := by
  by_cases hfin : ν.support.Finite
  · exact H.finite_support_impossible hfin hK
  rcases normalSet_finite_or_circle a b c d e f l m n hf with h | ⟨o,s,h⟩
  · exact hfin ((h.preimage coordinates_injective.injOn).subset (fun p hp => hn p hp))
  let center : Plane := (WithLp.toLp 2 ![o.1,o.2])
  have hcenter : coordinates center = o := by cases o; rfl
  apply H.infinite_circle_support_impossible hfin center (Real.sqrt s)
  intro z hz
  rcases h _ (hn z hz) with he | he
  · exact Or.inl (coordinates_injective (he.trans hcenter.symm))
  · right
    have hsq : dist z center ^ 2 = s := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp only [Real.dist_eq,sq_abs]
      change (z 0-o.1)^2 + (z 1-o.2)^2 = s
      exact he
    exact hsq ▸ (Real.sqrt_sq dist_nonneg).symm

end
end ErdosPinnedDistances
