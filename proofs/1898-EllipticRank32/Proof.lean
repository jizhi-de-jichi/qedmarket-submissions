import CurveArithmetic
import PinnedDefs
import LiteralCertificate
import ECCompute.MainTheorem
import EllipticCurves.MordellWeil
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace EllipticCurveRank

open ICARM6782

/-- The reduced short model of the curve found by Elkies, Klagsbrun and Li. -/
def curve6782 : RatEllipticCurve :=
  ⟨shortA, shortB, fun p hp => short_reduced p hp.two_le, short_discriminant_ne_zero⟩

private theorem curve6782_hasRankGE : ECCompute.HasRankGE curve6782.toWeierstrass 32 := by
  exact ECCompute.hasRankGE_of_certificate
    (a₁ := 0) (a₂ := 0) (a₃ := 0) (a₄ := shortA) (a₆ := shortB)
    certificate curve6782.toWeierstrass rfl rfl rfl rfl certificate_valid

namespace RatEllipticCurve

theorem exists_rank_ge_thirtytwo : ∃ E : RatEllipticCurve, 32 ≤ E.rank := by
  refine ⟨curve6782, ?_⟩
  obtain ⟨H, _, hH⟩ := curve6782_hasRankGE
  letI : Module.Finite ℤ curve6782.toWeierstrass.Point :=
    Module.Finite.iff_addGroup_fg.mpr
      (WeierstrassCurve.Affine.fg_point_of_numberField (W := curve6782.toWeierstrass))
  exact hH.trans (LinearMap.finrank_le_finrank_of_injective (f := H.subtype) H.subtype_injective)

end RatEllipticCurve
end EllipticCurveRank
