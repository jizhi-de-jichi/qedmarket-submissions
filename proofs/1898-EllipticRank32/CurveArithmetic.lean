import Init
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.RCases

namespace EllipticCurveRank.ICARM6782

def shortA : Int := -2940321181230957824087681442249505796031566998295542007857791262452
def shortB : Int := 1954864909885217262510180889463959421027120900945447539640392457501157022971164867092403008612299204

theorem short_discriminant_ne_zero : 4 * shortA ^ 3 + 27 * shortB ^ 2 ≠ 0 := by
  decide

/-- No integral scaling by an integer at least two preserves integrality. -/
theorem short_reduced (p : Nat) (hp : 2 ≤ p) :
    ¬ ((p ^ 4 : Int) ∣ shortA ∧ (p ^ 6 : Int) ∣ shortB) := by
  rintro ⟨ha, hb⟩
  have ha' : p ^ 4 ∣ shortA.natAbs := by
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr ha
  have hb' : p ^ 6 ∣ shortB.natAbs := by
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hb
  have hg : Nat.gcd shortA.natAbs shortB.natAbs = 108 := by decide
  have hdiv : p ^ 4 ∣ 108 := by
    rw [← hg]
    exact Nat.dvd_gcd ha' (Nat.dvd_trans (Nat.pow_dvd_pow p (by decide : 4 ≤ 6)) hb')
  have hpow : p ^ 4 ≤ 108 := Nat.le_of_dvd (by decide) hdiv
  have hsmall : p ≤ 3 := by
    by_cases hfour : 4 ≤ p
    · have hlarge : 4 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hfour 4
      omega
    · omega
  have hcases : p = 2 ∨ p = 3 := by omega
  rcases hcases with rfl | rfl
  · exact (by decide : ¬ 2 ^ 4 ∣ (108 : Nat)) hdiv
  · exact (by decide : ¬ 3 ^ 4 ∣ (108 : Nat)) hdiv

end EllipticCurveRank.ICARM6782
