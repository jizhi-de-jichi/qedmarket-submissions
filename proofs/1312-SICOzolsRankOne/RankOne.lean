/-
Copyright (c) 2026 Maris Ozols. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maris Ozols
-/
import SICs.Principal.Construction.Existence

namespace SIC

/-- In every dimension d ≥ 1, there are d² distinct rank-one Hermitian projectors with
Tr(P(p)P(q)) = 1/(d + 1) for p ≠ q. The construction is Weyl–Heisenberg covariant. Follows
from `exists_rankOneFiducial`, the covariant form of
[AFK25, Conjecture 1.3, `conj:zauner`]. -/
theorem exists_SIC (d : ℕ) (hd : d ≥ 1) :
    ∃ P : Fin d × Fin d → Matrix (Fin d) (Fin d) ℂ,
      (∀ p, (P p).conjTranspose = P p ∧ (P p) ^ 2 = P p ∧ (P p).rank = 1) ∧
      (∀ p q, p ≠ q → (P p * P q).trace = 1 / ((d : ℂ) + 1)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨P, hP⟩ := exists_rankOneFiducial d (by omega)
  refine ⟨WHCovariantFamily P, ?_, ?_⟩
  · intro p
    have hp := hP.isRSIC.isRankRHProjector p
    exact ⟨hp.isHProjector.hermitian.eq, hp.isHProjector.idempotent, hp.rank_eq⟩
  · intro p q hpq
    by_cases hd1 : d = 1
    · subst d
      exact (hpq (Subsingleton.elim _ _)).elim
    · have htrace := rsic_trace_formula 1 (by omega) _ hP.isRSIC p q
      simp only [ite_eq_right hpq] at htrace
      push_cast at htrace
      rw [htrace]
      have hminus : (d : ℂ) - 1 ≠ 0 := by
        exact sub_ne_zero.mpr (by exact_mod_cast hd1)
      rw [show (d : ℂ) ^ 2 - 1 = ((d : ℂ) - 1) * ((d : ℂ) + 1) by ring]
      simpa using mul_div_mul_left (1 : ℂ) ((d : ℂ) + 1) hminus

end SIC
