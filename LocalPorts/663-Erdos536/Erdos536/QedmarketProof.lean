-- Adapted for this Lean port. See the project documentation for source credits.
import Erdos536.QuadraticPrimeBandRootMassFinal
import Erdos536.StatementEquivalence

namespace Erdos536

open Finset Nat Filter

theorem erdos_536 :
    ∀ᵉ (ε > (0: ℝ)), ∀ᶠ N in atTop,
    ∀ (A : Finset ℕ), A ⊆ Icc 1 N → (ε * (N : ℝ)) ≤ (A.card : ℝ) →
    ∃ᵉ  (a ∈ A) (b ∈ A) (c ∈ A),
    # {a, b, c} = 3 ∧ a.lcm b = b.lcm c ∧ b.lcm c = a.lcm c :=
  mainTheorem_iff_positiveDensity.mp erdos536_mainTheorem

#print axioms erdos_536

end Erdos536
