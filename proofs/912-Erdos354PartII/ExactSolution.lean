module

public import Erdos354PartIIFC

/-! Port the affirmative solution to the pinned statement. -/

@[expose] public section

namespace Erdos354

open Filter
open scoped Topology

theorem erdos_354.parts.ii :
    ∃ γ ∈ Set.Ioo (1 : ℝ) 2, ∀ᵉ (α > 0) (β > 0), Irrational (α / β) →
      IsAddCompleteNatSeq' (FloorMultiples.interleave α β γ) :=
  Erdos354PartIIProof.erdos_354_part_ii_solved.mp trivial

end Erdos354
