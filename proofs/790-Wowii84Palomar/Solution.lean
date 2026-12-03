module

public import Wowii84.Main

/-!
# Solution: Written on the Wall II, Conjecture 84

Supplies the proof of `WrittenOnTheWallII.GraphConjecture84.conjecture84` stated in
`Challenge.lean`. `SimpleGraph.largestInducedTreeSize` comes from
`Wowii84.LargestInducedTree` (identical to the Challenge definition); the proof is
`conjecture84_proof` in `Wowii84/Main.lean`.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture84

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- **WOWII Conjecture 84.** For a finite simple connected graph `G` with positive minimum
degree, `tree(G) ≥ 2 · rad(G) / δ(G)`. -/
theorem conjecture84 (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hδ : 0 < G.minDegree) :
    2 * (G.radius.toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) :=
  conjecture84_proof G h hδ

end WrittenOnTheWallII.GraphConjecture84
