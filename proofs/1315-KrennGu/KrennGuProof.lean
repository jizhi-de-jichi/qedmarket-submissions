/-
Copyright 2026 Rishi Rajasekaran.
Released under Apache 2.0 license.
Adapted to the pinned Lake project as KrennGuProof.lean. See NOTICE.

The definitions in namespace `MonochromaticQuantumGraph` are copied verbatim from
`FormalConjectures/Paper/MonochromaticQuantumGraph.lean` in
https://github.com/google-deepmind/formal-conjectures at commit
f606af160664c5a10952e9a957b100a1cd45bbeb, Copyright 2026 The Formal Conjectures Authors,
licensed under the Apache License, Version 2.0.
-/

module

public import KrennGu.KrennConjecture

/-!
# Proof of the all-orders Krenn–Gu statement

`KrennConjecture.not_eqSystemN_three` proves the ternary case, for the definitions of the
statement. Restricting a `D`-colour solution to three colours gives the general case.
The two restriction lemmas are those of the Formal Conjectures file.
-/

@[expose] public section

namespace MonochromaticQuantumGraph

/-- Restricting the colours along `g` and applying a ring homomorphism `f` to the weights commutes
with the perfect-matching sum. -/
theorem pmSumListAux_map {α β : Type} [Semiring α] [Semiring β] (f : α →+* β) {N D D' : Nat}
    (g : Fin D → Fin D') (W : WeightsN N D' α) (ι : V N → Fin D) (n : Nat) (L : List (V N)) :
    pmSumListAux (fun e => f (W ⟨e.u, e.v, g e.i, g e.j⟩)) ι n L =
      f (pmSumListAux W (g ∘ ι) n L) := by
  induction n using Nat.twoStepInduction generalizing L with
  | zero => simp [pmSumListAux]
  | one => simp [pmSumListAux]
  | more n ih _ =>
    rcases L with _ | ⟨v, _ | ⟨u, vs⟩⟩
    · simp [pmSumListAux]
    · simp [pmSumListAux]
    · simp only [pmSumListAux, ih, map_list_sum, List.map_map, mkEdge, Function.comp_def, map_mul]

/-- A solution of the equation system stays a solution after restricting the colours along an
injective map and applying a ring homomorphism to the weights. -/
theorem EqSystemN.map {α β : Type} [Semiring α] [Semiring β] (f : α →+* β) {N D D' : Nat}
    {g : Fin D → Fin D'} (hg : g.Injective) {W : WeightsN N D' α} (hW : EqSystemN N D' W) :
    EqSystemN N D (fun e => f (W ⟨e.u, e.v, g e.i, g e.j⟩)) := by
  intro ι
  have h : allEqual (g ∘ ι) ↔ allEqual ι := by simp [allEqual, allEqualList, hg.eq_iff]
  rw [pmSumN, pmSumList, pmSumListAux_map, ← pmSumList, ← pmSumN, hW (g ∘ ι)]
  by_cases hι : allEqual ι <;> simp [hι, h]

/-- The ternary case: no complex solution with three colours for even `N ≥ 6`. -/
theorem eqSystem_no_solution_ge6_d3 {N : ℕ} (hN : 6 ≤ N) (heven : Even N) :
    ¬ ∃ W : WeightsN N 3 ℂ, EqSystemN N 3 W := by
  rintro ⟨W, hW⟩
  exact KrennAllOrders.KrennConjecture.not_eqSystemN_three hN heven W hW

/-- **Krenn–Gu conjecture, all even orders.** For every even $N \geq 6$ and every $D \geq 3$
there is no solution to the monochromatic quantum graph equation system over $\mathbb{C}$. -/
theorem eqSystem_no_solution_ge6_ge3 :
    ∀ N D : Nat, N ≥ 6 → Even N → D ≥ 3 →
      ¬ ∃ W : WeightsN N D ℂ, EqSystemN N D W := by
  rintro N D hN heven hD ⟨W, hW⟩
  exact eqSystem_no_solution_ge6_d3 hN heven
    ⟨_, hW.map (RingHom.id ℂ) (Fin.castLE_injective hD)⟩

end MonochromaticQuantumGraph
