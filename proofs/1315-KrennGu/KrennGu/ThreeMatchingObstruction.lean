/-
Copyright (c) 2026 Rishi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import KrennGu.ChordObstruction
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# The three-perfect-matching obstruction

On more than four vertices, any family containing three labelled perfect
matchings admits a perfect matching with a nonconstant receiving colour word.
Shared physical edges are allowed: the no-mixed-matching assumption first
excludes them, and then the alternating-cycle and chord constructions apply.
-/

@[expose] public section

section MatchingTransport

/-! # Transporting matchings and recovering their receiving colour words -/

namespace KrennAllOrders.ThreeMatching

variable {V W C : Type}

/-- Relabel vertices of a matching through a bijection. -/
def Matching.map (M : Matching V) (e : V ≃ W) : Matching W where
  partner w := e (M.partner (e.symm w))
  partner_partner w := by simp only [Equiv.symm_apply_apply, M.partner_partner, Equiv.apply_symm_apply]
  partner_ne_self w := by
    intro h
    have : M.partner (e.symm w) = e.symm w := by simpa using congrArg e.symm h
    exact M.partner_ne_self _ this

@[simp] theorem Matching.map_partner (M : Matching V) (e : V ≃ W) (v : V) :
    (M.map e).partner (e v) = e (M.partner v) := by
  simp only [Matching.map, Equiv.symm_apply_apply]

theorem Realizes.map {colours : C → Matching V} {word : V → C} {M : Matching V}
    (h : Realizes colours word M) (e : V ≃ W) :
    Realizes (fun c => (colours c).map e) (word ∘ e.symm) (M.map e) := by
  intro w
  obtain ⟨v, rfl⟩ := e.surjective w
  simpa only [Function.comp_apply, Equiv.symm_apply_apply, Matching.map_partner] using
    And.intro (congrArg e (h v).1) (h v).2

theorem HasMixedMatching.map {colours : C → Matching V}
    (h : HasMixedMatching colours) (e : V ≃ W) :
    HasMixedMatching (fun c => (colours c).map e) := by
  obtain ⟨M, word, hreal, v, w, hne⟩ := h
  refine ⟨M.map e, word ∘ e.symm, hreal.map e, e v, e w, ?_⟩
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hne

/-- A matching assembled from edge-disjoint colour matchings has a consistent receiving word. -/
theorem exists_realizes_of_partner_cover (colours : C → Matching V) (M : Matching V)
    (hdisjoint : ∀ v, Function.Injective (fun c => (colours c).partner v))
    (hcover : ∀ v, ∃ c, M.partner v = (colours c).partner v) :
    ∃ word : V → C, Realizes colours word M := by
  classical
  choose word hword using hcover
  refine ⟨word, fun v => ⟨hword v, ?_⟩⟩
  apply hdisjoint (M.partner v)
  change (colours (word (M.partner v))).partner (M.partner v) =
    (colours (word v)).partner (M.partner v)
  rw [← hword (M.partner v), M.partner_partner]
  rw [hword v, (colours (word v)).partner_partner]

/-- Two differently coloured edges in such an assembled matching certify a mixed word. -/
theorem hasMixedMatching_of_partner_cover (colours : C → Matching V) (M : Matching V)
    (hdisjoint : ∀ v, Function.Injective (fun c => (colours c).partner v))
    (hcover : ∀ v, ∃ c, M.partner v = (colours c).partner v)
    {a b : C} (hab : a ≠ b) {v w : V}
    (ha : M.partner v = (colours a).partner v)
    (hb : M.partner w = (colours b).partner w) :
    HasMixedMatching colours := by
  obtain ⟨word, hreal⟩ := exists_realizes_of_partner_cover colours M hdisjoint hcover
  have hva : word v = a := hdisjoint v ((hreal v).1.symm.trans ha)
  have hwb : word w = b := hdisjoint w ((hreal w).1.symm.trans hb)
  refine ⟨M, word, hreal, v, w, ?_⟩
  simpa only [hva, hwb] using hab

end KrennAllOrders.ThreeMatching

end MatchingTransport

section CycleCoordinates

/-! # Cyclic coordinates for the final matching obstruction -/

namespace KrennAllOrders.ThreeMatching

variable {V C : Type} [Fintype V]

/-- A spanning cycle gives bijective cyclic coordinates, preserving each cycle edge. -/
theorem exists_cycle_equiv_of_spanning {G : SimpleGraph V}
    (hcard : 2 < Fintype.card V) {p : V} (walk : G.Walk p p)
    (hcycle : walk.IsCycle) (hspan : ∀ v, v ∈ walk.support) :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ i j,
      (SimpleGraph.cycleGraph (Fintype.card V)).Adj i j → G.Adj (e i) (e j) := by
  classical
  have htail : walk.tail.IsHamiltonian := by
    apply hcycle.isPath_tail.isHamiltonian_of_mem
    intro v
    by_cases hv : v = p
    · subst v
      exact walk.tail.end_mem_support
    · have hmem := hspan v
      rw [← SimpleGraph.Walk.cons_support_tail hcycle.not_nil] at hmem
      exact (List.mem_cons.mp hmem).resolve_left hv
  have hh : walk.IsHamiltonianCycle := ⟨hcycle, htail⟩
  obtain ⟨copy⟩ := (SimpleGraph.cycleGraph_isContained_iff hcard).mpr
    ⟨p, walk, hcycle, hh.length_eq⟩
  have hbij : Function.Bijective copy := by
    exact ⟨copy.injective, copy.injective.surjective_of_finite
      (Fintype.equivFin V).symm⟩
  exact ⟨Equiv.ofBijective copy hbij, fun _ _ h => copy.toHom.map_rel h⟩

/-- The no-mixed-matching assumption provides the cyclic coordinates used in the chord proof. -/
theorem exists_cycle_equiv_of_no_mixed (colours : C → Matching V)
    (hcard : 2 < Fintype.card V) (hno : ¬ HasMixedMatching colours)
    {a b : C} (hab : a ≠ b) (p : V) :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ i j,
      (SimpleGraph.cycleGraph (Fintype.card V)).Adj i j →
        (pairGraph colours a b).Adj (e i) (e j) := by
  obtain ⟨walk, hcycle, hspan⟩ := exists_spanning_cycle_of_no_mixed colours hcard hno hab p
  exact exists_cycle_equiv_of_spanning hcard walk hcycle hspan

end KrennAllOrders.ThreeMatching

end CycleCoordinates

namespace KrennAllOrders.ThreeMatching

variable {V C : Type} [Fintype V]

/-- Three distinct colour labels always admit a mixed perfect matching once the
vertex set has more than four vertices. Evenness follows from any one matching. -/
theorem hasMixedMatching_of_three_colours (colours : C → Matching V)
    (hcard : 4 < Fintype.card V) {a b c : C}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    HasMixedMatching colours := by
  classical
  by_contra hno
  have htwo : 2 < Fintype.card V := by omega
  have hdisjoint := colour_partner_injective_of_no_mixed colours htwo hno
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨n, hsize⟩ : ∃ n : ℕ, Fintype.card V = n + 2 :=
    ⟨Fintype.card V - 2, by omega⟩
  have heven : (n + 2) % 2 = 0 := by
    simpa only [hsize, Nat.even_iff] using (colours a).even_card
  have hbig : 4 < n + 2 := by omega
  obtain ⟨e, he⟩ : ∃ e : Fin (n + 2) ≃ V, ∀ i j,
      (SimpleGraph.cycleGraph (n + 2)).Adj i j →
        (pairGraph colours a b).Adj (e i) (e j) := by
    have hequiv := exists_cycle_equiv_of_no_mixed colours htwo hno hab p
    rw [hsize] at hequiv
    exact hequiv
  let H := (colours c).map e.symm
  obtain ⟨M, hcover, ⟨u, hu⟩, ⟨v, hv⟩⟩ :=
    Chord.exists_hybrid_matching H heven hbig
  let N := M.map e
  have hH (i : Fin (n + 2)) : e (H.partner i) = (colours c).partner (e i) := by
    simp only [H, Matching.map, Equiv.symm_symm, Equiv.apply_symm_apply]
  have hcoverN : ∀ w, ∃ k, N.partner w = (colours k).partner w := by
    intro w
    obtain ⟨i, rfl⟩ := e.surjective w
    change (∃ k, (M.map e).partner (e i) = (colours k).partner (e i))
    rw [Matching.map_partner]
    rcases hcover i with hi | hi
    · exact ⟨c, (congrArg e hi).trans (hH i)⟩
    · have hedge := he i (M.partner i) hi
      change (colours a).partner (e i) = e (M.partner i) ∨
        (colours b).partner (e i) = e (M.partner i) at hedge
      rcases hedge with ha | hb
      · exact ⟨a, ha.symm⟩
      · exact ⟨b, hb.symm⟩
  have hc : N.partner (e u) = (colours c).partner (e u) := by
    change (M.map e).partner (e u) = _
    rw [Matching.map_partner, hu, hH]
  have hedge := he v (M.partner v) hv
  change (colours a).partner (e v) = e (M.partner v) ∨
    (colours b).partner (e v) = e (M.partner v) at hedge
  rcases hedge with ha | hb
  · have hNa : N.partner (e v) = (colours a).partner (e v) := by
      exact (Matching.map_partner M e v).trans ha.symm
    exact hno (hasMixedMatching_of_partner_cover colours N hdisjoint hcoverN hac.symm hc hNa)
  · have hNb : N.partner (e v) = (colours b).partner (e v) := by
      exact (Matching.map_partner M e v).trans hb.symm
    exact hno (hasMixedMatching_of_partner_cover colours N hdisjoint hcoverN hbc.symm hc hNb)

/-- The usual three-colour form of the obstruction. -/
theorem hasMixedMatching_three (colours : Fin 3 → Matching V)
    (hcard : 4 < Fintype.card V) : HasMixedMatching colours :=
  hasMixedMatching_of_three_colours colours hcard
    (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

/-- A family with no mixed perfect matching on more than four vertices has at most
two colour labels. The statement needs no finite enumeration of the colour type. -/
theorem colour_eq_of_no_mixed (colours : C → Matching V)
    (hcard : 4 < Fintype.card V) (hno : ¬HasMixedMatching colours)
    {a b : C} (hab : a ≠ b) (c : C) : c = a ∨ c = b := by
  by_contra h
  have hca : c ≠ a := fun hca => h (Or.inl hca)
  have hcb : c ≠ b := fun hcb => h (Or.inr hcb)
  exact hno (hasMixedMatching_of_three_colours colours hcard hab hca.symm hcb.symm)

end KrennAllOrders.ThreeMatching
