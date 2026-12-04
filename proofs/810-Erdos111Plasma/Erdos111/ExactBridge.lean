module

public import Erdos111.ExactDefs
public import Erdos111.Statement
public import Mathlib.Data.Sym.Card

/-! Compare the source's arbitrary subgraphs with the pinned induced subgraphs. -/

@[expose] public section

open SimpleGraph Filter Set

namespace Erdos111

private theorem bottom_bipartite (V : Type*) : (⊥ : SimpleGraph V).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun _ => 0) (by simp)⟩

private theorem bipartiteDistance_le_edge_count {V : Type*} (G : SimpleGraph V) :
    bipartiteDistance G ≤ G.edgeSet.ncard := by
  apply Nat.sInf_le
  refine ⟨⊥, bot_le, bottom_bipartite V, ?_⟩
  simp

private theorem bipartizationNumber_le_induce {V : Type*} {G : SimpleGraph V}
    (H : G.Subgraph) (hfinite : H.verts.Finite) :
    bipartizationNumber H ≤ bipartiteDistance (G.induce H.verts) := by
  classical
  let B := G.induce H.verts
  let _ : Finite H.verts := hfinite.to_subtype
  have hB : {k : ℕ | ∃ K : SimpleGraph H.verts, K ≤ B ∧ K.IsBipartite ∧
      (B.edgeSet \ K.edgeSet).ncard = k}.Nonempty :=
    ⟨_, ⊥, bot_le, bottom_bipartite _, rfl⟩
  obtain ⟨K, hKB, hK, hmin⟩ := Nat.sInf_mem hB
  change (B.edgeSet \ K.edgeSet).ncard = bipartiteDistance B at hmin
  let project : Sym2 H.verts → Sym2 V := Sym2.map Subtype.val
  let D := project '' (H.coe.edgeSet \ K.edgeSet)
  have hD : D ⊆ H.edgeSet := by
    rw [← H.image_coe_edgeSet_coe]
    exact Set.image_mono Set.sdiff_subset
  have hdel : (H.deleteEdges D).coe ≤ K := by
    intro a b hab
    rw [SimpleGraph.Subgraph.coe_adj, H.deleteEdges_adj] at hab
    by_contra hn
    apply hab.2
    exact ⟨s(a, b), ⟨hab.1, fun h => hn (K.mem_edgeSet.mp h)⟩, rfl⟩
  have hG : H.coe ≤ B := fun _ _ hab => H.adj_sub hab
  calc
    bipartizationNumber H ≤ D.ncard := Nat.sInf_le ⟨D, hD, rfl, hK.mono_left hdel⟩
    _ = (H.coe.edgeSet \ K.edgeSet).ncard :=
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
    _ ≤ (B.edgeSet \ K.edgeSet).ncard := by
      apply Set.ncard_le_ncard _ (Set.toFinite _)
      exact Set.sdiff_subset_sdiff (edgeSet_mono hG) (fun _ h => h)
    _ = bipartiteDistance B := hmin

/-- Every fixed-size ordinary subgraph is bounded by the pinned induced-subgraph supremum. -/
theorem h_le_hG {V : Type*} (G : SimpleGraph V) {n : ℕ} (hn : 0 < n) :
    h G n ≤ hG G n := by
  classical
  unfold h
  apply csSup_le'
  rintro k ⟨H, hf, hcard, rfl⟩
  apply (bipartizationNumber_le_induce H hf).trans
  apply le_csSup
  · refine ⟨(n + 1).choose 2, ?_⟩
    rintro k ⟨S, hS, rfl⟩
    have hfin : S.Finite := Set.finite_of_ncard_pos (hS.symm ▸ hn)
    let _ : Fintype S := hfin.fintype
    calc
      bipartiteDistance (G.induce S) ≤ (G.induce S).edgeSet.ncard :=
        bipartiteDistance_le_edge_count _
      _ ≤ Nat.card (Sym2 S) := Set.ncard_le_card _
      _ = (n + 1).choose 2 := by
        rw [Nat.card_eq_fintype_card, Sym2.card, ← Nat.card_eq_fintype_card,
          Nat.card_coe_set_eq, hS]
  · exact ⟨H.verts, hcard, rfl⟩

end Erdos111
