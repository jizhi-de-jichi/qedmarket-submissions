module

public import Erdos111.FinalAssembly
public import Erdos111.ExactBridge

/-!
# Proof of Erdős Problem 111: bipartizing finite subgraphs of uncountably chromatic graphs

Comparator checks the three theorems in this module against the Mathlib-only
statements in `Challenge.lean`.
-/

@[expose] public section

open Filter
open scoped Cardinal

universe u

namespace Erdos111

/-- A graph in which every finite subgraph on `m` vertices can be made bipartite by
deleting at most `C m` edges has countable chromatic number. -/
theorem countably_colorable_of_linear {V : Type u} (G : SimpleGraph V) (C : ℝ)
    (hC : ∀ H : G.Subgraph, H.verts.Finite →
      (bipartizationNumber H : ℝ) ≤ C * H.verts.ncard) :
    Nonempty (G.Coloring ℕ) :=
  countably_colorable_of_linear_proved G C hC

/-- `h G n / n → ∞` for every graph `G` that is not countably colorable. -/
theorem tendsto_of_not_countably_colorable {V : Type u} (G : SimpleGraph V)
    (hG : IsEmpty (G.Coloring ℕ)) :
    Tendsto (fun n : ℕ => (h G n : ℝ) / n) atTop atTop :=
  tendsto_of_not_countably_colorable_proved G hG

/-- Erdős Problem 111: `h G n / n → ∞` for every graph `G` of chromatic number `ℵ₁`. -/
theorem plasma_erdos_111 {V : Type u} (G : SimpleGraph V) (hG : chromaticCardinal G = ℵ₁) :
    Tendsto (fun n : ℕ => (h G n : ℝ) / n) atTop atTop :=
  erdos_111_proved G hG

/-- Every graph with chromatic cardinal `ℵ₁` has the pinned superlinear bound. -/
theorem erdos_111 :
    ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
      Tendsto (fun n : ℕ => (hG G n : ℝ) / n) atTop atTop := by
  intro V G hχ
  have hχ' : Erdos111.chromaticCardinal G = ℵ₁ := by
    simpa [Erdos111.chromaticCardinal, SimpleGraph.chromaticCardinal] using hχ
  have hlimit := plasma_erdos_111 G hχ'
  apply tendsto_atTop_mono' atTop _ hlimit
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hbound : (h G n : ℝ) ≤ (hG G n : ℝ) := by
    exact_mod_cast h_le_hG G hn
  exact div_le_div_of_nonneg_right hbound (Nat.cast_nonneg n)

end Erdos111
