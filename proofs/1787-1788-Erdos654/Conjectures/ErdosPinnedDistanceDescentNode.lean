import Conjectures.ErdosPinnedDistanceChainPayoff
import Conjectures.ErdosPinnedDistanceHullOrder
import Conjectures.ErdosPinnedDistanceNodeCompact
import Conjectures.ErdosPinnedDistanceCarrierPinLimit

/-! A positive-density subsequence of the original sites with inherited rank coordinates.
The interval width equals its density in the original sets. -/

namespace ErdosPinnedDistances
open HullSampling Finset Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
open Classical

variable {G : ℕ → Finset Plane} {hne : ∀ k, (G k).Nonempty}

def HullSampling.MarkedRoot.sites (root : MarkedRoot G hne) (j : ℕ) := G (root.subseq j)

def HullSampling.MarkedRoot.labels (root : MarkedRoot G hne) (j : ℕ) : Plane → RankSquare :=
  rankLabel _ root.frame.toLinearEquiv root.sector (root.generic (root.subseq j))

/-- All sets here are subsets of the original physical configurations. Each child may
pass to a subsequence while its sites retain their original two ranks. -/
structure ChainNode (root : MarkedRoot G hne) (U : Set RankSquare) where
  index : ℕ → ℕ
  increasing : StrictMono index
  sites : ℕ → Finset Plane
  subset : ∀ n, sites n ⊆ root.sites (index n)
  two : ∀ n, 2 ≤ (sites n).card
  near : NearExtremal sites
  width : ℝ
  pos : 0 < width
  density : Tendsto (fun n => ((sites n).card:ℝ)/(root.sites (index n)).card) atTop (𝓝 width)
  ranks : ProbabilityMeasure RankSquare
  rankLimit : Tendsto (fun n => empirical (sites n) (Finset.card_pos.mp (by have := two n; omega))
    (root.labels (index n))) atTop (𝓝 ranks)
  start : Fin 2 → ℝ
  uniform : ∀ i, (ranks : Measure RankSquare).map (rankCoord i) = uniformRankInterval (start i) width
  payoff : chainPayoff ranks root.chain U

theorem root_chain_node (root : MarkedRoot G hne) (hsize : ∀ n, 2 ≤ (G n).card)
    (near : NearExtremal G) {U : Set RankSquare} (hw : chainPayoff root.rankLaw root.chain U) :
    ∃ s : ChainNode root U, s.width = 1 := by
  let r : ChainNode root U := {
    index := id
    increasing := strictMono_id
    sites := root.sites
    subset := fun _ => le_rfl
    two := fun n => hsize (root.subseq n)
    near := near.subsequence root.strictMono.tendsto_atTop
    width := 1
    pos := zero_lt_one
    density := by
      convert (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))) using 1
      funext n
      exact div_self (by exact_mod_cast card_ne_zero.mpr (hne (root.subseq n)))
    ranks := root.rankLaw
    rankLimit := root.rank_limit
    start := fun _ => 0
    uniform := by
      intro i
      fin_cases i
      · exact congrArg (fun μ : ProbabilityMeasure ℝ => (μ : Measure ℝ)) root.uniform_fst
      · exact congrArg (fun μ : ProbabilityMeasure ℝ => (μ : Measure ℝ)) root.uniform_snd
    payoff := hw }
  exact ⟨r,rfl⟩

/-- The final contradiction only needs one good child at a time, for a finite number
of levels fixed by the initial rank law, the neighborhood and the uniform atom cap. -/
theorem no_infinite_width_descent (root : MarkedRoot G hne) {U : Set RankSquare} {r : ℝ}
    (hr : 0 < r) (init : ∃ s : ChainNode root U, s.width = 1)
    (step : ∀ s : ChainNode root U, ∃ t : ChainNode root U, t.width ≤ nodeCap*s.width)
    (stop : ∀ s : ChainNode root U, r ≤ s.width) : False := by
  have iter (k : ℕ) : ∃ s : ChainNode root U, s.width ≤ nodeCap^k := by
    induction k with
    | zero => obtain ⟨s,hs⟩ := init; exact ⟨s,by simp [hs]⟩
    | succ k ih =>
      obtain ⟨s,hs⟩ := ih
      obtain ⟨t,ht⟩ := step s
      exact ⟨t,ht.trans (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left hs nodeCap_mem.1.le)⟩
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one nodeCap_mem.1.le nodeCap_mem.2).eventually_lt_const hr).exists
  obtain ⟨s,hs⟩ := iter k
  exact hk.not_ge ((stop s).trans hs)

end
end ErdosPinnedDistances
