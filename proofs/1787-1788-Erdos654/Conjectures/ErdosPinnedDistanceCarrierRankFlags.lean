import Conjectures.ErdosPinnedDistanceCarrierFlags

/-! The limiting rank tie on a nearly full closed chain in the arbitrary-collinearity proof. -/

namespace ErdosPinnedDistances
open Finset Set Filter MeasureTheory
open scoped Topology
noncomputable section
open Classical

def strictRankOrder (p q : ℝ × ℝ) :=
  (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)

def allRanksStrict (r : Fin 4 → ℝ × ℝ) :=
  ∀ i j, i≠j → strictRankOrder (r i) (r j)

private theorem strictRankOrder.comparable {p q : ℝ × ℝ} (h : strictRankOrder p q) :
    p ≤ q ∨ q ≤ p := h.imp (fun h => ⟨h.1.le,h.2.le⟩) (fun h => ⟨h.1.le,h.2.le⟩)

/-- All six finite rank comparisons on a good quadruple cannot be strict orders in
one double sector. The rank coordinates may have been computed outside this node. -/
theorem good_sample_has_nonstrict_comparison {P : Finset Plane} {q : SamplePoint}
    (hq : q ∈ goodSamples P) (r : Plane → ℝ × ℝ) (E : Plane ≃ᵢ Plane)
    (sector : ∀ x ∈ P, ∀ y ∈ P, (r x ≤ r y ∨ r y ≤ r x) →
      |(E x) 1-(E y) 1| ≤ |(E x) 0-(E y) 0|) :
    ¬allRanksStrict (fun i => r (sampleCoord q i)) := by
  intro h
  let z := fun i => E (sampleCoord q i)
  have chain : HorizontalChain (Set.range z) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    apply sector _ (goodSamples_coord_mem hq i) _ (goodSamples_coord_mem hq j)
    by_cases eq : i=j
    · subst j; exact Or.inl le_rfl
    · exact (h i j eq).comparable
  have hg := (mem_filter.mp hq).2
  have h1 : dist (z 0) (z 1) = dist (z 0) (z 2) := by
    simpa [z,sampleCoord,E.dist_eq] using hg.equal_distances.1
  have h2 : dist (z 0) (z 1) = dist (z 0) (z 3) := by
    simpa [z,sampleCoord,E.dist_eq] using hg.equal_distances.2
  have coll := chain.equidistant_collision (Set.mem_range_self 0) (Set.mem_range_self 1)
    (Set.mem_range_self 2) (Set.mem_range_self 3) h1 h2
  rcases coll with h | h | h
  · exact hg.1 (E.injective h)
  · exact hg.2.1 (E.injective h)
  · exact hg.2.2.1 (E.injective h)

theorem isOpen_all_ranks_strict {X : Type*} [TopologicalSpace X] (r : X → Fin 4 → ℝ × ℝ)
    (hc : ∀ i, Continuous (fun x => r x i)) : IsOpen {x | allRanksStrict (r x)} := by
  have pairOp (i j : Fin 4) : IsOpen {x | strictRankOrder (r x i) (r x j)} :=
    ((isOpen_lt (hc i).fst (hc j).fst).inter (isOpen_lt (hc i).snd (hc j).snd)).union
    ((isOpen_lt (hc j).fst (hc i).fst).inter (isOpen_lt (hc j).snd (hc i).snd))
  simp only [allRanksStrict,ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => pairOp i j

/-- A limiting sample sitting on one coordinatewise chain has a side tie in at least
one rank whenever pin–base ranks are almost surely untied. -/
theorem weak_rank_chain_side_tie {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [HasOuterApproxClosed X] (r : X → Fin 4 → ℝ × ℝ) (hc : ∀ i, Continuous (fun z => r z i))
    (μ : ProbabilityMeasure X) (μn : ℕ → ProbabilityMeasure X) (weak : Tendsto μn atTop (𝓝 μ))
    (finite : ∀ n, ∀ᵐ z ∂(μn n : Measure X), ¬allRanksStrict (r z))
    (pin : ∀ᵐ z ∂(μ : Measure X), ∀ i : Fin 3, (r z 0).1 ≠ (r z i.succ).1 ∧
      (r z 0).2 ≠ (r z i.succ).2)
    (S : Set (ℝ × ℝ)) (hS : ∀ p ∈ S, ∀ q ∈ S, p ≤ q ∨ q ≤ p) :
    ∀ᵐ z ∂(μ : Measure X), (∀ i, r z i ∈ S) → ∃ i j : Fin 3, i ≠ j ∧
      ((r z i.succ).1 = (r z j.succ).1 ∨ (r z i.succ).2 = (r z j.succ).2) := by
  have zero (n : ℕ) : (μn n : Measure X) {z | allRanksStrict (r z)} = 0 := by simpa only [ae_iff,not_not] using finite n
  have lim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto weak (isOpen_all_ranks_strict r hc)
  have none : ∀ᵐ z ∂(μ : Measure X), ¬allRanksStrict (r z) := by
    simp only [ae_iff,not_not]
    change _ ≤ atTop.liminf (fun n => (μn n : Measure X) {z | allRanksStrict (r z)}) at lim
    simpa [zero] using lim
  filter_upwards [none,pin] with z hn hp
  intro hchain
  by_contra! untied
  apply hn
  intro i j hij
  have ne : (r z i).1 ≠ (r z j).1 ∧ (r z i).2 ≠ (r z j).2 := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => exact hp j
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ⟨(hp i).1.symm,(hp i).2.symm⟩
      | succ j => exact untied i j (fun e => hij (congrArg Fin.succ e))
  rcases hS _ (hchain i) _ (hchain j) with h | h
  · exact Or.inl ⟨lt_of_le_of_ne h.1 ne.1,lt_of_le_of_ne h.2 ne.2⟩
  · exact Or.inr ⟨lt_of_le_of_ne h.1 ne.1.symm,lt_of_le_of_ne h.2 ne.2.symm⟩

end
end ErdosPinnedDistances
