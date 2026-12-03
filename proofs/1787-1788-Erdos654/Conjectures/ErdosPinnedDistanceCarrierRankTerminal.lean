import Conjectures.ErdosPinnedDistanceCarrierCollisionLimit
import Conjectures.ErdosPinnedDistanceCarrierPinLimit
import Conjectures.ErdosPinnedDistanceCarrierRankFlags
import Conjectures.ErdosPinnedDistanceHullRootRanks

/-! The high-mass rank-chain obstruction for inherited sector ranks. -/

namespace ErdosPinnedDistances
open Finset MeasureTheory Filter HullSampling
open scoped Topology BoundedContinuousFunction
noncomputable section
open Classical

def realRank (x : RankSquare) : ℝ × ℝ := (x.1,x.2)

private theorem realRank_continuous : Continuous realRank :=
  (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)

private def rankTie : Set (RankSquare × RankSquare) := {z | z.1.1=z.2.1 ∨ z.1.2=z.2.2}

private theorem rankTie_closed : IsClosed rankTie :=
  (isClosed_eq (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)).union
    (isClosed_eq (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd))

private theorem rankTie_null (μ : ProbabilityMeasure RankSquare)
    (h₁ : ∀ t : ↥(Set.Icc (0:ℝ) 1), (μ:Measure RankSquare) {x | x.1=t}=0)
    (h₂ : ∀ t : ↥(Set.Icc (0:ℝ) 1), (μ:Measure RankSquare) {x | x.2=t}=0) :
    ((μ:Measure RankSquare).prod μ) rankTie = 0 := by
  rw [Measure.prod_apply rankTie_closed.measurableSet]
  apply lintegral_eq_zero_of_ae_eq_zero; apply ae_of_all; intro x
  have eq : Prod.mk x ⁻¹' rankTie = {y : RankSquare | y.1=x.1} ∪ {y | y.2=x.2} := by
    ext y; simp [rankTie,eq_comm]
  change (μ:Measure RankSquare) (Prod.mk x ⁻¹' rankTie)=0
  rw [eq]; exact measure_union_null (h₁ _) (h₂ _)

/-- No near-extremal sequence can have an inherited rank law with continuous
marginals and more than 99.99% of its mass on one coordinatewise chain. -/
theorem no_dense_rank_chain {P : ℕ → Finset Plane} (near : NearExtremal P)
    (hne : ∀ n, (P n).Nonempty) (hgn : ∀ n, (goodSamples (P n)).Nonempty)
    (g : ℕ → Plane → RankSquare) (μ : ProbabilityMeasure RankSquare)
    (weak : Tendsto (fun n => empirical (P n) (hne n) (g n)) atTop (𝓝 μ))
    (h₁ : ∀ t : ↥(Set.Icc (0:ℝ) 1), (μ:Measure RankSquare) {x | x.1=t}=0)
    (h₂ : ∀ t : ↥(Set.Icc (0:ℝ) 1), (μ:Measure RankSquare) {x | x.2=t}=0)
    (frame : ℕ → Plane ≃ᵢ Plane)
    (sector : ∀ n, ∀ x ∈ P n, ∀ y ∈ P n, (g n x ≤ g n y ∨ g n y ≤ g n x) →
      |(frame n x) 1-(frame n y) 1| ≤ |(frame n x) 0-(frame n y) 0|)
    {H : Set RankSquare} (hH : MeasurableSet H)
    (chain : ∀ x ∈ H, ∀ y ∈ H, x ≤ y ∨ y ≤ x)
    (density : (μ:Measure RankSquare).real Hᶜ ≤ 1/10000) : False := by
  obtain ⟨φ,ν,hφ,hw,ind⟩ := extract_good_attached_law near hne hgn g μ weak
  let Q := Fin 4 → RankSquare
  let qn n := empirical (goodSamples (P (φ n))) (hgn (φ n)) (fun q i => g (φ n) (sampleCoord q i))
  let r (q : Q) (i : Fin 4) := realRank (q i)
  have hc i : Continuous (fun q : Q => r q i) := realRank_continuous.comp (continuous_apply i)
  have rad n : ∀ᵐ q ∂(qn n:Measure Q), ¬allRanksStrict (r q) := by
    apply empirical_ae; intro q hq
    exact good_sample_has_nonstrict_comparison hq (fun x => realRank (g (φ n) x)) (frame (φ n)) (sector (φ n))
  have null := rankTie_null μ h₁ h₂
  have none : ∀ᵐ z ∂((μ:Measure RankSquare).prod μ), z ∉ rankTie := by
    rw [ae_iff]; simpa only [not_not,Set.ofPred_mem_eq] using null
  have pin : ∀ᵐ q ∂(ν:Measure Q), ∀ i : Fin 3, (r q 0).1 ≠ (r q i.succ).1 ∧ (r q 0).2 ≠ (r q i.succ).2 := by
    rw [ae_all_iff]; intro i
    filter_upwards [(ind i).quasiMeasurePreserving.ae none] with q hq
    exact ⟨fun e => hq (Or.inl (Subtype.ext e)),fun e => hq (Or.inr (Subtype.ext e))⟩
  have hc' : ∀ p ∈ realRank '' H, ∀ q ∈ realRank '' H, p ≤ q ∨ q ≤ p := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩; exact chain p hp q hq
  have tied := weak_rank_chain_side_tie r hc ν qn hw rad pin _ hc'
  have all : ∀ᵐ q ∂(ν:Measure Q), (∀ i, q i ∈ H) → someBaseSide rankTie q := by
    filter_upwards [tied] with q hq; intro h
    obtain ⟨i,j,hne',he⟩ := hq (fun i => Set.mem_image_of_mem _ (h i))
    have symm {a b : RankSquare} (hb : (a,b) ∈ rankTie) : (b,a) ∈ rankTie := hb.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
    have mem : (q i.succ,q j.succ) ∈ rankTie := he.elim (fun e => Or.inl (Subtype.ext e)) (fun e => Or.inr (Subtype.ext e))
    fin_cases i <;> fin_cases j <;> first
      | exact (hne' rfl).elim | exact Or.inl mem | exact Or.inr (Or.inl mem) | exact Or.inr (Or.inr mem)
      | exact Or.inl (symm mem) | exact Or.inr (Or.inl (symm mem)) | exact Or.inr (Or.inr (symm mem))
  have marg (i : Fin 4) : MeasurePreserving (fun q : Q => q i) (ν:Measure Q) (μ:Measure RankSquare) := by
    cases i using Fin.cases with
    | zero => exact measurePreserving_fst.comp (ind 0)
    | succ j => exact measurePreserving_snd.comp (ind j)
  let bad (i : Fin 4) := {q : Q | q i ∉ H}
  have mBad i : MeasurableSet (bad i) := (hH.compl.preimage (measurable_pi_apply i))
  have bound : (ν:Measure Q).real {q | ¬ someBaseSide rankTie q} ≤ 4*(μ:Measure RankSquare).real Hᶜ := by
    have incl : {q : Q | ¬ someBaseSide rankTie q} ≤ᵐ[(ν:Measure Q)] ⋃ i, bad i := by
      filter_upwards [all] with q hq hmiss
      by_contra hnone
      exact hmiss (hq (fun i => by by_contra hi; exact hnone (Set.mem_iUnion.mpr ⟨i,hi⟩)))
    have rhs (i) : (ν:Measure Q).real (bad i) = (μ:Measure RankSquare).real Hᶜ := by
      exact congrArg ENNReal.toReal ((marg i).measure_preimage hH.compl.nullMeasurableSet)
    calc
      _ ≤ (ν:Measure Q).real (⋃ i, bad i) := ENNReal.toReal_mono (by finiteness) (measure_mono_ae incl)
      _ ≤ ∑ i, (ν:Measure Q).real (bad i) := measureReal_iUnion_fintype_le _
      _ = _ := by simp [rhs]
  let coord (i : Fin 4) : C(Q,RankSquare) := ⟨fun q => q i,continuous_apply i⟩
  apply terminal_collision_obstruction (near.subsequence hφ.tendsto_atTop) (fun n => hne (φ n)) (fun n => hgn (φ n))
    (fun n => g (φ n)) (fun n q i => g (φ n) (sampleCoord q i)) coord (fun _ _ _ _ => rfl) μ ν
    (weak.comp hφ.tendsto_atTop) hw rankTie rankTie_closed null (BoundedContinuousFunction.const Q 1) (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun _ _ _ => 1) (fun _ _ _ => zero_le_one) (fun _ _ _ => le_rfl) (by intros; norm_num) (fun _ _ _ => rfl)
  · change 0 < ∫ _q, (1:ℝ) ∂(ν:Measure Q); simp
  · have eq : (fun q : Q => if someBaseSide rankTie (fun i => coord i q) then (0:ℝ) else 1) =
        Set.indicator {q | ¬ someBaseSide rankTie q} (fun _ => (1:ℝ)) := by
      funext q; by_cases h : someBaseSide rankTie q <;> simp [coord,h]
    have meas : MeasurableSet {q : Q | ¬ someBaseSide rankTie q} := by
      apply MeasurableSet.compl (s := {q : Q | someBaseSide rankTie q})
      have pairClosed (i j : Fin 4) : IsClosed {q : Q | (q i,q j) ∈ rankTie} :=
        rankTie_closed.preimage ((continuous_apply i).prodMk (continuous_apply j))
      exact ((pairClosed 1 2).union ((pairClosed 1 3).union (pairClosed 2 3))).measurableSet
    change (∫ q, (if someBaseSide rankTie (fun i => coord i q) then (0:ℝ) else 1) ∂(ν:Measure Q)) < (∫ _q, (1:ℝ) ∂(ν:Measure Q))/1000
    rw [eq,integral_indicator meas]
    simp [Measure.real_def,integral_const]
    rw [← one_div]
    change (ν:Measure Q).real {q | ¬ someBaseSide rankTie q} < 1/1000
    linarith only [bound,density]

end
end ErdosPinnedDistances
