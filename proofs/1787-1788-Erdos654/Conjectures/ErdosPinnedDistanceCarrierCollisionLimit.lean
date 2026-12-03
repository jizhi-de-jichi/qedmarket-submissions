import Conjectures.ErdosPinnedDistanceCarrierTerminalScale
import Conjectures.ErdosPinnedDistanceCarrierSideTests
import Conjectures.ErdosPinnedDistanceIncidenceLowLimit

/-! A positive limiting weight cannot concentrate on a closed independent-null
base-pair event. This transfers both graph collisions and either rank-coordinate tie. -/

namespace ErdosPinnedDistances
open Finset MeasureTheory Filter
open scoped Topology NNReal BoundedContinuousFunction
noncomputable section
open Classical

def someBaseSide {X : Type*} (E : Set (X × X)) (q : Fin 4 → X) :=
  (q 1,q 2) ∈ E ∨ (q 1,q 3) ∈ E ∨ (q 2,q 3) ∈ E

private theorem pair_event_test {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {E : Set X}
    (hE : IsClosed E) (null : μ E=0) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧ (∀ x ∈ E, f x = 1) ∧ ∫ x, f x ∂μ < ε := by
  let d (n : ℕ) : ℝ := 1/(n+1)
  have pos n : 0 < d n := by dsimp [d]; positivity
  have lim := tendsto_integral_thickenedIndicator_of_isClosed μ hE pos tendsto_one_div_add_atTop_nhds_zero_nat
  have zero : μ.real E = 0 := by simp [Measure.real_def,null]
  obtain ⟨n,hn⟩ := (lim.eventually_lt_const (zero ▸ hε)).exists
  let f := thickenedIndicator (pos n) E
  have le (x : X) : ((f x:ℝ≥0):ℝ) ≤ 1 := by exact_mod_cast thickenedIndicator_le_one (pos n) E x
  exact ⟨BoundedContinuousFunction.mkOfBound ⟨fun x => (f x:ℝ),NNReal.continuous_coe.comp f.continuous⟩
    1 (fun x y => by change dist (f x:ℝ) (f y:ℝ) ≤ 1; rw [Real.dist_eq,abs_le]; constructor <;> linarith [le x,le y,NNReal.coe_nonneg (f x),NNReal.coe_nonneg (f y)]),
    fun x => NNReal.coe_nonneg _,le,fun x hx => by change ((f x:ℝ≥0):ℝ)=1; simp [f,thickenedIndicator_one (pos n) E hx],hn⟩

private theorem good_card_bounds {P : ℕ → Finset Plane} (h : NearExtremal P) :
    ∀ᶠ n in atTop, ((P n).card:ℝ)^2 ≤ (goodSamples (P n)).card ∧
      ((goodSamples (P n)).card:ℝ) ≤ 2*((P n).card:ℝ)^2 := by
  filter_upwards [h.growth.eventually_ge_atTop 4,h.exceptional.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with n hn he
  let S := P n
  let m : ℝ := S.card
  have H : 4 ≤ m := by dsimp [m,S]; exact_mod_cast hn
  have hp : 0 < m := by linarith only [H]
  have en : 0 ≤ exceptionalPairs S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  have herr : exceptionalPairs S < 1/4*m^2 := (div_lt_iff₀ (sq_pos_of_pos hp)).mp he
  have hc : ((goodSamples S).card:ℝ) = 2*(m*(m-1)-exceptionalPairs S) := (goodSamples_card S).trans (quadrupleCount_eq S)
  change m^2 ≤ (goodSamples S).card ∧ ((goodSamples S).card:ℝ) ≤ 2*m^2
  constructor <;> nlinarith only [hc,en,herr,hp,mul_le_mul_of_nonneg_right H hp.le]

/-- Applies to arbitrary attached site coordinates and to a separate limiting law of
the ordered good quadruples. Exactly three continuous side tests are required. -/
theorem terminal_collision_obstruction {X Ω : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [MeasurableSingletonClass Ω]
    {P : ℕ → Finset Plane} (near : NearExtremal P) (hne : ∀ n, (P n).Nonempty)
    (hgn : ∀ n, (goodSamples (P n)).Nonempty) (g : ℕ → Plane → X) (attr : ℕ → SamplePoint → Ω)
    (coord : Fin 4 → C(Ω,X))
    (coords : ∀ n q, q ∈ goodSamples (P n) → ∀ i, coord i (attr n q) = g n (sampleCoord q i))
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Ω)
    (site : Tendsto (fun n => empirical (P n) (hne n) (g n)) atTop (𝓝 μ))
    (sample : Tendsto (fun n => empirical (goodSamples (P n)) (hgn n) (attr n)) atTop (𝓝 ν))
    (E : Set (X × X)) (closed : IsClosed E) (null : ((μ:Measure X).prod μ) E=0)
    (W : Ω →ᵇ ℝ) (wpos : ∀ z, 0 ≤ W z) (wcap : ∀ z, W z ≤ 1)
    (v : ℕ → Plane → ℝ → ℝ) (vpos : ∀ n x r, 0 ≤ v n x r) (vcap : ∀ n x r, v n x r ≤ 1)
    (swap : ∀ n, ∀ x ∈ P n, ∀ y ∈ P n, v n x (dist x y) ≤ (51/50:ℝ)*v n y (dist y x))
    (weight : ∀ n q, q ∈ goodSamples (P n) → W (attr n q)=v n q.1 (dist q.1 q.2.1))
    (positive : 0 < ∫ z, W z ∂(ν:Measure Ω))
    (concentration : ∫ z, (if someBaseSide E (fun i => coord i z) then 0 else W z) ∂(ν:Measure Ω) <
      (∫ z, W z ∂(ν:Measure Ω))/1000) : False := by
  let Z := ∫ z, W z ∂(ν:Measure Ω)
  let z := Z/4
  let δ := Z/10000
  have hz : 0 < z := by dsimp [z,Z]; positivity
  have hδ : 0 < δ := by dsimp [δ,Z]; positivity
  obtain ⟨e,he,hmark⟩ := near.retained_obstruction hz
  obtain ⟨K,c,hc,herr⟩ := near.rich_unmarked_sparse hδ he
  obtain ⟨f,hf0,hf1,hfE,hfμ⟩ := pair_event_test ((μ:Measure X).prod μ) closed null
    (show 0 < δ/((K:ℝ)+1) by positivity)
  let side (i j : Fin 4) := f.compContinuous ((coord i).prodMk (coord j))
  let tests := side 1 2 + side 1 3 + side 2 3
  let residual := (0:Ω →ᵇ ℝ) ⊔ (W-tests)
  have tests_nonneg (y : Ω) : 0 ≤ tests y := by
    change 0 ≤ f (_,_) + f (_,_) + f (_,_); exact add_nonneg (add_nonneg (hf0 _) (hf0 _)) (hf0 _)
  have eqone y (h : someBaseSide E (fun i => coord i y)) : 1 ≤ tests y := by
    change 1 ≤ f (_,_) + f (_,_) + f (_,_)
    rcases h with h|h|h <;> linarith only [hfE _ h,hf0 (coord 1 y,coord 2 y),hf0 (coord 1 y,coord 3 y),hf0 (coord 2 y,coord 3 y)]
  let hit := {y | someBaseSide E (fun i => coord i y)}
  have mhit : MeasurableSet hit := by
    exact ((closed.preimage ((coord 1).continuous.prodMk (coord 2).continuous)).union
      ((closed.preimage ((coord 1).continuous.prodMk (coord 3).continuous)).union
      (closed.preimage ((coord 2).continuous.prodMk (coord 3).continuous)))).measurableSet
  have rbound : ∫ y, residual y ∂(ν:Measure Ω) < Z/1000 := by
    apply lt_of_le_of_lt _ concentration
    have hInt : Integrable (fun y => if y ∈ hit then 0 else W y) (ν:Measure Ω) :=
      Integrable.piecewise mhit (integrableOn_zero) (W.integrable _).integrableOn
    apply integral_mono (residual.integrable _) hInt
    intro y
    change max 0 (W y-tests y) ≤ if y ∈ hit then 0 else W y
    split
    · rename_i hh; exact max_le le_rfl (sub_nonpos.mpr ((wcap y).trans (eqone y hh)))
    · exact max_le (wpos y) (sub_le_self _ (tests_nonneg y))
  have prod := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (site.prodMk_nhds site)
  have prodTest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp prod f
  have qTest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp sample
  have wlim : Z/2 < Z := by dsimp [Z]; linarith only [positive]
  have rlim := (qTest residual).eventually_lt_const rbound
  suffices go : ∀ᶠ _n : ℕ in atTop, False by exact go.exists.choose_spec
  filter_upwards [hmark c hc,herr,good_card_bounds near,prodTest.eventually_lt_const hfμ,
    (qTest W).eventually_const_lt wlim,rlim] with n obstruction rich card product full res
  let S := P n
  let G := goodSamples S
  let m : ℝ := S.card
  let Q : ℝ := G.card
  let F (a b : Plane) := f (g n a,g n b)
  let R := c*m^(2/3:ℝ)
  let L := largeCarriers S R
  let assign := siteAssignment S L (retainedCarriers S L (e*m))
  let U := unmarkedSamples S assign
  let good := pairWeightSum S (selectedBaseWeight S (v n) id)
  let bad := pairWeightSum S (selectedBaseWeight S (v n) (unmarkedFiber assign))
  have mpos : 0 < m := Nat.cast_pos.mpr (hne n).card_pos
  have qpos : 0 < Q := Nat.cast_pos.mpr (hgn n).card_pos
  have fsum : ∑ q ∈ G, W (attr n q) = 2*good :=
    (sum_congr rfl fun q hq => weight n q hq).trans (weighted_good_samples_eq S (v n))
  have bsum : ∑ q ∈ U, W (attr n q) = 2*bad := by
    rw [← weighted_unmarked_samples_eq]
    unfold U unmarkedSamples; rw [sum_filter]
    apply sum_congr rfl; intro q hq; rw [weight n q hq]
    by_cases hh : (markedBases assign (fiber S q.1 (dist q.1 q.2.1))).Nonempty <;> simp [unmarkedSample,hh]
  have Hgood : z*m^2 ≤ good := by
    rw [empirical_integral] at full
    have h' := (lt_div_iff₀ qpos).mp full
    change Z/2*Q < _ at h'
    rw [fsum] at h'
    change m^2 ≤ Q ∧ Q ≤ 2*m^2 at card
    dsimp only [z]; nlinarith only [h',mul_le_mul_of_nonneg_left card.1 (show 0 ≤ Z by positivity)]
  have neg : good < 100*bad := obstruction (v n) (vpos n) (vcap n) (swap n) Hgood
  have rt : (∑ q ∈ G, residual (attr n q)) < Z/1000*Q := by
    rw [empirical_integral] at res; exact (div_lt_iff₀ qpos).mp res
  have fp : (K:ℝ)*(∑ a ∈ S, ∑ b ∈ S, F a b) ≤ δ*m^2 := by
    change (∫ z, f z ∂((empirical S (hne n) (g n):Measure X).prod (empirical S (hne n) (g n):Measure X))) < _ at product
    rw [empirical_prod_integral] at product
    have pp : (∑ a ∈ S, ∑ b ∈ S, F a b)/m^2 < δ/((K:ℝ)+1) := product
    have h' := (div_lt_div_iff₀ (sq_pos_of_pos mpos) (by positivity : 0<(K:ℝ)+1)).mp pp
    have pos : 0 ≤ ∑ a ∈ S, ∑ b ∈ S, F a b := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf0 _
    nlinarith only [h',pos]
  have hu := unmarked_side_test S R (e*m) K F (fun _ _ => hf0 _) (fun _ _ => hf1 _)
  change (∑ q ∈ U, baseSideSum F q) ≤ 3*(_+_) at hu
  have tb : (∑ q ∈ U, W (attr n q)) ≤ (∑ q ∈ G, residual (attr n q)) + ∑ q ∈ U, baseSideSum F q := by
    have sub : U ⊆ G := filter_subset ..
    have monot : (∑ q ∈ U, residual (attr n q)) ≤ ∑ q ∈ G, residual (attr n q) :=
      sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => show 0 ≤ residual (attr n q) from le_max_left ..)
    apply le_trans _ (add_le_add_left monot _)
    rw [← sum_add_distrib]; apply sum_le_sum; intro q hq
    have cq := coords n q (mem_filter.mp hq).1
    have val : tests (attr n q) = baseSideSum F q := by
      change f (_,_) + f (_,_) + f (_,_) = _
      simp only [cq]; rfl
    change W _ ≤ max 0 (W _ - tests _) + _
    rw [← val]; linarith only [le_max_right 0 (W (attr n q)-tests (attr n q))]
  rw [bsum] at tb
  change ((richUnmarked S R (e*m) K).card:ℝ) ≤ δ*m^2 at rich
  change m^2 ≤ Q ∧ Q ≤ 2*m^2 at card
  dsimp only [δ,z] at rich fp Hgood
  nlinarith only [neg,Hgood,rt,tb,hu,fp,rich,mul_le_mul_of_nonneg_left card.2 (show 0 ≤ Z by positivity)]

end
end ErdosPinnedDistances
