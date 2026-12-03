import Conjectures.ErdosPinnedDistanceCarrierCollisionLimit
import Conjectures.ErdosPinnedDistanceCarrierPinLimit
import Conjectures.ErdosPinnedDistanceIncidenceRadialWeights

/-! No nonatomic Lipschitz graph can carry positive mass in a spatial weak limit,
including limits which have mass at infinity. -/

namespace ErdosPinnedDistances
open Set Finset MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
open Classical

private theorem graph_side_collision {H : Set Plane} (E : Plane ≃ᵢ Plane) (chain : HorizontalChain (E '' H))
    {q : Fin 4 → OnePoint Plane} (hq : q ∈ closure (compactCircleSites '' radialSiteSet))
    (all : ∀ i, q i ∈ OnePoint.some '' H) :
    someBaseSide {p : OnePoint Plane × OnePoint Plane | p.1 ∈ OnePoint.some '' H ∧ p.1=p.2} q := by
  have allH := all
  choose p hp eq using all
  have eq' : compactCircleSites p = q := funext eq
  have radial := radial_of_finite_quad (eq' ▸ hq)
  have h₁ : dist (p 0) (p 1) = dist (p 0) (p 2) := radial 1
  have h₂ : dist (p 0) (p 1) = dist (p 0) (p 3) := radial 2
  have tie := chain.equidistant_collision (mem_image_of_mem E (hp 0)) (mem_image_of_mem E (hp 1))
    (mem_image_of_mem E (hp 2)) (mem_image_of_mem E (hp 3))
    (by simpa only [E.dist_eq] using h₁) (by simpa only [E.dist_eq] using h₂)
  have same (i j : Fin 4) (e : E (p i)=E (p j)) : q i=q j := (eq i).symm.trans ((congrArg OnePoint.some (E.injective e)).trans (eq j))
  rcases tie with h|h|h
  · exact Or.inl ⟨allH 1,same 1 2 h⟩
  · exact Or.inr (Or.inl ⟨allH 1,same 1 3 h⟩)
  · exact Or.inr (Or.inr ⟨allH 2,same 2 3 h⟩)

/-- The arbitrary-collinearity positive-graph obstruction, on a spatial limiting
law of any positive similarity normalizations of the original finite configurations. -/
theorem no_nonatomic_spatial_chain {P : ℕ → Finset Plane} (near : NearExtremal P)
    (hne : ∀ n, (P n).Nonempty) (hgn : ∀ n, (goodSamples (P n)).Nonempty)
    (g : ℕ → Plane → Plane) (scale : ℕ → ℝ)
    (hd : ∀ n x y, dist (g n x) (g n y)=scale n*dist x y)
    (μ : ProbabilityMeasure (OnePoint Plane))
    (weak : Tendsto (fun n => empirical (P n) (hne n) (fun x => OnePoint.some (g n x))) atTop (𝓝 μ))
    {H : Set Plane} (hH : IsCompact H) (positive : (μ:Measure (OnePoint Plane)) (OnePoint.some '' H) ≠ 0)
    (nonatomic : ∀ x ∈ H, (μ:Measure (OnePoint Plane)) {OnePoint.some x}=0)
    (E : Plane ≃ᵢ Plane) (chain : HorizontalChain (E '' H)) : False := by
  let S := OnePoint.some '' H
  let Q := Fin 4 → OnePoint Plane
  let D := {p : OnePoint Plane × OnePoint Plane | p.1 ∈ S ∧ p.1=p.2}
  have clS : IsClosed S := (hH.image OnePoint.continuous_coe).isClosed
  have clD : IsClosed D := (clS.preimage continuous_fst).inter (isClosed_eq continuous_fst continuous_snd)
  have null : ((μ:Measure (OnePoint Plane)).prod μ) D = 0 := by
    apply nonatomic_diagonal_null μ clS
    rintro _ ⟨x,hx,rfl⟩; exact nonatomic _ hx
  let labels n (x : Plane) := OnePoint.some (g n x)
  obtain ⟨φ,ν,hφ,hw,ind⟩ := extract_good_attached_law near hne hgn labels μ weak
  let attr n (q : SamplePoint) (i : Fin 4) := labels (φ n) (sampleCoord q i)
  let idQ : C(Q,Q) := ContinuousMap.id _
  have circ := attached_limit_circle_support (fun n => hgn (φ n)) attr idQ (fun n => g (φ n))
    (fun n => scale (φ n)) (fun n => hd (φ n)) (fun _ _ _ _ => rfl) ν hw
  have circ' : ∀ᵐ q ∂(ν:Measure Q), q ∈ closure (compactCircleSites '' radialSiteSet) := by
    change _ ∈ ae (Measure.map id (ν:Measure Q)) at circ
    rwa [Measure.map_id] at circ
  obtain ⟨a,_,R,record,pos,outside⟩ := localize_attached_weights idQ μ ν circ ind hH.isClosed.measurableSet positive
    (by norm_num : (0:ℝ)<1/2000)
  let W : Q →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨compactQuadWeight a R,compactQuadWeight_continuous a record.1⟩
  have nonnegative (q : Q) : 0 ≤ W q := compactQuadWeight_nonneg a R q
  have cap (q : Q) : W q ≤ 1 := compactQuadWeight_le_one a record.1 q
  let coord (i : Fin 4) : C(Q,OnePoint Plane) := ⟨fun q => q i,continuous_apply i⟩
  apply terminal_collision_obstruction (near.subsequence hφ.tendsto_atTop) (fun n => hne (φ n))
    (fun n => hgn (φ n)) (fun n => labels (φ n)) attr coord (fun _ _ _ _ => rfl) μ ν
    (weak.comp hφ.tendsto_atTop) hw D clD null W nonnegative cap
    (fun n => normalizedRadialWeight a R (g (φ n)) (scale (φ n)))
    (fun n => normalizedRadialWeight_nonneg a R (g (φ n)) (scale (φ n)))
    (fun n => normalizedRadialWeight_le_one a record.1 (g (φ n)) (scale (φ n)))
    (fun n x _ y _ => normalizedRadialWeight_swap a record.1 _ _ (hd (φ n)) x y)
    (fun n q _ => compactQuadWeight_of_similarity a R _ _ (hd (φ n)) q) pos
  have incl : ∀ᵐ q ∂(ν:Measure Q), (∀ i, q i ∈ S) → someBaseSide D q := by
    filter_upwards [circ'] with q hq
    exact graph_side_collision E chain hq
  have measurableMiss : MeasurableSet {q : Q | ∃ i, q i ∉ S} := by
    rw [ofPred_exists]; exact MeasurableSet.iUnion fun i => clS.measurableSet.compl.preimage (measurable_pi_apply i)
  have pairCl (i j : Fin 4) : IsClosed {q : Q | (q i,q j) ∈ D} := clD.preimage ((continuous_apply i).prodMk (continuous_apply j))
  have measurableHit : MeasurableSet {q : Q | someBaseSide D q} :=
    ((pairCl 1 2).union ((pairCl 1 3).union (pairCl 2 3))).measurableSet
  have hI₁ : Integrable (fun q : Q => if someBaseSide D q then 0 else W q) (ν:Measure Q) :=
    Integrable.piecewise measurableHit integrableOn_zero (W.integrable _).integrableOn
  have hI₂ : Integrable (fun q : Q => if ∃ i, q i ∉ S then W q else 0) (ν:Measure Q) := by
    have h : Integrable ({q : Q | ∃ i, q i ∉ S}.piecewise W (fun _ => 0)) (ν : Measure Q) :=
      Integrable.piecewise measurableMiss (W.integrable _).integrableOn integrableOn_zero
    refine h.congr (ae_of_all _ fun q => ?_)
    by_cases hq : ∃ i, q i ∉ S <;> simp [Set.piecewise, hq]
  have le : (∫ q, (if someBaseSide D q then 0 else W q) ∂(ν:Measure Q)) ≤
      ∫ q, (if ∃ i, q i ∉ S then W q else 0) ∂(ν:Measure Q) := by
    apply integral_mono_ae hI₁ hI₂
    filter_upwards [incl] with q hq
    by_cases miss : ∃ i, q i ∉ S
    · by_cases hit : someBaseSide D q <;> simp [hit,miss,nonnegative]
    · have hit := hq (fun i => by by_contra hi; exact miss ⟨i,hi⟩)
      simp [miss,hit]
  change 0 < ∫ q, W q ∂(ν:Measure Q) at pos
  change (∫ q, (if ∃ i, q i ∉ S then W q else 0) ∂(ν:Measure Q)) ≤ (1/2000:ℝ)*∫ q, W q ∂(ν:Measure Q) at outside
  change (∫ q, (if someBaseSide D q then 0 else W q) ∂(ν:Measure Q)) < (∫ q, W q ∂(ν:Measure Q))/1000
  linarith only [le,outside,pos]

end
end ErdosPinnedDistances
