import Conjectures.ErdosPinnedDistanceDiameter
import Conjectures.ErdosPinnedDistanceGeometry
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Support obstructions for the equal-distance, pairwise independent limiting law. -/

namespace ErdosPinnedDistances
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
open Classical

/-- Coordinate 0 is the pin and coordinates 1, 2, 3 are the bases. A pair law is the
product of two copies of the same site law. -/
structure LimitLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ν : Measure Plane)
    (Z : Fin 4 → Ω → Plane) : Prop where
  pair : ∀ i j, i ≠ j → MeasurePreserving (fun ω => (Z i ω,Z j ω)) μ (ν.prod ν)
  radii : ∀ᵐ ω ∂μ, dist (Z 0 ω) (Z 1 ω) = dist (Z 0 ω) (Z 2 ω) ∧
    dist (Z 0 ω) (Z 1 ω) = dist (Z 0 ω) (Z 3 ω)

namespace LimitLaw
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure Plane}
variable [IsProbabilityMeasure ν] {Z : Fin 4 → Ω → Plane}

theorem marginal (H : LimitLaw μ ν Z) (i : Fin 4) : MeasurePreserving (Z i) μ ν := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact (measurePreserving_fst (μ := ν) (ν := ν)).comp (H.pair i j hj.symm)

theorem in_support (H : LimitLaw μ ν Z) (i : Fin 4) : ∀ᵐ ω ∂μ, Z i ω ∈ ν.support :=
  (H.marginal i).quasiMeasurePreserving.ae ν.support_mem_ae

variable [IsProbabilityMeasure μ]

/-- Each diagonal has the same pair-law mass. Equality of pin and first base forces
equality of all four coordinates, exhausting that mass on every base diagonal. -/
theorem distinct_bases (H : LimitLaw μ ν Z) : ∀ᵐ ω ∂μ, Z 0 ω ≠ Z 1 ω →
    Z 1 ω ≠ Z 2 ω ∧ Z 1 ω ≠ Z 3 ω ∧ Z 2 ω ≠ Z 3 ω := by
  let D (i j : Fin 4) := {ω | Z i ω = Z j ω}
  have diagonal (i j : Fin 4) (hij : i ≠ j) :
      μ (D i j) = ν.prod ν (Set.diagonal Plane) :=
    (H.pair i j hij).measure_preimage isClosed_diagonal.measurableSet.nullMeasurableSet
  have allEq : ∀ᵐ ω ∂μ, Z 0 ω = Z 1 ω → ∀ i, Z i ω = Z 0 ω := by
    filter_upwards [H.radii] with ω h h01
    obtain ⟨h₂,h₃⟩ := h
    rw [← h01,dist_self,eq_comm,dist_eq_zero] at h₂ h₃
    intro i
    fin_cases i <;> first | rfl | exact h01.symm | exact h₂.symm | exact h₃.symm
  have eqD (i j : Fin 4) (hij : i ≠ j) : D 0 1 =ᵐ[μ] D i j := by
    apply ae_eq_of_ae_subset_of_measure_ge
    · filter_upwards [allEq] with ω h
      intro h01
      exact (h h01 i).trans (h h01 j).symm
    · rw [diagonal 0 1 (by decide),diagonal i j hij]
    · exact (measurableSet_eq_fun (H.marginal 0).measurable
        (H.marginal 1).measurable).nullMeasurableSet
    · exact measure_ne_top μ (D i j)
  filter_upwards [eqD 1 2 (by decide),eqD 1 3 (by decide),eqD 2 3 (by decide)] with ω h₁ h₂ h₃
  change (Z 0 ω = Z 1 ω) = (Z 1 ω = Z 2 ω) at h₁
  change (Z 0 ω = Z 1 ω) = (Z 1 ω = Z 3 ω) at h₂
  change (Z 0 ω = Z 1 ω) = (Z 2 ω = Z 3 ω) at h₃
  intro hn
  exact ⟨fun e => hn (h₁.mpr e), fun e => hn (h₂.mpr e), fun e => hn (h₃.mpr e)⟩

omit [IsProbabilityMeasure ν] in
private theorem atom_of_finite_support (hf : ν.support.Finite) {x : Plane} (hx : x ∈ ν.support) :
    ν {x} ≠ 0 := by
  intro hzero
  have hn : ∀ᵐ z ∂ν, z ≠ x := by simpa [ae_iff] using hzero
  have hs : ν.support \ {x} ∈ ae ν := by
    filter_upwards [ν.support_mem_ae,hn] with z hz hnz
    exact ⟨hz,hnz⟩
  exact (ν.support_subset_of_isClosed (hf.sdiff.isClosed) hs hx).2 rfl

theorem finite_support_impossible (H : LimitLaw μ ν Z) (hf : ν.support.Finite)
    (hK : ν.support.Nontrivial) : False := by
  let P := hf.toFinset
  have hmem (x : Plane) : x ∈ P ↔ x ∈ ν.support := hf.mem_toFinset
  have hcard : 1 < P.card := by
    obtain ⟨x,hx,a,ha,hxa⟩ := hK
    exact Finset.one_lt_card.mpr ⟨x,(hmem x).mpr hx,a,(hmem a).mpr ha,hxa⟩
  apply finite_support_no_triple_completion hcard
  intro x hx a ha hxa
  let E := (fun ω => (Z 0 ω,Z 1 ω)) ⁻¹' (({x} : Set Plane) ×ˢ {a})
  have hE : μ E ≠ 0 := by
    change μ ((fun ω => (Z 0 ω,Z 1 ω)) ⁻¹' _) ≠ 0
    rw [(H.pair 0 1 (by decide)).measure_preimage
      ((measurableSet_singleton x).prod (measurableSet_singleton a)).nullMeasurableSet,
      Measure.prod_prod]
    exact mul_ne_zero (atom_of_finite_support hf ((hmem x).mp hx))
      (atom_of_finite_support hf ((hmem a).mp ha))
  have regular : ∀ᵐ ω ∂μ, Z 2 ω ∈ ν.support ∧ Z 3 ω ∈ ν.support ∧
      (Z 0 ω ≠ Z 1 ω → Z 1 ω ≠ Z 2 ω ∧ Z 1 ω ≠ Z 3 ω ∧ Z 2 ω ≠ Z 3 ω) ∧
      dist (Z 0 ω) (Z 1 ω) = dist (Z 0 ω) (Z 2 ω) ∧
      dist (Z 0 ω) (Z 1 ω) = dist (Z 0 ω) (Z 3 ω) := by
    exact (H.in_support 2).and ((H.in_support 3).and (H.distinct_bases.and H.radii))
  obtain ⟨ω,hω,h₂,h₃,hd,hr⟩ := ((frequently_ae_mem_iff.mpr hE).and_eventually regular).exists
  obtain ⟨rfl,rfl⟩ := (hω : Z 0 ω = x ∧ Z 1 ω = a)
  obtain ⟨h₁₂,h₁₃,h₂₃⟩ := hd hxa
  exact ⟨_,(hmem _).mpr h₂,_,(hmem _).mpr h₃,h₁₂,h₁₃,h₂₃,hr⟩


private theorem support_pair {x y : Plane} (hx : x ∈ ν.support) (hy : y ∈ ν.support) :
    (x,y) ∈ (ν.prod ν).support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro S hS
  obtain ⟨U,V,hU,hxU,hV,hyV,hsub⟩ := mem_nhds_prod_iff'.mp hS
  have u := (Measure.mem_support_iff_forall _).mp hx U (hU.mem_nhds hxU)
  have v := (Measure.mem_support_iff_forall _).mp hy V (hV.mem_nhds hyV)
  exact lt_of_lt_of_le (by rw [Measure.prod_prod]; exact pos_iff_ne_zero.mpr (mul_ne_zero u.ne' v.ne')) (measure_mono hsub)

omit [IsProbabilityMeasure μ] in
/-- A relation which is closed in two coordinates and holds almost surely holds throughout
the product of the two supports. -/
theorem closed_pair {S : Set (Plane × Plane)} (H : LimitLaw μ ν Z) (hS : IsClosed S)
    (h : ∀ᵐ ω ∂μ, (Z 0 ω, Z 1 ω) ∈ S) {x y : Plane} (hx : x ∈ ν.support)
    (hy : y ∈ ν.support) : (x,y) ∈ S := by
  apply (ν.prod ν).support_subset_of_isClosed hS _ (support_pair hx hy)
  change (ν.prod ν) Sᶜ = 0
  rw [← (H.pair 0 1 (by decide)).measure_preimage hS.measurableSet.compl.nullMeasurableSet]
  exact h

/-- The remaining radial support from the critical-set classification is impossible even
when the limiting measure has atoms. -/
theorem infinite_circle_support_impossible (H : LimitLaw μ ν Z) (hfin : ν.support.Infinite)
    (o : Plane) (R : ℝ) (hK : ∀ z ∈ ν.support, z = o ∨ dist z o = R) : False := by
  let S := {q : Plane × Plane | q.1 = o ∨ q.1 = q.2 ∨ dist q.1 q.2 = dist o q.1}
  have hS : IsClosed S :=
    (isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_snd).union
        (isClosed_eq (continuous_fst.dist continuous_snd) (continuous_const.dist continuous_fst)))
  have aeS : ∀ᵐ ω ∂μ, (Z 0 ω, Z 1 ω) ∈ S := by
    filter_upwards [H.radii,H.distinct_bases,H.in_support 1,H.in_support 2,H.in_support 3]
      with ω hr hd ha hb hc
    by_contra hn
    change ¬(_ ∨ _ ∨ _) at hn
    push Not at hn
    obtain ⟨hxo,hxa,hr₀⟩ := hn
    obtain ⟨hab,hac,hbc⟩ := hd hxa
    exact circle_center_obstruction hK hxo hr₀ ha hb hc hab hac hbc
      (dist_comm ..) ((dist_comm ..).trans hr.1.symm) ((dist_comm ..).trans hr.2.symm)
  obtain ⟨x,hx,hxo⟩ := hfin.exists_notMem_finset {o}
  obtain ⟨a,ha,ha'⟩ := hfin.exists_notMem_finset {x,o}
  obtain ⟨b,hb,hb'⟩ := hfin.exists_notMem_finset {a,x,o}
  obtain ⟨c,hc,hc'⟩ := hfin.exists_notMem_finset {b,a,x,o}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxo ha' hb' hc'
  have equi (z : Plane) (hz : z ∈ ν.support) (hzx : z ≠ x) : dist z x = dist o x := by
    have he : (x,z) ∈ S := H.closed_pair hS aeS hx hz
    exact (dist_comm z x).trans ((he.resolve_left hxo).resolve_left hzx.symm)
  exact hxo (three_bases_force_center (Ne.symm hb'.1) (Ne.symm hc'.2.1) (Ne.symm hc'.1)
    ((hK _ ha).resolve_left ha'.2) ((hK _ hb).resolve_left hb'.2.2)
    ((hK _ hc).resolve_left hc'.2.2.2)
    (equi _ ha ha'.1) (equi _ hb hb'.2.1) (equi _ hc hc'.2.2.1))


omit [IsProbabilityMeasure μ] in
/-- The diagonal tuple over every support point belongs to every closed full-measure
quadruple relation. Only the pin and first base need to be independently close to the point. -/
theorem diagonal_of_closed (H : LimitLaw μ ν Z) {S : Set (Fin 4 → Plane)} (hS : IsClosed S)
    (h : ∀ᵐ ω ∂μ, (fun i => Z i ω) ∈ S) {p : Plane} (hp : p ∈ ν.support) :
    (fun _ => p) ∈ S := by
  rw [← hS.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  let B := Metric.ball p (ε/4)
  let E := (fun ω => (Z 0 ω,Z 1 ω)) ⁻¹' (B ×ˢ B)
  have hpB : 0 < ν B := (Measure.mem_support_iff_forall _).mp hp B (Metric.ball_mem_nhds _ (by positivity))
  have hE : μ E ≠ 0 := by
    change μ ((fun ω => (Z 0 ω,Z 1 ω)) ⁻¹' _) ≠ 0
    rw [(H.pair 0 1 (by decide)).measure_preimage
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet).nullMeasurableSet,
      Measure.prod_prod]
    exact mul_ne_zero hpB.ne' hpB.ne'
  obtain ⟨ω,hω,hωS,h₂,h₃⟩ := ((frequently_ae_mem_iff.mpr hE).and_eventually (h.and H.radii)).exists
  obtain ⟨h₀,h₁⟩ := (hω : dist (Z 0 ω) p < ε/4 ∧ dist (Z 1 ω) p < ε/4)
  change dist (Z 0 ω) p < ε/4 at h₀
  change dist (Z 1 ω) p < ε/4 at h₁
  refine ⟨fun i => Z i ω,hωS,(dist_pi_lt_iff hε).mpr ?_⟩
  intro i
  have near (j : Fin 4) (hj : dist (Z 0 ω) (Z 1 ω) = dist (Z 0 ω) (Z j ω)) :
      dist p (Z j ω) < ε := by
    have hh := dist_triangle (Z 0 ω) p (Z 1 ω)
    have ht := dist_triangle p (Z 0 ω) (Z j ω)
    linarith [dist_comm p (Z 1 ω),dist_comm p (Z 0 ω)]
  fin_cases i
  · change dist p (Z 0 ω) < ε
    rw [dist_comm]; linarith
  · exact near 1 rfl
  · exact near 2 h₂
  · exact near 3 h₃

end LimitLaw
end
end ErdosPinnedDistances
