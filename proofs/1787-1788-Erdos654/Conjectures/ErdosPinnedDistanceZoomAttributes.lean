import Conjectures.ErdosPinnedDistanceIncidenceCompactLaw
import Conjectures.ErdosPinnedDistanceHullDomination
import Conjectures.ErdosPinnedDistanceHullRootRanks

/-! Weak conditioning on a spatial atom preserves the original attached attributes. -/

namespace ErdosPinnedDistances
open Finset Set Filter MeasureTheory Metric HullSampling
open scoped Topology NNReal ENNReal
noncomputable section
open Classical

variable {A : Type*} [MetricSpace A]

/-- Regard only the spatial coordinate of a marked site as compactified. -/
def zoomMark (q : Plane × A) : OnePoint Plane × A := (OnePoint.some q.1,q.2)

theorem continuous_zoomMark : Continuous (zoomMark (A := A)) :=
  (OnePoint.continuous_coe.comp continuous_fst).prodMk continuous_snd

variable [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]

/-- Any weak limit of children supported in disks shrinking to z is carried by its spatial fiber. -/
private theorem child_limit_fiber {I : Type*} (Q : ℕ → Finset I) (hne : ∀ n, (Q n).Nonempty)
    (g : ℕ → I → Plane × A) (z : Plane) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (small : ∀ n, ∀ x ∈ Q n, dist (g n x).1 z ≤ r n)
    (η : ProbabilityMeasure (OnePoint Plane × A))
    (weak : Tendsto (fun n => empirical (Q n) (hne n) (fun x => zoomMark (g n x))) atTop (𝓝 η)) :
    ∀ᵐ q ∂(η : Measure (OnePoint Plane × A)), q.1 = OnePoint.some z := by
  let t (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have pos (k) : 0 < t k := by dsimp [t]; positivity
  let B (k : ℕ) : Set (OnePoint Plane × A) := Prod.fst ⁻¹' (OnePoint.some '' closedBall z (t k))
  have closed (k) : IsClosed (B k) := ((isCompact_closedBall z (t k)).image
    OnePoint.continuous_coe).isClosed.preimage continuous_fst
  have member (k) : ∀ᵐ q ∂(η : Measure (OnePoint Plane × A)), q ∈ B k := by
    let qs n := empirical (Q n) (hne n) (fun x => zoomMark (g n x))
    have zero : ∀ᶠ n in atTop, (qs n : Measure (OnePoint Plane × A)) (B k)ᶜ = 0 := by
      filter_upwards [hr.eventually_le_const (pos k)] with n hn
      apply (ae_iff (p := fun y => y ∈ B k)).mp
      apply empirical_ae
      intro x hx
      exact ⟨(g n x).1,(small n x hx).trans hn,rfl⟩
    have lim : Tendsto (fun n => (qs n : Measure (OnePoint Plane × A)) (B k)ᶜ) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (zero.mono fun _ h => h.symm)
    have port := ProbabilityMeasure.le_liminf_measure_open_of_tendsto weak (closed k).isOpen_compl
    change _ ≤ atTop.liminf (fun n => (qs n : Measure (OnePoint Plane × A)) (B k)ᶜ) at port
    rw [lim.liminf_eq] at port
    exact ae_iff.mpr (le_antisymm port zero_le)
  filter_upwards [ae_all_iff.mpr member] with q hq
  obtain ⟨x,_,hx⟩ := hq 0
  have le (k) : dist x z ≤ t k := by
    obtain ⟨y,hy,hy'⟩ := hq k
    have eq : y = x := OnePoint.coe_injective (hy'.trans hx.symm)
    exact eq ▸ hy
  have eq : x = z := dist_le_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat le)
  exact hx.symm.trans (congrArg OnePoint.some eq)

variable [CompactSpace A]

/-- A convergent marked parent and a shrinking positive fraction of its sites determine
the child attribute law exactly. It is the normalized parent restriction to the atom. -/
theorem extract_zoom_attribute_law {I : Type*} (P Q : ℕ → Finset I)
    (hp : ∀ n, (P n).Nonempty) (hq : ∀ n, (Q n).Nonempty) (sub : ∀ n, Q n ⊆ P n)
    (g : ℕ → I → Plane × A) (z : Plane) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (small : ∀ n, ∀ x ∈ Q n, dist (g n x).1 z ≤ r n)
    (μ : ProbabilityMeasure (Plane × A))
    (weak : Tendsto (fun n => empirical (P n) (hp n) (g n)) atTop (𝓝 μ))
    (mass : Tendsto (fun n => ((Q n).card:ℝ)/(P n).card) atTop
      (𝓝 ((μ : Measure (Plane × A)).real {p | p.1=z}))) :
    ∃ (φ : ℕ → ℕ) (η : ProbabilityMeasure A), StrictMono φ ∧
      Tendsto (fun n => empirical (Q (φ n)) (hq (φ n)) (fun x => (g (φ n) x).2)) atTop (𝓝 η) ∧
      ((μ : Measure (Plane × A)) {p | p.1=z}) • (η : Measure A) =
        Measure.map Prod.snd ((μ : Measure (Plane × A)).restrict {p | p.1=z}) := by
  let F : Set (Plane × A) := {p | p.1=z}
  let E : Set (OnePoint Plane × A) := {p | p.1=OnePoint.some z}
  have hE : MeasurableSet E := (isClosed_eq continuous_fst continuous_const).measurableSet
  have pre : zoomMark ⁻¹' E = F := by ext p; exact OnePoint.some_eq_iff _ _
  let m := (μ : Measure (Plane × A)).real F
  let c : ℝ≥0 := ⟨m,measureReal_nonneg⟩
  let cs (n : ℕ) : ℝ≥0 := (Q n).card / ((P n).card : ℝ≥0)
  have coeff : Tendsto cs atTop (𝓝 c) := NNReal.tendsto_coe.mp (by
    change Tendsto (fun n => ((cs n : ℝ≥0):ℝ)) atTop (𝓝 m)
    simpa only [cs,NNReal.coe_div,NNReal.coe_natCast] using mass)
  let κ := μ.map continuous_zoomMark.measurable.aemeasurable
  let qn n := empirical (Q n) (hq n) (fun x => zoomMark (g n x))
  let pn n := empirical (P n) (hp n) (fun x => zoomMark (g n x))
  have full : Tendsto pn atTop (𝓝 κ) :=
    ((ProbabilityMeasure.continuous_map continuous_zoomMark).continuousAt.tendsto.comp weak).congr
      (fun n => empirical_map_eq (P n) (hp n) (g n) continuous_zoomMark.measurable)
  obtain ⟨θ,φ,hφ,lim⟩ := CompactSpace.tendsto_subseq qn
  have domination : c • (θ : Measure (OnePoint Plane × A)) ≤ (κ : Measure (OnePoint Plane × A)) := by
    apply weak_limit_scaled_le (coeff.comp hφ.tendsto_atTop) lim (full.comp hφ.tendsto_atTop)
    intro n
    have b := empirical_subset_scaled (hp (φ n)) (hq (φ n)) (sub (φ n)) (fun x => zoomMark (g (φ n) x))
    change cs (φ n) • (qn (φ n) : Measure (OnePoint Plane × A)) ≤ (pn (φ n) : Measure (OnePoint Plane × A))
    rw [← Measure.coe_nnreal_smul]
    have nozero : ((P (φ n)).card : ℝ≥0) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (hp (φ n))
    simpa only [cs,ENNReal.coe_div nozero,ENNReal.coe_natCast,qn,pn] using b
  have supp : ∀ᵐ x ∂(θ : Measure (OnePoint Plane × A)), x ∈ E := child_limit_fiber (Q ∘ φ)
    (fun n => hq (φ n)) (fun n => g (φ n)) z (r ∘ φ) (hr.comp hφ.tendsto_atTop) (fun n => small (φ n)) θ lim
  have massE : (κ : Measure (OnePoint Plane × A)) E = (μ : Measure (Plane × A)) F := by
    change (μ : Measure (Plane × A)).map zoomMark E = _
    rw [Measure.map_apply continuous_zoomMark.measurable hE,pre]
  have cm : (c : ℝ≥0∞) = (μ : Measure (Plane × A)) F := by
    rw [← ofReal_measureReal (μ := (μ : Measure (Plane × A))) (s := F) (measure_ne_top _ _),
      ENNReal.ofReal_eq_coe_nnreal measureReal_nonneg]
    rfl
  have cond : c • (θ : Measure (OnePoint Plane × A)) = (κ : Measure (OnePoint Plane × A)).restrict E := by
    apply Measure.eq_of_le_of_measure_univ_eq
    · calc
        _ = (c • (θ : Measure (OnePoint Plane × A))).restrict E :=
          (Measure.restrict_eq_self_of_ae_mem (Measure.ae_smul_measure supp c)).symm
        _ ≤ _ := Measure.restrict_mono_measure domination E
    · simpa [Measure.smul_apply,ENNReal.smul_def,cm] using massE.symm
  refine ⟨φ,θ.map measurable_snd.aemeasurable,hφ,?_,?_⟩
  · have cv : Tendsto (fun n => (qn (φ n)).map measurable_snd.aemeasurable) atTop (𝓝 (θ.map measurable_snd.aemeasurable)) :=
      (ProbabilityMeasure.continuous_map (continuous_snd (X := OnePoint Plane) (Y := A))).continuousAt.tendsto.comp lim
    apply cv.congr
    intro n
    exact empirical_map_eq (Q (φ n)) (hq (φ n)) (fun x => zoomMark (g (φ n) x)) measurable_snd
  · have eq := congrArg (Measure.map (Prod.snd : OnePoint Plane × A → A)) cond
    rw [Measure.map_smul] at eq
    change _ = Measure.map Prod.snd (((μ : Measure (Plane × A)).map zoomMark).restrict E) at eq
    rw [Measure.restrict_map continuous_zoomMark.measurable hE,pre,Measure.map_map measurable_snd continuous_zoomMark.measurable] at eq
    rw [← cm]
    exact eq

end
end ErdosPinnedDistances
