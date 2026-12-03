import Conjectures.ErdosPinnedDistanceHullProduct
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! A fixed number of independent copies varies continuously with its common law. -/

namespace ErdosPinnedDistances.HullSampling
open MeasureTheory Filter
open scoped Topology
noncomputable section

def sampleLaw {X : Type*} [MeasurableSpace X] (m : ℕ) (ρ : ProbabilityMeasure X) :
    ProbabilityMeasure (Fin m → X) := ⟨Measure.pi (fun _ : Fin m => (ρ : Measure X)),inferInstance⟩

theorem continuous_sampleLaw {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (m : ℕ) : Continuous (sampleLaw (X := X) m) := by
  induction m with
  | zero =>
    have h0 (ρ : ProbabilityMeasure X) : sampleLaw 0 ρ =
        (⟨Measure.dirac (Fin.elim0 : Fin 0 → X),inferInstance⟩ : ProbabilityMeasure _) := by
      apply Subtype.ext
      apply Measure.ext
      intro s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨v,hv⟩
      · simp
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun x => Subsingleton.elim v x ▸ hv
        simp [hs]
    rw [show sampleLaw (X := X) 0 = _ from funext h0]
    exact continuous_const
  | succ m ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => X) 0).symm
    have he : Continuous (e : (X × (Fin m → X)) → (Fin (m+1) → X)) := by
      apply continuous_pi
      apply (Fin.forall_iff_succAbove (P := fun i => Continuous (fun a => e a i)) 0).2
      constructor
      · simpa [e] using (continuous_fst : Continuous (Prod.fst : X × (Fin m → X) → X))
      · intro j
        simpa [e,Function.comp_def] using (continuous_apply j).comp (continuous_snd : Continuous (Prod.snd : X × (Fin m → X) → _))
    have hl (ρ : ProbabilityMeasure X) : sampleLaw (m+1) ρ = (ρ.prod (sampleLaw m ρ)).map he.measurable.aemeasurable := by
      apply Subtype.ext
      exact ((measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => (ρ : Measure X)) 0).symm).map_eq.symm
    have hc := (ProbabilityMeasure.continuous_map he).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk ih))
    rw [show sampleLaw (X := X) (m+1) = _ from funext hl]
    exact hc

end
end ErdosPinnedDistances.HullSampling
