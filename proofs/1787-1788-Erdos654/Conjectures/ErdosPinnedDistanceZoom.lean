import Conjectures.ErdosPinnedDistanceZoomDisks
import Conjectures.ErdosPinnedDistanceZoomAttributes

/-! A single atom-child zoom including the conditional law of inherited attributes. -/

namespace ErdosPinnedDistances
open Finset Set Filter MeasureTheory Metric HullSampling
open scoped Topology ENNReal
noncomputable section
open Classical

/-- Choose one atom of a tight marked limit. The actual child disks carry its fraction of
the parent sites, remain near extremal and preserve exactly its conditional attribute law. -/
theorem zoom_positive_atom {A : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [CompactSpace A] [SecondCountableTopology A] {P : ℕ → Finset Plane} (near : NearExtremal P)
    (hp : ∀ n, (P n).Nonempty) (o : ℕ → Plane) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n)
    (attr : ℕ → Plane → A) (μ : ProbabilityMeasure (Plane × A))
    (weak : Tendsto (fun n => empirical (P n) (hp n) (fun x => (normalizeSite (o n) (d n) x,attr n x))) atTop (𝓝 μ))
    (z : Plane) (atom : 0 < (μ : Measure (Plane × A)).real {p | p.1=z}) :
    ∃ (φ : ℕ → ℕ) (r : ℕ → ℝ) (η : ProbabilityMeasure A), StrictMono φ ∧
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      let Q n := zoomSites (P (φ n)) (o (φ n)) (d (φ n)) z (r n)
      (∀ n, Q n ⊆ P (φ n)) ∧ (∀ n, 2 ≤ (Q n).card) ∧ NearExtremal Q ∧
      Tendsto (fun n => ((Q n).card:ℝ)/(P (φ n)).card) atTop (𝓝 ((μ : Measure (Plane × A)).real {p | p.1=z})) ∧
      ∃ hq : ∀ n, (Q n).Nonempty,
        Tendsto (fun n => empirical (Q n) (hq n) (attr (φ n))) atTop (𝓝 η) ∧
        ((μ : Measure (Plane × A)) {p | p.1=z}) • (η : Measure A) =
          ((μ : Measure (Plane × A)).restrict {p | p.1=z}).map Prod.snd := by
  let g n (x : Plane) := (normalizeSite (o n) (d n) x,attr n x)
  let site n := empirical (P n) (hp n) (normalizeSite (o n) (d n))
  have pr : Tendsto (fun n => (empirical (P n) (hp n) (g n)).map measurable_fst.aemeasurable)
      atTop (𝓝 (μ.map measurable_fst.aemeasurable)) :=
    (ProbabilityMeasure.continuous_map (continuous_fst (X := Plane) (Y := A))).continuousAt.tendsto.comp weak
  have xy : Tendsto site atTop (𝓝 (μ.map measurable_fst.aemeasurable)) := by
    apply pr.congr
    intro n
    exact empirical_map_eq (P n) (hp n) (g n) measurable_fst
  obtain ⟨ψ,r,hψ,hr,rzero,inner,outer⟩ := shrinking_disk_atom_mass xy z
  let F : Set (Plane × A) := {p | p.1=z}
  let m := (μ : Measure (Plane × A)).real F
  have mz : (μ.map measurable_fst.aemeasurable : Measure Plane).real {z} = m := by
    change (((μ : Measure (Plane × A)).map Prod.fst) {z}).toReal = _
    rw [Measure.map_apply measurable_fst (measurableSet_singleton z)]
    rfl
  rw [mz] at inner outer
  let Q' k := zoomSites (P (ψ k)) (o (ψ k)) (d (ψ k)) z (r k)
  have iq : Tendsto (fun k => ((Q' k).card:ℝ)/(P (ψ k)).card) atTop (𝓝 m) :=
    inner.congr fun k => zoomSites_fraction (P (ψ k)) (hp _) _ _ _ _
  have ib : Tendsto (fun k => ((zoomSites (P (ψ k)) (o (ψ k)) (d (ψ k)) z (3*r k)).card:ℝ)/(P (ψ k)).card)
      atTop (𝓝 m) := outer.congr fun k => zoomSites_fraction (P (ψ k)) (hp _) _ _ _ _
  have nQ : NearExtremal Q' := nearExtremal_zoomSites (near.subsequence hψ.tendsto_atTop)
    (fun n => hp (ψ n)) (o ∘ ψ) (d ∘ ψ) r (fun n => hd (ψ n)) hr z atom iq ib
  obtain ⟨N,hN⟩ := eventually_atTop.mp (nQ.growth.eventually_ge_atTop 2)
  let t (k : ℕ) := k+N
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h N
  let σ := ψ ∘ t
  have hσ : StrictMono σ := hψ.comp ht
  let rad := r ∘ t
  let Q n := zoomSites (P (σ n)) (o (σ n)) (d (σ n)) z (rad n)
  have size n : 2 ≤ (Q n).card := hN (t n) (Nat.le_add_left N n)
  have nonempty n : (Q n).Nonempty := Finset.card_pos.mp (by have := size n; omega)
  have sub n : Q n ⊆ P (σ n) := filter_subset ..
  have geom : NearExtremal Q := nQ.subsequence ht.tendsto_atTop
  obtain ⟨τ,η,hτ,law,cond⟩ := extract_zoom_attribute_law (P ∘ σ) Q (fun n => hp (σ n))
    nonempty sub (fun n => g (σ n)) z rad (rzero.comp ht.tendsto_atTop)
    (fun _ _ hx => (mem_filter.mp hx).2) μ (weak.comp hσ.tendsto_atTop) (iq.comp ht.tendsto_atTop)
  exact ⟨σ ∘ τ,rad ∘ τ,η,hσ.comp hτ,fun n => hr (t (τ n)),(rzero.comp ht.tendsto_atTop).comp hτ.tendsto_atTop,
    fun n => sub (τ n),fun n => size (τ n),geom.subsequence hτ.tendsto_atTop,(iq.comp ht.tendsto_atTop).comp hτ.tendsto_atTop,
    fun n => nonempty (τ n),law,cond⟩

end
end ErdosPinnedDistances
