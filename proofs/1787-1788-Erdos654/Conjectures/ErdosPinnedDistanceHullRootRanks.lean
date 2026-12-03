import Conjectures.ErdosPinnedDistanceHullRankBridge
import Conjectures.ErdosPinnedDistanceHullSiteRank
import Conjectures.ErdosPinnedDistanceHullDirectionLaw

/-! Canonical coordinate ranks in one common sector at the root. -/

namespace ErdosPinnedDistances.HullSampling
open MeasureTheory Filter Set Finset
open scoped Topology
noncomputable section
open Classical

abbrev RankSquare := (↥(Set.Icc (0:ℝ) 1)) × (↥(Set.Icc (0:ℝ) 1))

def squareComparable : Set (RankSquare × RankSquare) := {z | z.1 ≤ z.2 ∨ z.2 ≤ z.1}

theorem isClosed_squareComparable : IsClosed squareComparable :=
  (isClosed_le continuous_fst continuous_snd).union (isClosed_le continuous_snd continuous_fst)

def GenericSectorRanks (P : Finset Plane) (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) :=
  Set.InjOn (fun x => (sectorRanks frame i x).1) P ∧ Set.InjOn (fun x => (sectorRanks frame i x).2) P

theorem genericSectorRanks_of_axes (P : Finset Plane) (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8)
    (h : ∀ n ∈ ({(sectorNormals i).1,(sectorNormals i).2} : Finset _),
      Set.InjOn (fun x => project n (frame x)) P) : GenericSectorRanks P frame i := by
  refine ⟨h _ (by simp),?_⟩
  intro x hx y hy he
  apply h _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hx hy
  exact neg_injective he

def rankLabel (P : Finset Plane) (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8)
    (h : GenericSectorRanks P frame i) (x : Plane) : RankSquare :=
  (⟨siteRank _ _ h.1 x,siteRank_mem_unit _ _ _ _⟩,⟨siteRank _ _ h.2 x,siteRank_mem_unit _ _ _ _⟩)

theorem rankLabel_comparable {P : Finset Plane} {frame : Plane ≃ₗ[ℝ] Plane} {i : Fin 8}
    (h : GenericSectorRanks P frame i) {x y : Plane} (hx : x ∈ P) (hy : y ∈ P) :
    (rankLabel P frame i h x,rankLabel P frame i h y) ∈ squareComparable ↔ sectorComparable frame i x y := by
  change (_ ∧ _) ∨ (_ ∧ _) ↔ (_ ∧ _) ∨ (_ ∧ _)
  exact or_congr (and_congr (siteRank_le_iff _ _ h.1 hx hy) (siteRank_le_iff _ _ h.2 hx hy))
    (and_congr (siteRank_le_iff _ _ h.1 hy hx) (siteRank_le_iff _ _ h.2 hy hx))

theorem empirical_map_eq {A X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Finset A) (hp : P.Nonempty) (g : A → X) {f : X → Y} (hf : Measurable f) :
    (empirical P hp g).map hf.aemeasurable = empirical P hp (fun a => f (g a)) := by
  apply Subtype.ext
  change Measure.map f (empirical P hp g : Measure X) = (empirical P hp (fun a => f (g a)) : Measure Y)
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply hf hB,empirical_apply _ _ _ _ (hf hB),empirical_apply _ _ _ _ hB]
  rfl

theorem canonical_root_ranks (P : ℕ → Finset Plane) (s : ℕ → ℕ) (hp : ∀ n, (P n).Nonempty)
    (hP : ∀ n, NoFourCocircular (P n))
    (hs : ∀ n, ∀ a ∈ P n, ∀ b ∈ P n, a ≠ b →
      ((P n).filter (fun c => Collinear ℝ ({a,b,c} : Set Plane))).card ≤ s n)
    (hn : Tendsto (fun n => (P n).card) atTop atTop)
    (he : Tendsto (fun n => exceptionalPairs (P n)/((P n).card:ℝ)^2) atTop (𝓝 0))
    (hl : Tendsto (fun n => (s n:ℝ)/(P n).card) atTop (𝓝 0))
    (frame : Plane ≃ₗ[ℝ] Plane) (hframe : ∀ k i, GenericSectorRanks (P k) frame i) :
    ∃ (φ : ℕ → ℕ) (i : Fin 8) (ρ : ProbabilityMeasure RankSquare) (δ : ℝ),
      StrictMono φ ∧ 0<δ ∧
      Tendsto (fun k => empirical (P (φ k)) (hp (φ k)) (rankLabel _ frame i (hframe (φ k) i))) atTop (𝓝 ρ) ∧
      ρ.map (f := fun z : RankSquare => (z.1 : ℝ)) (by fun_prop) = unitRankLaw ∧ ρ.map (f := fun z : RankSquare => (z.2 : ℝ)) (by fun_prop) = unitRankLaw ∧
      ∃ᶠ m in atTop, δ*m ≤ ∫ v, (chainLength squareComparable v : ℝ) ∂(sampleLaw m ρ : Measure (Fin m → RankSquare)) := by
  let g k i := rankLabel (P k) frame i (hframe k i)
  let law k i := empirical (P k) (hp k) (g k i)
  obtain ⟨r,φ,hφ,H⟩ := CompactSpace.tendsto_subseq law
  have hw (i : Fin 8) : Tendsto (fun k => law (φ k) i) atTop (𝓝 (r i)) :=
    (continuous_apply i).continuousAt.tendsto.comp H
  obtain ⟨δ,hδ,h⟩ := frequent_limit_rank_chain (X := RankSquare)
  obtain ⟨i,hi⟩ := h (P ∘ φ) (s ∘ φ) (fun k => hp (φ k)) (fun k => hP (φ k)) (fun k => hs (φ k))
    (hn.comp hφ.tendsto_atTop) (he.comp hφ.tendsto_atTop) (hl.comp hφ.tendsto_atTop)
    frame (fun _ => squareComparable) (fun k => g (φ k)) r (fun _ => isClosed_squareComparable)
    (fun k i _ hx _ hy => (rankLabel_comparable (hframe (φ k) i) hx hy).mpr) hw
  refine ⟨φ,i,r i,δ,hφ,hδ,hw i,?_,?_,hi⟩
  · have hm : Continuous (fun z : RankSquare => (z.1:ℝ)) := continuous_subtype_val.comp continuous_fst
    have HA := (ProbabilityMeasure.continuous_map hm).continuousAt.tendsto.comp (hw i)
    have HB := (tendsto_siteRank P hp (fun _ x => (sectorRanks frame i x).1) (fun k => (hframe k i).1) hn).comp hφ.tendsto_atTop
    apply tendsto_nhds_unique HA
    exact HB.congr fun k => (empirical_map_eq (P (φ k)) _ _ hm.measurable).symm
  · have hm : Continuous (fun z : RankSquare => (z.2:ℝ)) := continuous_subtype_val.comp continuous_snd
    have HA := (ProbabilityMeasure.continuous_map hm).continuousAt.tendsto.comp (hw i)
    have HB := (tendsto_siteRank P hp (fun _ x => (sectorRanks frame i x).2) (fun k => (hframe k i).2) hn).comp hφ.tendsto_atTop
    apply tendsto_nhds_unique HA
    exact HB.congr fun k => (empirical_map_eq (P (φ k)) _ _ hm.measurable).symm

end
end ErdosPinnedDistances.HullSampling
