import Conjectures.ErdosPinnedDistanceHullSpatialGraph
import Conjectures.ErdosPinnedDistanceNormalizeNode

/-! The original rank labels preserve both spatial orders under every node normalization. -/

namespace ErdosPinnedDistances.HullSampling
open MeasureTheory Filter Set Finset
open scoped Topology
noncomputable section
open Classical

abbrev RankedSite := Plane × RankSquare

def rankCoord (j : Fin 2) (s : RankSquare) : ℝ := ![(s.1:ℝ),(s.2:ℝ)] j

def axisCoord (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) (j : Fin 2) (x : Plane) : ℝ :=
  ![(sectorRanks frame i x).1,(sectorRanks frame i x).2] j

theorem continuous_rankCoord (j : Fin 2) : Continuous (rankCoord j) := by
  fin_cases j
  · exact continuous_subtype_val.comp continuous_fst
  · exact continuous_subtype_val.comp continuous_snd

theorem continuous_axisCoord (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) (j : Fin 2) :
    Continuous (axisCoord e.toLinearEquiv i j) := by
  have proj (n : ℝ × ℝ) : Continuous (fun x : Plane => project n (e x)) :=
    (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp e.continuous)).add
      (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp e.continuous))
  fin_cases j
  · exact proj _
  · exact (proj _).neg

theorem axisCoord_normalize (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) (j : Fin 2) (o x : Plane) (d : ℝ) :
    axisCoord frame i j (normalizeSite o d x) = d⁻¹*(axisCoord frame i j x-axisCoord frame i j o) := by
  fin_cases j <;> simp [axisCoord,sectorRanks,project,normalizeSite] <;> ring

theorem rankCoord_label_le_iff {P : Finset Plane} {frame : Plane ≃ₗ[ℝ] Plane} {i : Fin 8}
    (hg : GenericSectorRanks P frame i) (j : Fin 2) {x y : Plane} (hx : x ∈ P) (hy : y ∈ P) :
    rankCoord j (rankLabel P frame i hg x) ≤ rankCoord j (rankLabel P frame i hg y) ↔
      axisCoord frame i j x ≤ axisCoord frame i j y := by
  fin_cases j
  · exact siteRank_le_iff _ _ hg.1 hx hy
  · exact siteRank_le_iff _ _ hg.2 hx hy

def rankAgreement (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) : Set (RankedSite × RankedSite) := {w | ∀ j : Fin 2,
  let v := axisCoord e.toLinearEquiv i j
  let u := rankCoord j
  (v w.1.1 ≤ v w.2.1 ∧ u w.1.2 ≤ u w.2.2) ∨ (v w.2.1 ≤ v w.1.1 ∧ u w.2.2 ≤ u w.1.2)}

theorem isClosed_rankAgreement (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) : IsClosed (rankAgreement e i) := by
  rw [show rankAgreement e i = ⋂ j : Fin 2, {w : RankedSite × RankedSite |
    (axisCoord e.toLinearEquiv i j w.1.1 ≤ axisCoord e.toLinearEquiv i j w.2.1 ∧ rankCoord j w.1.2 ≤ rankCoord j w.2.2) ∨
    (axisCoord e.toLinearEquiv i j w.2.1 ≤ axisCoord e.toLinearEquiv i j w.1.1 ∧ rankCoord j w.2.2 ≤ rankCoord j w.1.2)} by ext w; simp [rankAgreement]]
  apply isClosed_iInter
  intro j
  have v := continuous_axisCoord e i j
  have u := continuous_rankCoord j
  have vl : Continuous (fun w : RankedSite × RankedSite => axisCoord e.toLinearEquiv i j w.1.1) := v.comp (continuous_fst.comp continuous_fst)
  have vr : Continuous (fun w : RankedSite × RankedSite => axisCoord e.toLinearEquiv i j w.2.1) := v.comp (continuous_fst.comp continuous_snd)
  have ul : Continuous (fun w : RankedSite × RankedSite => rankCoord j w.1.2) := u.comp (continuous_snd.comp continuous_fst)
  have ur : Continuous (fun w : RankedSite × RankedSite => rankCoord j w.2.2) := u.comp (continuous_snd.comp continuous_snd)
  exact ((isClosed_le vl vr).inter (isClosed_le ul ur)).union ((isClosed_le vr vl).inter (isClosed_le ur ul))

def nodeAttributes (P : Finset Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8)
    (hg : GenericSectorRanks P e.toLinearEquiv i) (o : Plane) (d : ℝ) (x : Plane) : RankedSite :=
  (normalizeSite o d x,rankLabel P e.toLinearEquiv i hg x)

theorem node_rank_agreement (P Q : ℕ → Finset Plane) (hq : ∀ n, (Q n).Nonempty) (hs : ∀ n, Q n ⊆ P n)
    (e : Plane ≃ₗᵢ[ℝ] Plane) (i : Fin 8) (hg : ∀ n, GenericSectorRanks (P n) e.toLinearEquiv i)
    (o : ℕ → Plane) (d : ℕ → ℝ) (hd : ∀ n, 0<d n) {μ : ProbabilityMeasure RankedSite}
    (hw : Tendsto (fun n => empirical (Q n) (hq n) (nodeAttributes (P n) e i (hg n) (o n) (d n))) atTop (𝓝 μ)) :
    rankAgreement e i ∈ ae ((μ : Measure RankedSite).prod (μ : Measure RankedSite)) := by
  let g n := nodeAttributes (P n) e i (hg n) (o n) (d n)
  let q n := empirical (Q n) (hq n) (g n)
  have hp : Tendsto (fun n => (q n).prod (q n)) atTop (𝓝 (μ.prod μ)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hw.prodMk_nhds hw)
  have h0 (n : ℕ) : ((q n).prod (q n) : Measure (RankedSite × RankedSite)) (rankAgreement e i)ᶜ = 0 := by
    change ∀ᵐ w ∂(q n : Measure RankedSite).prod (q n : Measure RankedSite), w ∈ rankAgreement e i
    apply (Measure.ae_prod_iff_ae_ae (isClosed_rankAgreement e i).measurableSet).mpr
    apply empirical_ae
    intro x hx
    apply empirical_ae
    intro y hy j
    let v := axisCoord e.toLinearEquiv i j
    have H (a b : Plane) (ha : a ∈ Q n) (hb : b ∈ Q n) (hv : v a ≤ v b) :
        v (g n a).1 ≤ v (g n b).1 ∧ rankCoord j (g n a).2 ≤ rankCoord j (g n b).2 := by
      refine ⟨?_,(rankCoord_label_le_iff (hg n) j (hs n ha) (hs n hb)).mpr hv⟩
      change axisCoord _ _ _ (normalizeSite _ _ a) ≤ axisCoord _ _ _ (normalizeSite _ _ b)
      rw [axisCoord_normalize,axisCoord_normalize]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hv _) (inv_nonneg.mpr (hd n).le)
    exact (le_total (v x) (v y)).imp (H x y hx hy) (H y x hy hx)
  have H := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp (isClosed_rankAgreement e i).isOpen_compl
  change ((μ : Measure RankedSite).prod (μ : Measure RankedSite)) (rankAgreement e i)ᶜ ≤
    atTop.liminf (fun n => ((q n).prod (q n) : Measure (RankedSite × RankedSite)) (rankAgreement e i)ᶜ) at H
  change ((μ : Measure RankedSite).prod (μ : Measure RankedSite)) (rankAgreement e i)ᶜ = 0
  simp only [h0,liminf_const,nonpos_iff_eq_zero] at H
  exact H

end
end ErdosPinnedDistances.HullSampling
