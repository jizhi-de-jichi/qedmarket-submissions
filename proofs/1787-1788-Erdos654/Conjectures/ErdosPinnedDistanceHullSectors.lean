import Conjectures.ErdosPinnedDistanceHullGeometry
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

/-! Eight supporting-normal sectors give eight coordinatewise chain orders on the hull. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset Set
noncomputable section
open Classical

private abbrev Vec := ℝ × ℝ

/-- Successive adjacent pairs of normals in an octagonal fan. -/
def sectorNormals (i : Fin 8) : Vec × Vec :=
  match i.val with
  | 0 => ((1, 0), (1, 1))
  | 1 => ((1, 1), (0, 1))
  | 2 => ((0, 1), (-1, 1))
  | 3 => ((-1, 1), (-1, 0))
  | 4 => ((-1, 0), (-1, -1))
  | 5 => ((-1, -1), (0, -1))
  | 6 => ((0, -1), (1, -1))
  | _ => ((1, -1), (1, 0))

def project (v : Vec) (p : Plane) := v.1*p 0 + v.2*p 1

/-- The two rank coordinates defining the double sector use opposite signs on adjacent normals. -/
def sectorRanks (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) (p : Plane) : ℝ × ℝ :=
  (project (sectorNormals i).1 (frame p), -project (sectorNormals i).2 (frame p))

def sectorComparable (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) (p q : Plane) : Prop :=
  sectorRanks frame i p ≤ sectorRanks frame i q ∨ sectorRanks frame i q ≤ sectorRanks frame i p

private theorem octants (a b : ℝ) : ∃ (i : Fin 8) (r s : ℝ), 0 ≤ r ∧ 0 ≤ s ∧
    a = r*(sectorNormals i).1.1 + s*(sectorNormals i).2.1 ∧
    b = r*(sectorNormals i).1.2 + s*(sectorNormals i).2.2 := by
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rcases le_or_gt b a with h | h
    · exact ⟨0,a-b,b,by linarith,hb,by norm_num [sectorNormals],by norm_num [sectorNormals]⟩
    · exact ⟨1,a,b-a,ha,by linarith,by norm_num [sectorNormals],by norm_num [sectorNormals]⟩
  · rcases le_or_gt (-b) a with h | h
    · exact ⟨7,-b,a+b,by linarith,by linarith,by norm_num [sectorNormals],by norm_num [sectorNormals]⟩
    · exact ⟨6,-a-b,a,by linarith,ha,by norm_num [sectorNormals],by norm_num [sectorNormals]⟩
  · rcases le_or_gt (-a) b with h | h
    · exact ⟨2,a+b,-a,by linarith,by linarith,by norm_num [sectorNormals],by norm_num [sectorNormals]⟩
    · exact ⟨3,b,-a-b,hb,by linarith,by norm_num [sectorNormals],by norm_num [sectorNormals]⟩
  · rcases le_or_gt a b with h | h
    · exact ⟨4,b-a,-b,by linarith,by linarith,by norm_num [sectorNormals],by norm_num [sectorNormals]⟩
    · exact ⟨5,-a,a-b,by linarith,by linarith,by norm_num [sectorNormals],by norm_num [sectorNormals]⟩

private theorem exposing_form (S : Finset Plane) {x : Plane} (hx : x ∈ hullVertices S) :
    ∃ f : Plane →L[ℝ] ℝ, ∀ y ∈ S, y ≠ x → f y < f x := by
  have he := (mem_filter.mp hx).2
  have h := (convex_convexHull ℝ (S : Set Plane)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp he
  have hsub : (S.erase x : Set Plane) ⊆ convexHull ℝ (S : Set Plane) \ {x} := by
    intro y hy
    obtain ⟨hn,hs⟩ := mem_erase.mp hy
    exact ⟨subset_convexHull ℝ _ hs,hn⟩
  have hno : x ∉ convexHull ℝ (S.erase x : Set Plane) := fun hx => h.2 ((convexHull_mono hsub) hx)
  obtain ⟨f,t,hlo,hhi⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (S.erase x : Set Plane)) ((S.erase x).finite_toSet.isClosed_convexHull ℝ) hno
  exact ⟨f,fun y hy hne => (hlo y (subset_convexHull ℝ _ (mem_erase_of_ne_of_mem hne hy))).trans hhi⟩

private theorem form_coords (frame : Plane ≃ₗ[ℝ] Plane) (f : Plane →L[ℝ] ℝ) :
    ∃ a b : ℝ, ∀ x, f x = a*(frame x) 0+b*(frame x) 1 := by
  let g := f.toLinearMap.comp frame.symm.toLinearMap
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  refine ⟨g (e 0),g (e 1),?_⟩
  intro x
  have h := congrArg g (e.toBasis.sum_repr (frame x))
  simp only [Fin.sum_univ_two,map_add,map_smul,smul_eq_mul] at h
  change (frame x) 0*g (e 0)+(frame x) 1*g (e 1) = g (frame x) at h
  have hg : g (frame x) = f x := by simp [g]
  rw [← hg,← h]; ring

def exposedSector (S : Finset Plane) (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) : Finset Plane :=
  (hullVertices S).filter fun x => ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ ∀ y ∈ S, y ≠ x →
    r*(sectorRanks frame i y).1 - s*(sectorRanks frame i y).2 <
    r*(sectorRanks frame i x).1 - s*(sectorRanks frame i x).2

theorem hull_sector_cover (S : Finset Plane) (frame : Plane ≃ₗ[ℝ] Plane) :
    hullVertices S ⊆ univ.biUnion (exposedSector S frame) := by
  intro x hx
  obtain ⟨f,hf⟩ := exposing_form S hx
  obtain ⟨a,b,hab⟩ := form_coords frame f
  obtain ⟨i,r,s,hr,hs,ha,hb⟩ := octants a b
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,r,s,hr,hs,?_⟩⟩
  intro y hy hne
  have h := hf y hy hne
  rw [hab,hab,ha,hb] at h
  dsimp [sectorRanks,project]
  linarith only [h]

theorem exposed_sector_chain (S : Finset Plane) (frame : Plane ≃ₗ[ℝ] Plane) (i : Fin 8) :
    ∀ x ∈ exposedSector S frame i, ∀ y ∈ exposedSector S frame i, sectorComparable frame i x y := by
  intro x hx y hy
  obtain ⟨hxH,r,s,hr,hs,hx⟩ := mem_filter.mp hx
  obtain ⟨hyH,r',s',hr',hs',hy⟩ := mem_filter.mp hy
  by_cases hxy : x=y
  · simp [hxy,sectorComparable]
  have h₁ := hx y (mem_filter.mp hyH).1 (Ne.symm hxy)
  have h₂ := hy x (mem_filter.mp hxH).1 hxy
  change ((_ ≤ _) ∧ (_ ≤ _)) ∨ ((_ ≤ _) ∧ (_ ≤ _))
  by_contra! h
  rcases le_total (sectorRanks frame i x).1 (sectorRanks frame i y).1 with H | H
  · have H' := (h.1 H).le
    linarith [mul_le_mul_of_nonneg_left H hr,mul_le_mul_of_nonneg_left H' hs]
  · have H' := (h.2 H).le
    linarith [mul_le_mul_of_nonneg_left H hr',mul_le_mul_of_nonneg_left H' hs']

theorem hull_le_sum_sector (S : Finset Plane) (frame : Plane ≃ₗ[ℝ] Plane) :
    (hullVertices S).card ≤ ∑ i : Fin 8, (exposedSector S frame i).card :=
  (Finset.card_le_card (hull_sector_cover S frame)).trans card_biUnion_le

end
end HullSampling
end ErdosPinnedDistances
