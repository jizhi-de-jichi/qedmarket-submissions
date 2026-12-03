import Conjectures.ErdosPinnedDistances
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex

/-! Farthest-site cells and a direct linear bound for their triple vertices. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset Set
noncomputable section
open Classical

def farthestCell (P : Finset Plane) (u : Plane) : Set Plane :=
  {x | ∀ z ∈ P, dist x z ≤ dist x u}

def hullVertices (P : Finset Plane) : Finset Plane :=
  P.filter (· ∈ (convexHull ℝ (P : Set Plane)).extremePoints ℝ)

private theorem dist_sq (x y : Plane) :
    dist x y ^ 2 = (x 0-y 0)^2 + (x 1-y 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

private def powerDifference (u z x : Plane) :=
  2*x 0*(z 0-u 0) + 2*x 1*(z 1-u 1) - (z 0^2+z 1^2-u 0^2-u 1^2)

private theorem power_eq (u z x : Plane) :
    powerDifference u z x = dist x u ^ 2 - dist x z ^ 2 := by
  rw [dist_sq,dist_sq]; unfold powerDifference; ring

theorem farthestCell_convex (P : Finset Plane) (u : Plane) : Convex ℝ (farthestCell P u) := by
  intro x hx y hy a b ha hb hab z hz
  have h₁ : 0 ≤ powerDifference u z x := by rw [power_eq]; exact sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hx z hz) 2)
  have h₂ : 0 ≤ powerDifference u z y := by rw [power_eq]; exact sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hy z hz) 2)
  have hmix : powerDifference u z (a • x + b • y) =
      a*powerDifference u z x + b*powerDifference u z y := by
    simp [powerDifference, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (z 0^2+z 1^2-u 0^2-u 1^2) * (sub_eq_zero.mpr hab)
  have hp := add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)
  rw [← hmix,power_eq] at hp
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) dist_nonneg (sub_nonneg.mp hp)

theorem farthestCell_closed (P : Finset Plane) (u : Plane) : IsClosed (farthestCell P u) := by
  have he : farthestCell P u = ⋂ z ∈ (P : Set Plane), {x | dist x z ≤ dist x u} := by
    ext x; simp [farthestCell]
  rw [he]
  exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_le
    (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- Every farthest site, including a tied site, is an extreme point of the sample hull. -/
theorem farthest_mem_hullVertices {P : Finset Plane} {x u : Plane}
    (hu : u ∈ P) (hx : x ∈ farthestCell P u) : u ∈ hullVertices P := by
  apply mem_filter.mpr ⟨hu,?_⟩
  have hsub : convexHull ℝ (P : Set Plane) ⊆ Metric.closedBall x (dist x u) := by
    apply convexHull_min _ (convex_closedBall _ _)
    exact fun z hz => Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hx z hz)
  apply inter_extremePoints_subset_extremePoints_of_subset hsub
  refine ⟨subset_convexHull ℝ _ hu,?_⟩
  rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere]
  exact Metric.mem_sphere.mpr (dist_comm ..)

def conflicts (P : Finset Plane) (u : Plane) (T : Set Plane) : Finset Plane :=
  P.filter fun z => ∃ x ∈ interior T, dist x u < dist x z

theorem conflict_of_boundary {P : Finset Plane} {u z x : Plane} {T : Set Plane}
    (hz : z ∈ P) (hx : x ∈ closure (interior T)) (hbeat : dist x u < dist x z) :
    z ∈ conflicts P u T := by
  apply mem_filter.mpr ⟨hz,?_⟩
  have hop : IsOpen {v : Plane | dist v u < dist v z} :=
    isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  exact (closure_inter_open_nonempty_iff hop).mp ⟨x,hx,hbeat⟩

theorem avoids_conflicts {P R : Finset Plane} {u : Plane} {T : Set Plane}
    (hT : T ⊆ farthestCell R u) : Disjoint R (conflicts P u T) := by
  apply Finset.disjoint_left.mpr
  intro z hz hbeat
  obtain ⟨x,hx,hh⟩ := (mem_filter.mp hbeat).2
  exact hh.not_ge (hT (interior_subset hx) _ hz)

/-- If two farthest disks share a site, their centers are separated by the
perpendicular-bisector inequalities of each other site of contact. -/
private theorem shared_site_side {P : Finset Plane} {x y a b : Plane} (ha : a ∈ P)
    (hxa : dist x a = dist x b) (hy : y ∈ farthestCell P b) :
    0 ≤ (y 0-x 0)*(a 0-b 0) + (y 1-x 1)*(a 1-b 1) := by
  have hx : powerDifference b a x = 0 := by rw [power_eq,hxa,sub_self]
  have h : 0 ≤ powerDifference b a y := by rw [power_eq]; exact sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hy a ha) 2)
  unfold powerDifference at hx h
  nlinarith

/-- The sign of the height of the opposite side above the middle vertex. -/
def crossHeight (a b c : Plane) :=
  (c 0 - b 0)*(a 1-b 1) + (b 0 - a 0)*(c 1-b 1)

private theorem middle_vertical_order {P : Finset Plane} {x y a b c : Plane}
    (ha : a ∈ P) (hc : c ∈ P) (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (hxa : dist x a = dist x b) (hxc : dist x c = dist x b) (hy : y ∈ farthestCell P b) :
    0 ≤ (y 1-x 1) * crossHeight a b c := by
  have hA := shared_site_side ha hxa hy
  have hC := shared_site_side hc hxc hy
  unfold crossHeight
  nlinarith only [mul_nonneg (sub_nonneg.mpr hbc.le) hA, mul_nonneg (sub_nonneg.mpr hab.le) hC]

structure MiddleContact (P : Finset Plane) (x b : Plane) (positive : Bool) : Prop where
  farthest : x ∈ farthestCell P b
  witnesses : ∃ a ∈ P, ∃ c ∈ P, a 0 < b 0 ∧ b 0 < c 0 ∧
    dist x a = dist x b ∧ dist x c = dist x b ∧
    (if positive then 0 < crossHeight a b c else crossHeight a b c < 0)

/-- A hull vertex receives at most one triple center from above and one from below
when charged the middle site in horizontal order. -/
theorem MiddleContact.unique {P : Finset Plane} {x y b : Plane} {s : Bool}
    (h : MiddleContact P x b s) (h' : MiddleContact P y b s) : x = y := by
  obtain ⟨a,ha,c,hc,hab,hbc,hxa,hxc,hsgn⟩ := h.witnesses
  obtain ⟨a',ha',c',hc',hab',hbc',hya,hyc,hsgn'⟩ := h'.witnesses
  have H := middle_vertical_order ha hc hab hbc hxa hxc h'.farthest
  have H' := middle_vertical_order ha' hc' hab' hbc' hya hyc h.farthest
  have h₁ : x 1 = y 1 := by
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsgn hsgn' <;>
      nlinarith [mul_nonneg_iff.mp H, mul_nonneg_iff.mp H']
  have L := shared_site_side ha hxa h'.farthest
  have R := shared_site_side hc hxc h'.farthest
  rw [h₁,sub_self,zero_mul,add_zero] at L R
  have h₀ : x 0 = y 0 := by
    rcases mul_nonneg_iff.mp L with L | L <;> rcases mul_nonneg_iff.mp R with R | R <;> linarith
  apply PiLp.ext
  intro i
  fin_cases i <;> assumption

private theorem crossHeight_ne {P : Finset Plane} {a b c x : Plane}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (hfar : x ∈ farthestCell P b) : crossHeight a b c ≠ 0 := by
  intro hz
  have hpos : 0 < c 0 - a 0 := by linarith
  have hseg : b ∈ openSegment ℝ a c := by
    refine ⟨(c 0-b 0)/(c 0-a 0),(b 0-a 0)/(c 0-a 0),
      div_pos (sub_pos.mpr hbc) hpos,div_pos (sub_pos.mpr hab) hpos,?_,?_⟩
    · field_simp; ring
    · apply PiLp.ext
      intro i
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      fin_cases i
      · dsimp; field_simp; ring
      · dsimp; field_simp; unfold crossHeight at hz; linarith
  have hex := (mem_filter.mp (farthest_mem_hullVertices hb hfar)).2
  have he := hex.2 (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hc) hseg
  exact hab.ne (congrArg (fun z : Plane => z 0) he)

def TripleCenter (P : Finset Plane) (x : Plane) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    x ∈ farthestCell P a ∧ x ∈ farthestCell P b ∧ x ∈ farthestCell P c

private theorem middle_contact_of_triple {P : Finset Plane} {x : Plane}
    (hproj : Set.InjOn (fun y : Plane => y 0) (P : Set Plane)) (hx : TripleCenter P x) :
    ∃ b ∈ hullVertices P, ∃ s : Bool, MiddleContact P x b s := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hbc,hac,hA,hB,hC⟩ := hx
  have make (a b c : Plane) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
      (hl : a 0 < b 0) (hr : b 0 < c 0) (hA : x ∈ farthestCell P a)
      (hB : x ∈ farthestCell P b) (hC : x ∈ farthestCell P c) :
      ∃ b ∈ hullVertices P, ∃ s : Bool, MiddleContact P x b s := by
    have h₁ := (hB _ ha).antisymm (hA _ hb)
    have h₂ := (hB _ hc).antisymm (hC _ hb)
    rcases (crossHeight_ne ha hb hc hl hr hB).lt_or_gt with hn | hp
    · exact ⟨b,farthest_mem_hullVertices hb hB,false,hB,a,ha,c,hc,hl,hr,h₁,h₂,hn⟩
    · exact ⟨b,farthest_mem_hullVertices hb hB,true,hB,a,ha,c,hc,hl,hr,h₁,h₂,hp⟩
  have ab := (hproj.ne ha hb hab).lt_or_gt
  have bc := (hproj.ne hb hc hbc).lt_or_gt
  have ac := (hproj.ne ha hc hac).lt_or_gt
  dsimp at ab bc ac
  rcases ab with ab | ba <;> rcases bc with bc | cb <;> rcases ac with ac | ca <;>
    first | exact make _ _ _ ha hb hc ab bc hA hB hC
          | exact make _ _ _ ha hc hb ac cb hA hC hB
          | exact make _ _ _ hb ha hc ba ac hB hA hC
          | exact make _ _ _ hb hc ha bc ca hB hC hA
          | exact make _ _ _ hc ha hb ca ab hC hA hB
          | exact make _ _ _ hc hb ha cb ba hC hB hA

/-- In a generic horizontal frame, each finite family of triple centers has at most
two centers per extreme site. This gives a direct planar count without an Euler formula. -/
theorem triple_centers_le (P V : Finset Plane)
    (hproj : Set.InjOn (fun y : Plane => y 0) (P : Set Plane))
    (hV : ∀ x ∈ V, TripleCenter P x) : V.card ≤ 2*(hullVertices P).card := by
  choose b hb s hs using (fun x : V => middle_contact_of_triple hproj (hV x x.property))
  let f : V → ((hullVertices P) × Bool) := fun x => (⟨b x,hb x⟩, s x)
  have hInj : Function.Injective f := by
    intro x y he
    have he₁ : b x = b y := congrArg (fun p : (hullVertices P) × Bool => (p.1 : Plane)) he
    have he₂ : s x = s y := congrArg Prod.snd he
    apply Subtype.ext
    exact (hs x).unique (he₁.symm ▸ he₂.symm ▸ hs y)
  simpa [mul_comm] using Fintype.card_le_of_injective f hInj

end
end HullSampling
end ErdosPinnedDistances
