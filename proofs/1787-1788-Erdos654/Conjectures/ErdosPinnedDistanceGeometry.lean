import Conjectures.ErdosPinnedDistances
import Mathlib.Geometry.Euclidean.Circumcenter

/-! Carrier lines in the arbitrary-collinearity proof and the circle obstruction in the
general-position proof. -/

namespace ErdosPinnedDistances
open Finset AffineSubspace EuclideanGeometry
noncomputable section
open Classical

private theorem three_on_circle {a b c : Plane} (h : ¬Collinear ℝ ({a,b,c} : Set Plane)) :
    ∃ o : Plane, dist o a = dist o b ∧ dist o a = dist o c := by
  let T : Affine.Simplex ℝ Plane 2 := ⟨![a,b,c], affineIndependent_iff_not_collinear_set.mpr h⟩
  have h0 : dist T.circumcenter a = T.circumradius := T.dist_circumcenter_eq_circumradius' 0
  have h1 : dist T.circumcenter b = T.circumradius := T.dist_circumcenter_eq_circumradius' 1
  have h2 : dist T.circumcenter c = T.circumradius := T.dist_circumcenter_eq_circumradius' 2
  exact ⟨_, h0.trans h1.symm, h0.trans h2.symm⟩

/-- Four distinct endpoints reflected in a common axis share a carrier line when no four
sites are cocircular. The circumcenter of any noncollinear triple would serve all four. -/
theorem reflected_pairs_collinear {P : Finset Plane} (h : NoFourCocircular P)
    {a b c d : Plane} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (axis : perpBisector a b = perpBisector c d) : Collinear ℝ ({a,b,c,d} : Set Plane) := by
  have h4 (o : Plane) (h₁ : dist o a = dist o b) (h₂ : dist o a = dist o c)
      (h₃ : dist o c = dist o d) : False := by
    have hs : ({a,b,c,d} : Finset Plane) ⊆ P.filter (fun z => dist o z = dist o a) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨ha,rfl⟩
      · exact mem_filter.mpr ⟨hb,h₁.symm⟩
      · exact mem_filter.mpr ⟨hc,h₂.symm⟩
      · exact mem_filter.mpr ⟨hd,(h₂.trans h₃).symm⟩
    have hcard := (card_le_card hs).trans (h o (dist o a))
    simp [hab,hac,had,hbc,hbd,hcd] at hcard
  have same (o : Plane) (h₁ : dist o a = dist o b) : dist o c = dist o d := by
    apply mem_perpBisector_iff_dist_eq.mp
    rw [← axis]; exact mem_perpBisector_iff_dist_eq.mpr h₁
  have hc' : Collinear ℝ ({a,b,c} : Set Plane) := by
    by_contra hn
    obtain ⟨o,h₁,h₂⟩ := three_on_circle hn
    exact h4 o h₁ h₂ (same o h₁)
  have hd' : Collinear ℝ ({a,b,d} : Set Plane) := by
    by_contra hn
    obtain ⟨o,h₁,h₂⟩ := three_on_circle hn
    have h₃ := same o h₁
    exact h4 o h₁ (h₂.trans h₃.symm) h₃
  have h' := (hc'.collinear_insert_iff_of_ne (p₁ := d) (by simp : a ∈ _) (by simp : b ∈ _) hab)
  have e₃ : ({d,a,b} : Set Plane) = {a,b,d} := by ext z; simp; tauto
  have e₄ : ({d,a,b,c} : Set Plane) = {a,b,c,d} := by ext z; simp; tauto
  rw [e₃,e₄] at h'
  exact h'.mpr hd'

/-- Three distinct points on one circle cannot all be equidistant from a different center. -/
theorem three_bases_force_center {o x a b c : Plane} {R r : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : dist a o = R) (hb : dist b o = R) (hc : dist c o = R)
    (ha' : dist a x = r) (hb' : dist b x = r) (hc' : dist c x = r) : x = o := by
  by_contra h
  rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp [Plane]) h hab
    ha' hb' hc' ha hb hc with he | he
  · exact hac he.symm
  · exact hbc he.symm

/-- The circle-plus-center alternative in the general-position limit cannot supply three
distinct bases for a pin on the outer circle at a radius other than its distance to the center. -/
theorem circle_center_obstruction {K : Set Plane} {o x a b c : Plane} {R r : ℝ}
    (hK : ∀ z ∈ K, z = o ∨ dist z o = R)
    (hx : x ≠ o) (hr : r ≠ dist o x) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha' : dist a x = r) (hb' : dist b x = r) (hc' : dist c x = r) : False := by
  have outer (z : Plane) (hz : z ∈ K) (hd : dist z x = r) : dist z o = R := by
    rcases hK z hz with rfl | h
    · exact (hr hd.symm).elim
    · exact h
  exact hx (three_bases_force_center hab hac hbc (outer _ ha ha') (outer _ hb hb')
    (outer _ hc hc') ha' hb' hc')

end
end ErdosPinnedDistances
