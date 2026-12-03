import Conjectures.ErdosPinnedDistances
import Mathlib.Geometry.Euclidean.Sphere.Basic

/-! Charging pin–base pairs on a line to exceptional pairs or mixed isosceles triples.
The rational parametrization at the end is for a horizontal carrier, as in Appendix A. -/

namespace ErdosPinnedDistances
open Finset EuclideanGeometry
open scoped BigOperators
noncomputable section
open Classical

/-- Ordered triples with the pin and first base in the carrier subset, and the other base
outside that subset, at the same distance. -/
def mixedLineIncidences (P A : Finset Plane) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A.erase x,
    (((P \ A).filter (fun z => dist x y = dist x z)).card : ℝ)

theorem collinear_circle_card_le_two {A : Finset Plane} (hA : Collinear ℝ (A : Set Plane))
    (x : Plane) (r : ℝ) : (A.filter (fun z => dist x z = r)).card ≤ 2 := by
  by_contra! hn
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hn
  obtain ⟨ha',ha⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb',hb⟩ := Finset.mem_filter.mp hb
  obtain ⟨hc',hc⟩ := Finset.mem_filter.mp hc
  have hcol : Collinear ℝ ({a,b,c} : Set Plane) := hA.subset <| by
    intro z hz
    rcases hz with rfl | rfl | h
    · exact ha'
    · exact hb'
    · exact Set.mem_singleton_iff.mp h ▸ hc'
  have hcos : Cospherical ({a,b,c} : Set Plane) := by
    refine ⟨x,r,fun z hz => ?_⟩
    rcases hz with rfl | rfl | h
    · rwa [dist_comm]
    · rwa [dist_comm]
    · simpa [Set.mem_singleton_iff.mp h,dist_comm x c] using hc
  exact affineIndependent_iff_not_collinear_set.mp (hcos.affineIndependent_of_ne hab hac hbc) hcol

/-- Exact finite inequality used before the power-saving incidence estimate. -/
theorem carrier_pairs_le_exceptional_add_mixed {P A : Finset Plane} (hAP : A ⊆ P)
    (hA : Collinear ℝ (A : Set Plane)) :
    pairMass A ≤ exceptionalPairs P + mixedLineIncidences P A := by
  let bad (x y : Plane) : ℝ := if (fiber P x (dist x y)).card = 3 then 0 else 1
  let mixed (x y : Plane) : ℝ := (((P \ A).filter (fun z => dist x y = dist x z)).card : ℝ)
  have per (x y : Plane) : 1 ≤ bad x y + mixed x y := by
    by_cases h : (fiber P x (dist x y)).card = 3
    · have hex : ∃ z ∈ fiber P x (dist x y), z ∉ A := by
        by_contra! hn
        have hsub : fiber P x (dist x y) ⊆ A.filter (fun z => dist x z = dist x y) :=
          fun z hz => mem_filter.mpr ⟨hn z hz,(mem_filter.mp hz).2⟩
        have hle := (card_le_card hsub).trans (collinear_circle_card_le_two hA x (dist x y))
        omega
      obtain ⟨z,hz,hzA⟩ := hex
      have hpos : 0 < ((P \ A).filter (fun z => dist x y = dist x z)).card :=
        card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_of_mem_erase (mem_filter.mp hz).1,hzA⟩,
          (mem_filter.mp hz).2.symm⟩⟩
      simp only [bad,h,ite_true,zero_add,mixed]
      exact_mod_cast hpos
    · simp [bad,h,mixed]
  have hbad : ∑ x ∈ A, ∑ y ∈ A.erase x, bad x y ≤ exceptionalPairs P := by
    calc
      _ ≤ ∑ x ∈ A, ∑ y ∈ P.erase x, bad x y := by
        apply sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ hAP) ?_
        intro y _ _; unfold bad; split <;> norm_num
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg hAP
        intro x _ _
        apply sum_nonneg
        intro y _; unfold bad; split <;> norm_num
  have hsum : ∑ x ∈ A, ∑ _y ∈ A.erase x, (1 : ℝ) = pairMass A := by
    rw [← fiber_mass A]
    apply sum_congr rfl
    intro x _
    rw [sum_const, ← Nat.cast_sum, sum_fiber_card]
    simp
  calc
    pairMass A = _ := hsum.symm
    _ ≤ ∑ x ∈ A, ∑ y ∈ A.erase x, (bad x y + mixed x y) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => per x y
    _ = (∑ x ∈ A, ∑ y ∈ A.erase x, bad x y) + mixedLineIncidences P A := by
      simp_rw [sum_add_distrib]; rfl
    _ ≤ _ := add_le_add_left hbad _

theorem carrier_slack_lower_bound {P A : Finset Plane} (hP : NoFourCocircular P)
    (hAP : A ⊆ P) (hA : Collinear ℝ (A : Set Plane)) :
    (pairMass A - mixedLineIncidences P A)/2 ≤ 3 * totalCount P - pairMass P := by
  linarith [carrier_pairs_le_exceptional_add_mixed hAP hA,exceptionalPairs_le_of_noFour hP]

/-- The scalar pin forced by a horizontal base and an off-axis site of height squared h. -/
def mixedPin (u h t : ℝ) : ℝ := (t+u)/2 - h/(2*(t-u))

theorem horizontal_incidence_iff (x y u v : ℝ) (hv : v ≠ 0) :
    (x-y)^2 = (x-u)^2 + v^2 ↔ y ≠ u ∧ x = mixedPin u (v^2) y := by
  constructor
  · intro he
    have h : y ≠ u := by rintro rfl; nlinarith [sq_pos_of_ne_zero hv]
    refine ⟨h,?_⟩
    unfold mixedPin
    field_simp [sub_ne_zero.mpr h]
    linarith only [he]
  · rintro ⟨hne,rfl⟩
    unfold mixedPin
    field_simp [sub_ne_zero.mpr hne]
    ring

/-- Two distinct coordinate values recover the original parameter rationally. -/
theorem mixedPin_inverse_identity (u h v j t : ℝ) (hu : t ≠ u) (hv : t ≠ v) :
    2*(mixedPin u h t-mixedPin v j t)*t =
      2*u*mixedPin u h t - 2*v*mixedPin v j t + v^2+j-u^2-h := by
  unfold mixedPin
  field_simp [sub_ne_zero.mpr hu,sub_ne_zero.mpr hv]
  ring

theorem mixedPin_strictMono_on_branch {u h s t : ℝ} (hh : 0 < h) (hlt : s < t)
    (hbranch : t < u ∨ u < s) : mixedPin u h s < mixedPin u h t := by
  have hprod : 0 < (s-u)*(t-u) := by
    rcases hbranch with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hlt.trans h)) (sub_neg.mpr h)
    · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (h.trans hlt))
  have hs : s ≠ u := by rcases hbranch with h | h <;> linarith
  have ht : t ≠ u := by rcases hbranch with h | h <;> linarith
  have he : mixedPin u h t - mixedPin u h s =
      (t-s)/2 * (1 + h/((s-u)*(t-u))) := by
    unfold mixedPin
    field_simp [sub_ne_zero.mpr hs,sub_ne_zero.mpr ht]
    ring
  apply sub_pos.mp
  rw [he]
  exact mul_pos (by linarith) (by positivity)

end
end ErdosPinnedDistances
