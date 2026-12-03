import Conjectures.ErdosPinnedDistanceGeometry
import Conjectures.ErdosPinnedDistanceQuadruples
import Mathlib.Geometry.Euclidean.Projection

/-! Reflected-pair multiplicities on the carriers and axes used in Appendices B and C. -/

namespace ErdosPinnedDistances
open Finset AffineSubspace EuclideanGeometry
noncomputable section
open Classical

private theorem axis_direction (a b : Plane) :
    (perpBisector a b).direction = (line[ℝ,a,b].direction)ᗮ := by
  rw [direction_perpBisector,direction_affineSpan,vectorSpan_pair_rev]

/-- Every pair reflected in one axis has the same carrier in a no-four-cocircular set. -/
theorem same_carrier_of_axis {P : Finset Plane} (hP : NoFourCocircular P)
    {a b c d : Plane} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hab : a ≠ b) (hcd : c ≠ d) (haxis : perpBisector a b = perpBisector c d) :
    line[ℝ,a,b] = line[ℝ,c,d] := by
  have eqDir : line[ℝ,a,b].direction = line[ℝ,c,d].direction := by
    have h := congrArg AffineSubspace.direction haxis
    simp only [axis_direction] at h
    simpa using congrArg (fun S : Submodule ℝ Plane => Sᗮ) h
  have common {z : Plane} (hz : z ∈ ({a,b} : Set Plane)) (hz' : z ∈ ({c,d} : Set Plane)) :=
    (eq_iff_direction_eq_of_mem (subset_affineSpan ℝ _ hz) (subset_affineSpan ℝ _ hz')).mpr eqDir
  by_cases hac : a = c
  · exact common (z := a) (by simp) (by simp [hac])
  by_cases had : a = d
  · exact common (z := a) (by simp) (by simp [had])
  by_cases hbc : b = c
  · exact common (z := b) (by simp) (by simp [hbc])
  by_cases hbd : b = d
  · exact common (z := b) (by simp) (by simp [hbd])
  have h := reflected_pairs_collinear hP ha hb hc hd hab hac had hbc hbd hcd haxis
  exact (h.affineSpan_eq_of_ne (by simp : a ∈ _) (by simp : b ∈ _) hab).trans
    (h.affineSpan_eq_of_ne (by simp : c ∈ _) (by simp : d ∈ _) hcd).symm

/-- At any fixed pin, distinct parallel carriers cannot both contain reflected pairs. -/
theorem same_carrier_of_parallel_reflected {P : Finset Plane} (hP : NoFourCocircular P)
    {a b c d x : Plane} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hab : a ≠ b) (hcd : c ≠ d) (hdir : line[ℝ,a,b].direction = line[ℝ,c,d].direction)
    (hx : dist x a = dist x b) (hx' : dist x c = dist x d) : line[ℝ,a,b] = line[ℝ,c,d] := by
  apply same_carrier_of_axis hP ha hb hc hd hab hcd
  apply (eq_iff_direction_eq_of_mem (mem_perpBisector_iff_dist_eq.mpr hx) (mem_perpBisector_iff_dist_eq.mpr hx')).mpr
  rw [axis_direction,axis_direction,hdir]

/-- Ordered pairs of distinct base sites reflected in one fixed axis. -/
def axisPairs (S : Finset Plane) (L : AffineSubspace ℝ Plane) :=
  S.offDiag.filter fun ab => perpBisector ab.1 ab.2 = L

private theorem unique_partner {a b c : Plane} (h : perpBisector a b = perpBisector a c) : b = c := by
  let mirror (L : AffineSubspace ℝ Plane) : Plane := if _ : Nonempty L then reflection L a else a
  have hm (z : Plane) : mirror (perpBisector a z) = z := by
    have hmz := midpoint_mem_perpBisector a z
    letI : Nonempty (perpBisector a z) := ⟨⟨midpoint ℝ a z, hmz⟩⟩
    unfold mirror; split
    · have hspan : a -ᵥ z ∈ (ℝ ∙ (z -ᵥ a)) := by
        simpa only [neg_vsub_eq_vsub_rev] using
          (ℝ ∙ (z -ᵥ a)).neg_mem (Submodule.mem_span_singleton_self (z -ᵥ a))
      have hv : a -ᵥ midpoint ℝ a z ∈ (perpBisector a z).directionᗮ := by
        rw [direction_perpBisector, left_vsub_midpoint]
        exact Submodule.le_orthogonal_orthogonal _ ((ℝ ∙ (z -ᵥ a)).smul_mem _ hspan)
      have h := reflection_orthogonal_vadd hmz hv
      rw [vsub_vadd, neg_vsub_eq_vsub_rev] at h
      rw [h, ← Equiv.pointReflection_apply, Equiv.pointReflection_midpoint_left]
    · contradiction
  exact (hm b).symm.trans ((congrArg mirror h).trans (hm c))

/-- The first endpoint determines the second endpoint among all pairs with fixed axis. -/
theorem axisPairs_fst_inj (S : Finset Plane) (L : AffineSubspace ℝ Plane) :
    Set.InjOn Prod.fst (axisPairs S L : Set (Plane × Plane)) := by
  intro z hz w hw he
  rcases z with ⟨a,b⟩; rcases w with ⟨c,d⟩; dsimp at he; subst c
  exact Prod.ext rfl (unique_partner ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm))

/-- An axis has at most as many ordered pairs as there are base sites on its carrier. -/
theorem axisPairs_card_le_carrier {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    {L : AffineSubspace ℝ Plane} {a b : Plane} (hab : (a,b) ∈ axisPairs S L) :
    (axisPairs S L).card ≤ (S.filter fun z => z ∈ line[ℝ,a,b]).card := by
  obtain ⟨hab',haxis⟩ := mem_filter.mp hab
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab'
  apply card_le_card_of_injOn Prod.fst _ (axisPairs_fst_inj S L)
  intro z hz
  obtain ⟨hz',he⟩ := mem_filter.mp hz
  obtain ⟨hc,hd,hcd⟩ := mem_offDiag.mp hz'
  have hline := same_carrier_of_axis hP (hSP ha) (hSP hb) (hSP hc) (hSP hd) hne hcd (haxis.trans he.symm)
  exact mem_filter.mpr ⟨hc,hline ▸ subset_affineSpan ℝ _ (by simp)⟩

/-- A fixed base pair in good triples can be completed at most once per incident pin. -/
theorem base_pair_completions_le_axis (P Y : Finset Plane) (a b : Plane) :
    ∑ x ∈ Y, completions P x a b ≤ (Y.filter fun x => x ∈ perpBisector a b).card := by
  rw [card_filter]
  apply sum_le_sum; intro x _; rw [completions_eq]
  split
  · rename_i H
    have h := (mem_filter.mp (mem_of_mem_erase H.2.2)).2
    simp [mem_perpBisector_iff_dist_eq,h]
  · exact Nat.zero_le _

/-- In any collection of base pairs, each of whose axes has at most `K` pins, the
number of ordered good quadruples is at most `K` times the number of pairs. -/
theorem low_richness_base_law (P Y : Finset Plane) (D : Finset (Plane × Plane)) {K : ℕ}
    (hD : ∀ ab ∈ D, (Y.filter fun x => x ∈ perpBisector ab.1 ab.2).card ≤ K) :
    ∑ ab ∈ D, ∑ x ∈ Y, completions P x ab.1 ab.2 ≤ D.card*K := by
  calc
    _ ≤ ∑ _ab ∈ D, K := sum_le_sum fun ab ha => (base_pair_completions_le_axis ..).trans (hD ab ha)
    _ = _ := by simp

/-- The ordered reflected pairs at a pin with carrier direction in a prescribed set. -/
def reflectedInDirections (S : Finset Plane) (x : Plane) (D : Finset (Submodule ℝ Plane)) :=
  S.offDiag.filter fun ab => dist x ab.1 = dist x ab.2 ∧ line[ℝ,ab.1,ab.2].direction ∈ D

private theorem one_direction_bound {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    (x : Plane) (V : Submodule ℝ Plane) {s : ℕ} (hmax : ∀ a b : Plane, a ≠ b → (S.filter fun z => z ∈ line[ℝ,a,b]).card ≤ s) :
    (reflectedInDirections S x {V}).card ≤ s := by
  let Q := reflectedInDirections S x {V}
  rcases Q.eq_empty_or_nonempty with h | ⟨ab,hab⟩
  · change Q.card ≤ s; simp [h]
  obtain ⟨hab',hx,hdir⟩ := mem_filter.mp hab
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab'
  let L := perpBisector ab.1 ab.2
  have H : Q ⊆ axisPairs S L := by
    intro cd hcd
    obtain ⟨hcd',hx',hdir'⟩ := mem_filter.mp hcd
    have hd : line[ℝ,cd.1,cd.2].direction = line[ℝ,ab.1,ab.2].direction :=
      (mem_singleton.mp hdir').trans (mem_singleton.mp hdir).symm
    exact mem_filter.mpr ⟨hcd',(eq_iff_direction_eq_of_mem (mem_perpBisector_iff_dist_eq.mpr hx')
      (mem_perpBisector_iff_dist_eq.mpr hx)).mpr (by rw [axis_direction,axis_direction,hd])⟩
  exact (card_le_card H).trans ((axisPairs_card_le_carrier hP hSP (H hab)).trans (hmax _ _ hne))

/-- Deleting `r` orientations costs at most `r · |Y| · s` ordered pin-pair incidences,
where `s` bounds the base sites on one line. This is the orientation-removal estimate
in Appendix C. -/
theorem removed_orientation_incidences {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    (Y : Finset Plane) (D : Finset (Submodule ℝ Plane)) {s : ℕ}
    (hmax : ∀ a b : Plane, a ≠ b → (S.filter fun z => z ∈ line[ℝ,a,b]).card ≤ s) :
    ∑ x ∈ Y, (reflectedInDirections S x D).card ≤ Y.card*(D.card*s) := by
  have per (x : Plane) : (reflectedInDirections S x D).card ≤ D.card*s := by
    let Q := reflectedInDirections S x D
    have he : Q.card = ∑ V ∈ D, (reflectedInDirections S x {V}).card := by
      rw [card_eq_sum_card_fiberwise (f := fun ab : Plane × Plane => line[ℝ,ab.1,ab.2].direction)
        (t := D) (fun _ h => (mem_filter.mp h).2.2)]
      apply sum_congr rfl; intro V hV; congr 1; ext ab
      simp only [Q,reflectedInDirections,mem_filter,mem_singleton]; constructor
      · rintro ⟨⟨h,hx,_⟩,hdir⟩; exact ⟨h,hx,hdir⟩
      · rintro ⟨h,hx,hdir⟩; exact ⟨⟨h,hx,hdir ▸ hV⟩,hdir⟩
    calc
      _ = _ := he
      _ ≤ ∑ _V ∈ D, s := sum_le_sum fun V _ => one_direction_bound hP hSP x V hmax
      _ = _ := by simp
  calc
    _ ≤ ∑ _x ∈ Y, D.card*s := sum_le_sum fun x _ => per x
    _ = _ := by simp

end
end ErdosPinnedDistances
