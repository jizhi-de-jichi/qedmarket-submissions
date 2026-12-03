import Conjectures.ErdosPinnedDistanceQuadruples

/-! The double-sector obstruction in the arbitrary-collinearity proof. In coordinates
with the sector axis horizontal, the argument works up to Lipschitz constant one. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

/-- All differences lie in the horizontal double sector of half-angle π/4. -/
def HorizontalChain (S : Set Plane) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, |a 1 - b 1| ≤ |a 0 - b 0|

private theorem chain_dist_sq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

theorem HorizontalChain.first_coord_injective {S : Set Plane} (h : HorizontalChain S) :
    S.InjOn (fun p : Plane => p 0) := by
  intro a ha b hb e
  have h₁ := h a ha b hb
  change a 0 = b 0 at e
  rw [e,sub_self,abs_zero,abs_nonpos_iff] at h₁
  ext i
  fin_cases i
  · exact e
  · exact sub_eq_zero.mp h₁

/-- Squared distance grows strictly along either side of the pin in the chain. -/
theorem HorizontalChain.radial_lt {S : Set Plane} (h : HorizontalChain S)
    {p a b : Plane} (hp : p ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (order : p 0 ≤ a 0 ∧ a 0 ≤ b 0 ∨ b 0 ≤ a 0 ∧ a 0 ≤ p 0) :
    dist p a < dist p b := by
  have hstrict : 0 < (b 0 - a 0)^2 := sq_pos_of_ne_zero
    (sub_ne_zero.mpr (fun eq => hab (h.first_coord_injective ha hb eq.symm)))
  have hh := mul_le_mul (h a ha p hp) (h b hb a ha) (abs_nonneg _) (abs_nonneg _)
  have hdot : 0 ≤ (a 0 - p 0)*(b 0 - a 0) + (a 1 - p 1)*(b 1 - a 1) := by
    rw [← abs_mul] at hh
    have hv := neg_le_abs ((a 1-p 1)*(b 1-a 1))
    rcases order with ho | ho
    · rw [abs_of_nonneg (sub_nonneg.mpr ho.1),abs_of_nonneg (sub_nonneg.mpr ho.2)] at hh
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr ho.2),abs_of_nonpos (sub_nonpos.mpr ho.1)] at hh
      nlinarith
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  rw [chain_dist_sq,chain_dist_sq]
  nlinarith [sq_nonneg (b 1-a 1)]

private theorem HorizontalChain.equal_side_eq {S : Set Plane} (h : HorizontalChain S)
    {p a b : Plane} (hp : p ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (side : (p 0 ≤ a 0) ↔ (p 0 ≤ b 0)) (he : dist p a = dist p b) : a = b := by
  by_contra hn
  rcases le_total (a 0) (b 0) with hab | hba <;> by_cases hpa : p 0 ≤ a 0
  · exact (h.radial_lt hp ha hb hn (Or.inl ⟨hpa,hab⟩)).ne he
  · exact (h.radial_lt hp hb ha (Ne.symm hn) (Or.inr ⟨hab,le_of_not_ge (side.not.mp hpa)⟩)).ne he.symm
  · exact (h.radial_lt hp hb ha (Ne.symm hn) (Or.inl ⟨side.mp hpa,hba⟩)).ne he.symm
  · exact (h.radial_lt hp ha hb hn (Or.inr ⟨hba,le_of_not_ge hpa⟩)).ne he

/-- Three equidistant base labels on a chain containing the pin must have a coincidence.
This statement applies directly to limiting labels, even when the site law has atoms. -/
theorem HorizontalChain.equidistant_collision {S : Set Plane} (h : HorizontalChain S)
    {p a b c : Plane} (hp : p ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : dist p a = dist p b) (hac : dist p a = dist p c) :
    a = b ∨ a = c ∨ b = c := by
  by_cases h₁ : p 0 ≤ a 0 <;> by_cases h₂ : p 0 ≤ b 0 <;> by_cases h₃ : p 0 ≤ c 0
  all_goals first
    | exact Or.inl (h.equal_side_eq hp ha hb (by tauto) hab)
    | exact Or.inr (Or.inl (h.equal_side_eq hp ha hc (by tauto) hac))
    | exact Or.inr (Or.inr (h.equal_side_eq hp hb hc (by tauto) (hab.symm.trans hac)))

theorem HorizontalChain.excludes_goodTriple {P : Finset Plane} {S : Set Plane}
    (h : HorizontalChain S) {p a b c : Plane}
    (hp : p ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    ¬GoodTriple P p a b c := by
  intro hg
  obtain ⟨h₁,h₂⟩ := hg.equal_distances
  rcases h.equidistant_collision hp ha hb hc h₁ h₂ with eq | eq | eq
  · exact hg.1 eq
  · exact hg.2.1 eq
  · exact hg.2.2.1 eq

/-- Every positive radius about a point of a finite chain has at most two bases. -/
theorem HorizontalChain.fiber_le_two {S : Finset Plane} (h : HorizontalChain S)
    {p : Plane} (hp : p ∈ S) (r : ℝ) : (fiber S p r).card ≤ 2 := by
  by_contra! H
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp H
  have mem (z : Plane) (hz : z ∈ fiber S p r) : z ∈ S ∧ dist p z = r :=
    ⟨mem_of_mem_erase (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  obtain ⟨ha',hea⟩ := mem a ha
  obtain ⟨hb',heb⟩ := mem b hb
  obtain ⟨hc',hec⟩ := mem c hc
  rcases h.equidistant_collision hp ha' hb' hc' (hea.trans heb.symm) (hea.trans hec.symm)
    with eq | eq | eq
  · exact hab eq
  · exact hac eq
  · exact hbc eq

theorem HorizontalChain.pinnedCount_lower {P S : Finset Plane} (h : HorizontalChain S)
    (hs : S ⊆ P) {p : Plane} (hp : p ∈ S) :
    S.card - 1 ≤ 2 * pinnedCount P p := by
  have hrad : radii S p ⊆ radii P p := image_subset_image (erase_subset_erase p hs)
  calc
    S.card - 1 = ∑ r ∈ radii S p, (fiber S p r).card := by
      rw [sum_fiber_card,card_erase_of_mem hp]
    _ ≤ ∑ _r ∈ radii S p, 2 := sum_le_sum (fun r _ => h.fiber_le_two hp r)
    _ = 2 * (radii S p).card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card hrad)

/-- The lower bound persists after choosing any orthonormal frame. -/
theorem pinnedCount_chain_in_frame {P S : Finset Plane} (e : Plane ≃ᵢ Plane)
    (h : HorizontalChain (e '' (S : Set Plane))) (hs : S ⊆ P) {p : Plane} (hp : p ∈ S) :
    S.card - 1 ≤ 2 * pinnedCount P p := by
  have he : HorizontalChain ((S.image e : Finset Plane) : Set Plane) := by
    simpa only [coe_image] using h
  have H := he.pinnedCount_lower (image_subset_image (f := e) hs) (mem_image_of_mem e hp)
  have herase : (P.image e).erase (e p) = (P.erase p).image e := by
    ext a; constructor
    · intro ha
      obtain ⟨hna,ha'⟩ := mem_erase.mp ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha'
      exact mem_image.mpr ⟨b,mem_erase.mpr ⟨fun heq => hna (congrArg e heq),hb⟩,rfl⟩
    · intro ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      obtain ⟨hne,hb'⟩ := mem_erase.mp hb
      exact mem_erase.mpr ⟨fun heq => hne (e.injective heq),mem_image_of_mem _ hb'⟩
  have hrad : radii (P.image e) (e p) = radii P p := by
    unfold radii
    rw [herase,image_image]
    exact image_congr (fun b _ => e.dist_eq _ _)
  simpa only [card_image_of_injective _ e.injective,pinnedCount,hrad] using H

/-- A chain carrying at least three quarters of the sites already gives a numerical mean
gap. This is a finite subcase of the no-four-cocircular theorem, with arbitrary collinearities. -/
theorem dense_chain_mean_gap {P S : Finset Plane} (e : Plane ≃ᵢ Plane)
    (h : HorizontalChain (e '' (S : Set Plane))) (hs : S ⊆ P) (hP : NoFourCocircular P)
    (hsize : 3*P.card ≤ 4*S.card) (hn : 32 < P.card) :
    (1/3+1/64 : ℝ) * (P.card : ℝ)^2 < totalCount P := by
  have pointwise (p : Plane) (hp : p ∈ P) : P.card - 1 ≤ 3*pinnedCount P p := by
    calc
      _ = ∑ r ∈ radii P p, (fiber P p r).card := by rw [sum_fiber_card,card_erase_of_mem hp]
      _ ≤ ∑ _r ∈ radii P p, 3 := sum_le_sum (fun r _ => fiber_card_le_three hP p r)
      _ = _ := by simp [pinnedCount,mul_comm]
  have inS (p : Plane) (hp : p ∈ S) :
      3*((S.card : ℝ)-1) ≤ 6*(pinnedCount P p : ℝ) := by
    have H : (S.card : ℝ)-1 ≤ 2*pinnedCount P p := by
      have H' := pinnedCount_chain_in_frame e h hs hp
      have hh : S.card ≤ 2*pinnedCount P p + 1 := by omega
      have hh' : (S.card : ℝ) ≤ 2*pinnedCount P p + 1 := by exact_mod_cast hh
      linarith only [hh']
    linarith
  have outS (p : Plane) (hp : p ∈ P \ S) :
      2*((P.card : ℝ)-1) ≤ 6*(pinnedCount P p : ℝ) := by
    have H := pointwise p (mem_sdiff.mp hp).1
    have H' : P.card ≤ 3*pinnedCount P p+1 := by omega
    have H'' : (P.card : ℝ) ≤ 3*pinnedCount P p+1 := by exact_mod_cast H'
    linarith
  have sumIn := sum_le_sum inS
  have sumOut := sum_le_sum outS
  have decomp := sum_sdiff (f := fun p => 6*(pinnedCount P p : ℝ)) hs
  have subcard : ((P \ S).card : ℝ) = (P.card : ℝ) - S.card := by
    rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  simp only [sum_const,nsmul_eq_mul] at sumIn sumOut
  rw [subcard] at sumOut
  have weight : (∑ p ∈ P, 6*(pinnedCount P p : ℝ)) = 6*totalCount P := by
    rw [← mul_sum]; rfl
  rw [weight] at decomp
  have hsize' : 3*(P.card : ℝ) ≤ 4*S.card := by exact_mod_cast hsize
  have hn' : (32:ℝ) < P.card := by exact_mod_cast hn
  have hsub' : (S.card : ℝ) ≤ P.card := by exact_mod_cast card_le_card hs
  nlinarith [sq_nonneg (4*(S.card : ℝ)-3*P.card),
    mul_nonneg (show (0:ℝ) ≤ P.card from by positivity) (sub_nonneg.mpr hsize'),
    mul_pos (sub_pos.mpr hn') (show (0:ℝ) < P.card from by linarith)]

end
end ErdosPinnedDistances
