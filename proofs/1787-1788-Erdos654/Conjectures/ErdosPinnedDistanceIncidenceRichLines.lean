import Conjectures.ErdosPinnedDistanceIncidenceST

/-! Rich-line estimates and the ordinary Szemerédi–Trotter bound on perpendicular bisectors. -/

namespace ErdosPinnedDistances
open Finset AffineSubspace EuclideanGeometry Module
noncomputable section
open Classical

private theorem axis_span_pair {a b : Plane} (hab : a ≠ b) :
    ∃ x y : Plane, x ≠ y ∧ perpBisector a b = line[ℝ,x,y] := by
  let L := perpBisector a b
  have : Fact (finrank ℝ Plane = 1+1) := ⟨by simp [Plane]⟩
  have hd : finrank ℝ L.direction = 1 := by
    rw [show L.direction = (ℝ ∙ (b -ᵥ a))ᗮ from direction_perpBisector ..]
    exact Submodule.finrank_orthogonal_span_singleton (n := 1) (vsub_ne_zero.mpr (Ne.symm hab))
  have hn : L.direction ≠ ⊥ := by intro he; rw [he,finrank_bot] at hd; contradiction
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨p,hp⟩ := perpBisector_nonempty (p₁ := a) (p₂ := b)
  have hne' : p ≠ v +ᵥ p := by
    intro he; apply hne; simpa [vadd_eq_add] using congrArg (fun q : Plane => q-p) he.symm
  have hp' : v +ᵥ p ∈ L := vadd_mem_of_mem_direction hv hp
  have hle : line[ℝ,p,v +ᵥ p] ≤ L := affineSpan_pair_le_of_mem_of_mem hp hp'
  refine ⟨p,v +ᵥ p,hne',Eq.symm (eq_of_direction_eq_of_nonempty_of_le ?_ ⟨p,left_mem_affineSpan_pair ..⟩ hle)⟩
  apply Submodule.eq_of_le_of_finrank_eq (direction_le hle)
  rw [direction_affineSpan,vectorSpan_pair,finrank_span_singleton (vsub_ne_zero.mpr hne'),hd]

theorem proper_base_axes {S : Finset Plane} {D : Finset (Plane × Plane)} (hD : D ⊆ S.offDiag) :
    ProperLineFamily (D.image baseAxis) := by
  intro l hl; obtain ⟨ab,hab,rfl⟩ := mem_image.mp hl
  exact axis_span_pair (mem_offDiag.mp (hD hab)).2.2

theorem proper_base_carriers {S : Finset Plane} {D : Finset (Plane × Plane)} (hD : D ⊆ S.offDiag) :
    ProperLineFamily (D.image baseCarrier) := by
  intro l hl; obtain ⟨ab,hab,rfl⟩ := mem_image.mp hl
  exact ⟨ab.1,ab.2,(mem_offDiag.mp (hD hab)).2.2,rfl⟩

/-- Unconditional weighted estimate for one carrier band in the local triangle argument. -/
theorem carrier_band_st {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    (Y : Finset Plane) {D : Finset (Plane × Plane)} (hD : D ⊆ S.offDiag) {t : ℕ}
    (hT : ∀ ab ∈ D, lineOccupancy S (baseCarrier ab) ≤ t) :
    (∑ ab ∈ D, ∑ x ∈ Y, (completions P x ab.1 ab.2:ℝ)) ≤
      40*((Y.card:ℝ)^(2/3:ℝ)*(D.card:ℝ)^(2/3:ℝ)*(t:ℝ)^(1/3:ℝ) + (Y.card:ℝ)*t + D.card) :=
  carrier_band_triple_bound hP hSP Y hD hT (by norm_num) (pointLineBound_of_proper Y _ (proper_base_axes hD))

/-- Incidences with `k`-rich lines have size `O(n²/k²+n)` for `k≥80`.
Applying ST directly and using `k·|L| ≤ I` avoids an extra dyadic summation. -/
theorem rich_line_incidence_bound (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
    (hL : ProperLineFamily L) {k : ℕ} (hk : 80 ≤ k) (hr : ∀ l ∈ L, k ≤ lineOccupancy P l) :
    (∑ l ∈ L, (lineOccupancy P l:ℝ)) ≤ 160^3*((P.card:ℝ)^2/(k:ℝ)^2 + P.card) := by
  let I : ℝ := ∑ l ∈ L, (lineOccupancy P l:ℝ)
  let n : ℝ := P.card
  let m : ℝ := L.card
  let r : ℝ := k
  have hk' : 80 ≤ r := by dsimp [r]; exact_mod_cast hk
  have hr' : 0 < r := by linarith
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hI : 0 ≤ I := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hLr : r*m ≤ I := by
    have h := sum_le_sum (s := L) (f := fun _ => k) (g := lineOccupancy P) hr
    simp only [sum_const,nsmul_eq_mul] at h
    dsimp [I,m,r]; rw [mul_comm]; exact_mod_cast h
  have hST : I ≤ 40*(n^(2/3:ℝ)*m^(2/3:ℝ) + n + m) := pointLineBound_of_proper P L hL L (Subset.rfl)
  change I ≤ 160^3*(n^2/r^2+n)
  by_cases small : I ≤ 160*n
  · have hp : 0 ≤ n^2/r^2 := by positivity
    nlinarith only [small,hn,hp]
  · have h40 : 80*m ≤ I := (mul_le_mul_of_nonneg_right hk' hm).trans hLr
    have h₁ : I ≤ 160*(n^(2/3:ℝ)*m^(2/3:ℝ)) := by linarith
    have h₂ : I^3 ≤ (160*(n^(2/3:ℝ)*m^(2/3:ℝ)))^3 := pow_le_pow_left₀ hI h₁ _
    have pow₃ (x : ℝ) (hx : 0 ≤ x) : (x^(2/3:ℝ))^3 = x^2 := by
      rw [← Real.rpow_mul_natCast hx]; norm_num
    rw [mul_pow,mul_pow,pow₃ n hn,pow₃ m hm] at h₂
    have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hr'.le hm) hLr 2) (by positivity : 0 ≤ 160^3*n^2)
    have h₄ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg r)
    have hp : 0 < I^2 := sq_pos_of_pos (lt_of_le_of_lt (by positivity) (lt_of_not_ge small))
    have h₅ : (I*r^2)*I^2 ≤ (160^3*n^2)*I^2 := by nlinarith only [h₃,h₄]
    have h₆ : I ≤ 160^3*n^2/r^2 := (le_div_iff₀ (sq_pos_of_pos hr')).mpr ((le_of_mul_le_mul_right h₅ hp))
    rw [mul_div_assoc] at h₆; nlinarith only [h₆,hn]

/-- The corresponding cardinality bound on rich lines. -/
theorem rich_line_count_bound (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
    (hL : ProperLineFamily L) {k : ℕ} (hk : 80 ≤ k) (hr : ∀ l ∈ L, k ≤ lineOccupancy P l) :
    (L.card:ℝ) ≤ 160^3*((P.card:ℝ)^2/(k:ℝ)^3 + P.card/(k:ℝ)) := by
  have h := sum_le_sum (s := L) (f := fun _ => k) (g := lineOccupancy P) hr
  simp only [sum_const,nsmul_eq_mul] at h
  have h' : (L.card:ℝ)*k ≤ ∑ l ∈ L, (lineOccupancy P l:ℝ) := by exact_mod_cast h
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hh := h'.trans (rich_line_incidence_bound P L hL hk hr)
  apply (le_div_iff₀ hk').mpr hh |>.trans_eq
  field_simp

end
end ErdosPinnedDistances
