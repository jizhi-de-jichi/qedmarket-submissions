import Conjectures.ErdosPinnedDistanceIncidenceTriangles
import Conjectures.ErdosPinnedDistanceIncidenceDyadic

/-! The local three-base estimate for arbitrary subsets of pins and bases of a planar
set with no four cocircular sites. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

/-- Select the large-carrier cutoff on the scale `n^(5/9)`. -/
private theorem carrier_cutoff {n : ℝ} (hn : 1 ≤ n) : ∃ j : ℕ, let u : ℕ := 8*2^j
    n^(5/9:ℝ) ≤ (u:ℝ)^3 ∧ (u:ℝ)^3 ≤ 512*n^(5/9:ℝ) := by
  let r := n^(5/27:ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow hn (by norm_num)
  obtain ⟨j,hl,hu⟩ := exists_nat_pow_near hr (by norm_num : (1:ℝ)<2)
  have h : r^3 = n^(5/9:ℝ) := by dsimp [r]; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have hx : r ≤ (8*2^j:ℕ) := by push_cast; rw [pow_succ] at hu; nlinarith only [hu,show 0 ≤ (2:ℝ)^j by positivity]
  have hy : ((8*2^j:ℕ):ℝ) ≤ 8*r := by push_cast; linarith only [hl]
  refine ⟨j,?_⟩; dsimp only; rw [← h]
  exact ⟨pow_le_pow_left₀ (le_trans zero_le_one hr) hx 3,
    (pow_le_pow_left₀ (by positivity) hy 3).trans_eq (by ring)⟩

private theorem large_line_card {n t m s : ℝ} (hn : 1 ≤ n) (hs : 0 ≤ s) (hsn : s ≤ n)
    (ht : n^(5/9:ℝ) ≤ t) (hL : m ≤ 160^3*(s^2/t^3+s/t)) : m ≤ 8192000*n^(4/9:ℝ) := by
  have hn' : 0 < n := by linarith
  have hr : 0 < n^(5/9:ℝ) := Real.rpow_pos_of_pos hn' _
  have h₁ : s^2/t^3 ≤ n^2/(n^(5/9:ℝ))^3 := by gcongr
  have h₂ : s/t ≤ n/n^(5/9:ℝ) := by gcongr
  have e₁ : n^2/(n^(5/9:ℝ))^3 = n^(1/3:ℝ) := by
    rw [← Real.rpow_mul_natCast hn'.le,← Real.rpow_natCast n 2,← Real.rpow_sub hn']; norm_num
  have e₂ : n/n^(5/9:ℝ) = n^(4/9:ℝ) := by
    nth_rw 1 [← Real.rpow_one n]; rw [← Real.rpow_sub hn']; norm_num
  rw [e₁] at h₁; rw [e₂] at h₂
  have h₃ : n^(1/3:ℝ) ≤ n^(4/9:ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  linarith

private theorem high_term_bound {p s n t : ℝ} (hn : 1 ≤ n) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hpn : p ≤ n) (hsn : s ≤ n) (ht : t ≤ 512*n^(5/9:ℝ)) :
    bandHighTerm p s*t ≤ 1536*n^(17/9:ℝ) := by
  have hn' : 0 ≤ n := le_trans zero_le_one hn
  have h₁ : p^(2/3:ℝ)*s^(2/3:ℝ) ≤ n^(4/3:ℝ) := by
    calc
      _ ≤ n^(2/3:ℝ)*n^(2/3:ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add_of_nonneg hn' (by norm_num) (by norm_num)]; norm_num
  have h₂ : n ≤ n^(4/3:ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1:ℝ) ≤ 4/3)
  calc
    _ ≤ bandHighTerm p s*(512*n^(5/9:ℝ)) := mul_le_mul_of_nonneg_left ht (by unfold bandHighTerm; positivity)
    _ ≤ (3*n^(4/3:ℝ))*(512*n^(5/9:ℝ)) := by apply mul_le_mul_of_nonneg_right _ (by positivity); unfold bandHighTerm; linarith
    _ = 1536*(n^(4/3:ℝ)*n^(5/9:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add_of_nonneg hn' (by norm_num) (by norm_num)]; norm_num

/-- The local three-base bound with an explicit absolute constant. -/
theorem local_three_base_bound_explicit (P Y S : Finset Plane) (hP : NoFourCocircular P)
    (hYP : Y ⊆ P) (hSP : S ⊆ P) :
    (localThreeBaseCount P Y S : ℝ) ≤ 1000000000000000*((Y.card:ℝ)^(2/3:ℝ)*(S.card:ℝ)^(4/3:ℝ) + (S.card:ℝ)^2 + (P.card:ℝ)^(17/9:ℝ)) := by
  rcases P.card.eq_zero_or_pos with hn | hn
  · have hY : Y = ∅ := subset_empty.mp (card_eq_zero.mp hn ▸ hYP)
    simp [hY,localThreeBaseCount]; positivity
  let n : ℝ := P.card
  have hn' : 1 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hn₀ : 0 ≤ n := le_trans zero_le_one hn'
  obtain ⟨j,hlo,hhi⟩ := carrier_cutoff hn'
  let u := 8*2^j
  let t := u^3
  let A := bandLowTerm Y.card S.card
  let B := bandHighTerm Y.card S.card
  let L := (S.offDiag.image baseCarrier).filter (fun l => t ≤ lineOccupancy S l)
  have hL : ProperLineFamily L := fun l hl => proper_base_carriers (Subset.rfl : S.offDiag ⊆ S.offDiag) l (mem_filter.mp hl).1
  have hu : 8 ≤ u := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
  have h80 : 80 ≤ t := by have := Nat.pow_le_pow_left hu 3; change 80 ≤ u^3; omega
  have hcut : (S.offDiag.filter fun ab => baseCarrier ab ∉ L) = lightPairs S t := by
    ext ab; simp only [lightPairs,L,mem_filter,mem_image]; constructor
    · rintro ⟨ha,hh⟩; exact ⟨ha,lt_of_not_ge (fun he => hh ⟨⟨ab,ha,rfl⟩,he⟩)⟩
    · rintro ⟨ha,hh⟩; exact ⟨ha,fun he => hh.not_ge he.2⟩
  have hsplit := local_three_base_carrier_split P Y S hSP L hL
  rw [hcut] at hsplit
  have h₁ : (localThreeBaseCount P Y S:ℝ) ≤ 2*sideCount P Y (lightPairs S t) + 2*(Y.card:ℝ)*(L.card:ℝ)^2 := by
    unfold sideCount; exact_mod_cast hsplit
  have h₂ : sideCount P Y (lightPairs S t) ≤ 80000000000*(A+B*(u:ℝ)^3) := light_pair_bound hP hSP Y j
  have hsn : (S.card:ℝ) ≤ n := by dsimp [n]; exact_mod_cast card_le_card hSP
  have hpn : (Y.card:ℝ) ≤ n := by dsimp [n]; exact_mod_cast card_le_card hYP
  have h₃ : (L.card:ℝ) ≤ 8192000*n^(4/9:ℝ) := by
    apply large_line_card hn' (Nat.cast_nonneg S.card) hsn (t := (u:ℝ)^3) hlo
    exact_mod_cast rich_line_count_bound S L hL h80 (fun l hl => (mem_filter.mp hl).2)
  have h₄ : B*(u:ℝ)^3 ≤ 1536*n^(17/9:ℝ) := high_term_bound hn' (Nat.cast_nonneg Y.card) (Nat.cast_nonneg S.card) hpn hsn hhi
  have h₅ : 2*(Y.card:ℝ)*(L.card:ℝ)^2 ≤ 2*8192000^2*n^(17/9:ℝ) := by
    calc
      _ ≤ 2*n*(8192000*n^(4/9:ℝ))^2 := by gcongr
      _ = 2*8192000^2*(n*(n^(4/9:ℝ))^2) := by ring
      _ = _ := by
        rw [← Real.rpow_mul_natCast hn₀]; nth_rw 1 [← Real.rpow_one n]
        rw [← Real.rpow_add_of_nonneg hn₀ (by norm_num) (by norm_num)]; norm_num
  have hA : 0 ≤ A := by dsimp [A,bandLowTerm]; positivity
  change _ ≤ 1000000000000000*(A+n^(17/9:ℝ))
  linarith only [h₁,h₂,h₄,h₅,hA,Real.rpow_nonneg hn₀ (17/9)]

theorem local_three_base_bound : ∃ C : ℝ, 0 < C ∧ ∀ (P Y S : Finset Plane), NoFourCocircular P →
    Y ⊆ P → S ⊆ P → (localThreeBaseCount P Y S : ℝ) ≤ C*((Y.card:ℝ)^(2/3:ℝ)*
      (S.card:ℝ)^(4/3:ℝ) + (S.card:ℝ)^2 + (P.card:ℝ)^(17/9:ℝ)) :=
  ⟨1000000000000000,by norm_num,local_three_base_bound_explicit⟩

end
end ErdosPinnedDistances
