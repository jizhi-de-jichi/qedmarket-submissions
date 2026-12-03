import Conjectures.ErdosPinnedDistanceIncidenceRichLines
import Mathlib.Analysis.MeanInequalitiesPow

/-! Summing the finite carrier bands. Grouping consecutive powers of eight makes their
cube roots form an ordinary geometric progression. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

def sideCount (P Y : Finset Plane) (D : Finset (Plane × Plane)) : ℝ :=
  ∑ ab ∈ D, ∑ x ∈ Y, (completions P x ab.1 ab.2:ℝ)

def lightPairs (S : Finset Plane) (t : ℕ) := S.offDiag.filter fun ab => lineOccupancy S (baseCarrier ab) < t

def carrierBand (S : Finset Plane) (t : ℕ) := S.offDiag.filter fun ab =>
  t ≤ lineOccupancy S (baseCarrier ab) ∧ lineOccupancy S (baseCarrier ab) < 8*t

/-- Coefficients of the decreasing and increasing terms of a band. -/
def bandLowTerm (p s : ℝ) := p^(2/3:ℝ)*s^(4/3:ℝ) + s^2
def bandHighTerm (p s : ℝ) := p^(2/3:ℝ)*s^(2/3:ℝ) + p + s

private theorem cube_rpow (x : ℝ) (hx : 0 ≤ x) : (x^3)^(2/3:ℝ) = x^2 := by
  rw [← Real.rpow_natCast_mul hx]; norm_num
private theorem square_rpow (x : ℝ) (hx : 0 ≤ x) : (x^2)^(2/3:ℝ) = x^(4/3:ℝ) := by
  rw [← Real.rpow_natCast_mul hx]; norm_num
private theorem cube_root (x : ℝ) (hx : 0 ≤ x) : (x^3)^(1/3:ℝ) = x := by
  rw [← Real.rpow_natCast_mul hx]; norm_num

private theorem band_card {S : Finset Plane} {u : ℕ} (hu : 8 ≤ u) :
    ((carrierBand S (u^3)).card:ℝ) ≤ 640^3*((S.card:ℝ)^2/(u:ℝ)^3 + S.card*(u:ℝ)^3) := by
  let D := carrierBand S (u^3)
  have hD : D ⊆ S.offDiag := filter_subset ..
  have hr (L) (hL : L ∈ D.image baseCarrier) : u^3 ≤ lineOccupancy S L := by
    obtain ⟨ab,h,rfl⟩ := mem_image.mp hL; exact (mem_filter.mp h).2.1
  have hlines := rich_line_count_bound S (D.image baseCarrier) (proper_base_carriers hD)
    (show 80 ≤ u^3 by have := Nat.pow_le_pow_left hu 3; omega) hr
  push_cast at hlines
  have hcard := carrier_band_weight hD (t := 8*u^3) (fun ab h => (mem_filter.mp h).2.2.le)
  have h' : (D.card:ℝ) ≤ ((D.image baseCarrier).card:ℝ)*(8*(u:ℝ)^3)^2 := by exact_mod_cast hcard
  have hu' : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  apply h'.trans ((mul_le_mul_of_nonneg_right hlines (sq_nonneg _)).trans_eq ?_)
  field_simp; ring

theorem carrier_band_decay_bound {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    (Y : Finset Plane) {u : ℕ} (hu : 8 ≤ u) :
    sideCount P Y (carrierBand S (u^3)) ≤ 20000000000 *
      (bandLowTerm Y.card S.card/u + bandHighTerm Y.card S.card*(u:ℝ)^3) := by
  let p : ℝ := Y.card
  let s : ℝ := S.card
  let r : ℝ := u
  let D := carrierBand S (u^3)
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hr₁ : 1 ≤ r := by dsimp [r]; exact_mod_cast (show 1 ≤ u by omega)
  have hr : 0 < r := by linarith
  have hD : D ⊆ S.offDiag := filter_subset ..
  have hT := carrier_band_st hP hSP Y hD (t := 8*u^3) (fun ab h => (mem_filter.mp h).2.2.le)
  change sideCount P Y D ≤ 40*(p^(2/3:ℝ)*(D.card:ℝ)^(2/3:ℝ)*((8*u^3:ℕ):ℝ)^(1/3:ℝ) + p*((8*u^3:ℕ):ℝ) + D.card) at hT
  push_cast at hT
  have hroot : (8*r^3)^(1/3:ℝ) = 2*r := by rw [show 8*r^3=(2*r)^3 by ring,cube_root _ (by positivity)]
  change sideCount P Y D ≤ 40*(p^(2/3:ℝ)*(D.card:ℝ)^(2/3:ℝ)*(8*r^3)^(1/3:ℝ) + p*(8*r^3) + D.card) at hT
  rw [hroot] at hT
  have hW : (D.card:ℝ) ≤ 640^3*(s^2/r^3+s*r^3) := band_card hu
  have hPow : (D.card:ℝ)^(2/3:ℝ) ≤ 640^2*(s^(4/3:ℝ)/r^2 + s^(2/3:ℝ)*r^2) := by
    calc
      _ ≤ (640^3*(s^2/r^3+s*r^3))^(2/3:ℝ) := Real.rpow_le_rpow (by positivity) hW (by norm_num)
      _ = 640^2*(s^2/r^3+s*r^3)^(2/3:ℝ) := by rw [Real.mul_rpow (by positivity) (by positivity),cube_rpow _ (by norm_num)]
      _ ≤ 640^2*((s^2/r^3)^(2/3:ℝ)+(s*r^3)^(2/3:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num); exact Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)
      _ = _ := by rw [Real.div_rpow (by positivity) (by positivity),Real.mul_rpow hs (by positivity),cube_rpow _ hr.le,square_rpow _ hs]
  have hW' : (D.card:ℝ) ≤ 640^3*(s^2/r+s*r^3) := by
    apply hW.trans; gcongr; exact le_self_pow₀ hr₁ (by decide)
  have hmix := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hp (2/3:ℝ))) (by positivity : 0 ≤ 2*r)
  have heq : p^(2/3:ℝ)*(640^2*(s^(4/3:ℝ)/r^2+s^(2/3:ℝ)*r^2))*(2*r) =
      2*640^2*(p^(2/3:ℝ)*s^(4/3:ℝ)/r + (p^(2/3:ℝ)*s^(2/3:ℝ))*r^3) := by field_simp
  rw [heq] at hmix
  change sideCount P Y D ≤ 20000000000*(bandLowTerm p s/r + bandHighTerm p s*r^3)
  unfold bandLowTerm bandHighTerm; rw [add_div];
  have hn₁ : 0 ≤ p^(2/3:ℝ)*s^(4/3:ℝ)/r := by positivity
  have hn₂ : 0 ≤ s^2/r := by positivity
  have hn₃ : 0 ≤ (p^(2/3:ℝ)*s^(2/3:ℝ))*r^3 := by positivity
  have hn₄ : 0 ≤ p*r^3 := by positivity
  have hn₅ : 0 ≤ s*r^3 := by positivity
  nlinarith only [hT,hW',hmix,hn₁,hn₂,hn₃,hn₄,hn₅]

/-- Uniform sum over small and intermediate carriers with maximum occupancy `(8·2^j)^3`. -/
theorem light_pair_bound {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    (Y : Finset Plane) (j : ℕ) :
    sideCount P Y (lightPairs S ((8*2^j)^3)) ≤ 80000000000*(bandLowTerm Y.card S.card +
      bandHighTerm Y.card S.card*((8*2^j:ℕ):ℝ)^3) := by
  let A := bandLowTerm Y.card S.card
  let B := bandHighTerm Y.card S.card
  have hA : 0 ≤ A := by dsimp [A,bandLowTerm]; positivity
  have hB : 0 ≤ B := by dsimp [B,bandHighTerm]; positivity
  have inductionBound (i : ℕ) : sideCount P Y (lightPairs S ((8*2^i)^3)) ≤
      40000000000*(A*(2-1/((8*2^i:ℕ):ℝ))+B*((8*2^i:ℕ):ℝ)^3) := by
    induction i with
    | zero =>
      let D := lightPairs S 512
      have hD : D ⊆ S.offDiag := filter_subset ..
      have hW : (D.card:ℝ) ≤ (S.card:ℝ)^2 := by exact_mod_cast (card_le_card hD).trans (by simp [offDiag_card,pow_two] : S.offDiag.card ≤ S.card^2)
      have hPwr := Real.rpow_le_rpow (by positivity : 0 ≤ (D.card:ℝ)) hW (by norm_num : 0 ≤ (2/3:ℝ))
      rw [square_rpow _ (by positivity)] at hPwr
      have h := carrier_band_st hP hSP Y hD (t:=512) (fun ab ha => (mem_filter.mp ha).2.le)
      change sideCount P Y D ≤ 40*((Y.card:ℝ)^(2/3:ℝ)*(D.card:ℝ)^(2/3:ℝ)*(512:ℝ)^(1/3:ℝ) + (Y.card:ℝ)*512 + D.card) at h
      rw [show (512:ℝ)^(1/3:ℝ)=8 by convert cube_root 8 (by norm_num) using 2; norm_num] at h
      have hm := mul_le_mul_of_nonneg_left hPwr (Real.rpow_nonneg (Nat.cast_nonneg Y.card) (2/3:ℝ))
      change sideCount P Y D ≤ 40000000000*(A*(2-1/8)+B*8^3)
      dsimp only [A,B,bandLowTerm,bandHighTerm]; nlinarith only [h,hm,hW,
        show 0 ≤ (Y.card:ℝ)^(2/3:ℝ)*(S.card:ℝ)^(4/3:ℝ) by positivity,
        show 0 ≤ (Y.card:ℝ)^(2/3:ℝ)*(S.card:ℝ)^(2/3:ℝ) by positivity,
        Nat.cast_nonneg (α:=ℝ) Y.card,Nat.cast_nonneg (α:=ℝ) S.card,sq_nonneg (S.card:ℝ)]
    | succ i ih =>
      let u := 8*2^i
      have hu : 8 ≤ u := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
      have hu' : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
      have he : lightPairs S ((8*2^(i+1))^3) = lightPairs S (u^3) ∪ carrierBand S (u^3) := by
        have ee : (8*2^(i+1))^3 = 8*u^3 := by dsimp [u]; rw [pow_succ]; ring
        rw [ee]; ext ab; simp only [lightPairs,carrierBand,mem_union,mem_filter]
        by_cases h : ab ∈ S.offDiag <;> simp [h]; omega
      have hd : Disjoint (lightPairs S (u^3)) (carrierBand S (u^3)) := by
        apply disjoint_left.mpr; intro ab ha hb; exact (mem_filter.mp ha).2.not_ge (mem_filter.mp hb).2.1
      have hband := carrier_band_decay_bound hP hSP Y hu
      change sideCount P Y (carrierBand S (u^3)) ≤ 20000000000*(A/u + B*(u:ℝ)^3) at hband
      change sideCount P Y (lightPairs S (u^3)) ≤ 40000000000*(A*(2-1/(u:ℝ))+B*(u:ℝ)^3) at ih
      rw [he]; unfold sideCount at ih hband ⊢; rw [sum_union hd]
      have ee : (8*2^(i+1):ℕ) = 2*u := by dsimp [u]; rw [pow_succ]; ring
      rw [ee]; push_cast
      have hh : 1/(2*(u:ℝ)) = (1/(u:ℝ))/2 := by ring
      rw [hh]; simp only [div_eq_mul_inv] at ih hband ⊢; nlinarith only [ih,hband,mul_nonneg hB (pow_nonneg hu'.le 3)]
  have h := inductionBound j
  have hw : 0 ≤ 1/((8*2^j:ℕ):ℝ) := by positivity
  have hh : A*(2-1/((8*2^j:ℕ):ℝ)) ≤ 2*A := by nlinarith only [mul_nonneg hA hw]
  nlinarith only [h,hh,show 0 ≤ B*((8*2^j:ℕ):ℝ)^3 by positivity]

end
end ErdosPinnedDistances
