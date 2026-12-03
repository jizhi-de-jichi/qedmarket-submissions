import Conjectures.ErdosPinnedDistanceEscape
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.ErdosPinnedDistanceIncidenceLocal

/-! Uniform tightness of near-extremizers after rescaling a disk containing a fixed large fraction.
The tail shrinks geometrically on successive enlargements, up to an error independent of the radius. -/

namespace ErdosPinnedDistances
open Finset Filter
open scoped Topology
noncomputable section
open Classical

private theorem small_tail_term {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (h : u ≤ t^3)
    (ht' : t ≤ 1) : u^(4/3:ℝ) + u^2 ≤ 2*t*u := by
  have h13 : u^(1/3:ℝ) ≤ t := calc
    _ ≤ (t^3)^(1/3:ℝ) := Real.rpow_le_rpow hu h (by norm_num)
    _ = t := by rw [← Real.rpow_natCast t 3, ← Real.rpow_mul ht]; norm_num
  have h3 : u ≤ t := h.trans (by nlinarith [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (by linarith : 0 ≤ t+1)])
  rw [show (4/3:ℝ) = 1+1/3 by norm_num, Real.rpow_add_of_nonneg hu (by norm_num) (by norm_num), Real.rpow_one]
  nlinarith [mul_le_mul_of_nonneg_left h13 hu,mul_le_mul_of_nonneg_left h3 hu]

/-- For a disk containing at least half the sites, the normalized next tail is at
most half the preceding tail plus a term tending to zero along a near-extremal sequence,
provided the initial omitted proportion is at most t cubed with 4Ct ≤ 1. -/
theorem outside_tail_step {P Y : Finset Plane} {o : Plane} {d R : ℝ}
    (hd : 0 ≤ d) (hY : Y ⊆ P) (hp : ∀ x ∈ Y, dist x o ≤ d) (hn : 0 < P.card)
    {t C : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hC : 0 ≤ C) (htC : 4*C*t ≤ 1)
    (hbound : ∀ S ⊆ P, (localThreeBaseCount P Y S : ℝ) ≤ C*((Y.card:ℝ)^(2/3:ℝ)*
      (S.card:ℝ)^(4/3:ℝ) + (S.card:ℝ)^2 + (P.card:ℝ)^(17/9:ℝ)))
    (hhalf : (P.card:ℝ) ≤ 2*Y.card)
    (hsmall : (((P.filter (fun x => R < dist x o)).card:ℝ)/P.card) ≤ t^3) :
    ((P.filter (fun x => R+2*d < dist x o)).card:ℝ)/P.card ≤
      (((P.filter (fun x => R < dist x o)).card:ℝ)/P.card)/2 +
      C*(P.card:ℝ)^(-(1/9):ℝ) + 2*((P.card:ℝ)+exceptionalPairs P)/(P.card:ℝ)^2 := by
  let n : ℝ := P.card
  let S := P.filter (fun x => R < dist x o)
  let A := P.filter (fun x => R+2*d < dist x o)
  let u := (S.card:ℝ)/n
  have npos : 0 < n := Nat.cast_pos.mpr hn
  have unon : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) npos.le
  have scu : (S.card:ℝ) = n*u := by dsimp [u]; field_simp
  have hsize : (Y.card:ℝ) ≤ n := Nat.cast_le.mpr (card_le_card hY)
  have hinc := hbound S (filter_subset ..)
  have homog : n^(2/3:ℝ)*(S.card:ℝ)^(4/3:ℝ) = n^2*u^(4/3:ℝ) := by
    rw [scu,Real.mul_rpow npos.le unon,← mul_assoc,← Real.rpow_add npos]
    norm_num
  have eh : n^(17/9:ℝ) = n^2 * n^(-(1/9):ℝ) := by
    rw [← Real.rpow_natCast n 2,← Real.rpow_add npos]; norm_num
  have mix := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hsize
    (by norm_num : 0 ≤ (2/3:ℝ))) (Real.rpow_nonneg (Nat.cast_nonneg S.card) (4/3:ℝ))
  rw [homog] at mix
  have mult : C*(u^(4/3:ℝ)+u^2) ≤ u/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (small_tail_term unon ht hsmall ht') hC,
      mul_le_mul_of_nonneg_right htC unon]
  have H := outside_pair_local_bound P Y hd hY hp (R := R)
  change 2*(Y.card:ℝ)*A.card ≤ (localThreeBaseCount P Y S:ℝ) + 2*(n + exceptionalPairs P) at H
  change (A.card:ℝ)/n ≤ u/2+C*n^(-(1/9):ℝ)+2*(n+exceptionalPairs P)/n^2
  change (localThreeBaseCount P Y S : ℝ) ≤ C*((Y.card:ℝ)^(2/3:ℝ)*
    (S.card:ℝ)^(4/3:ℝ) + (S.card:ℝ)^2 + n^(17/9:ℝ)) at hinc
  rw [eh] at hinc
  have squares : (S.card:ℝ)^2 = n^2*u^2 := by rw [scu,mul_pow]
  rw [squares] at hinc
  have ha := mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg A.card)
  change n * A.card ≤ _ at ha
  field_simp [npos.ne']
  nlinarith only [ha,H,hinc,mul_le_mul_of_nonneg_left mix hC,
    mul_le_mul_of_nonneg_left mult (sq_nonneg n)]

/-- Uniform iteration of the disk-tail estimate. -/
theorem iterate_half_tail {a : ℕ → ℝ} {e : ℝ}
    (h : ∀ j, a (j+1) ≤ a j/2 + e) (h0 : a 0 ≤ 1) (he : 0 ≤ e) (j : ℕ) :
    a j ≤ (1/2:ℝ)^j + 2*e := by
  induction j with
  | zero => simpa using (show a 0 ≤ 1+2*e by linarith)
  | succ j ih => rw [pow_succ]; linarith [h j]

/-- Tail estimate for actual planar no-four-cocircular sets after choosing a disk
omitting at most a fixed small absolute proportion of the sites. -/
theorem normalized_disk_tail (P : Finset Plane) (hg : NoFourCocircular P) (o : Plane) {d : ℝ}
    (hd : 0 ≤ d) (hn : 0 < P.card) (hcore :
      ((P.filter (fun x => d < dist x o)).card:ℝ)/P.card ≤ (1/(10^16):ℝ)^3) (j : ℕ) :
    ((P.filter (fun x => (1+2*(j:ℝ))*d < dist x o)).card:ℝ)/P.card ≤
      (1/2:ℝ)^j + 2*(10^15*(P.card:ℝ)^(-(1/9):ℝ) +
        2*((P.card:ℝ)+exceptionalPairs P)/(P.card:ℝ)^2) := by
  let Y := P.filter (fun x => dist x o ≤ d)
  let T (R : ℝ) := P.filter (fun x => R < dist x o)
  let a (i : ℕ) := ((T ((1+2*(i:ℝ))*d)).card:ℝ)/P.card
  have npos : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hn
  have hsum : Y.card + (T d).card = P.card := by
    simpa [Y,T,not_le] using P.card_filter_add_card_filter_not (fun x => dist x o ≤ d)
  have hc : ((T d).card:ℝ) ≤ ((1/(10^16):ℝ)^3)*(P.card:ℝ) := (div_le_iff₀ npos).mp hcore
  have hh : (P.card:ℝ) ≤ 2*Y.card := by exact_mod_cast hsum ▸ (show Y.card + (T d).card ≤ 2*Y.card by
    have he : (Y.card:ℝ)+(T d).card = P.card := by exact_mod_cast hsum
    have hh' : ((T d).card:ℝ) ≤ Y.card := by linarith
    exact_mod_cast (show (Y.card:ℝ)+(T d).card ≤ 2*Y.card by linarith))
  have ha (i : ℕ) : a i ≤ (1/(10^16):ℝ)^3 := by
    apply le_trans _ hcore
    apply div_le_div_of_nonneg_right _ npos.le
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hxP,hxR⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxP,by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hd]⟩
  have hn0 : 0 ≤ exceptionalPairs P := by
    unfold exceptionalPairs
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  apply iterate_half_tail (a := a) _ (by linarith [ha 0]) (by positivity)
  intro i
  have step := outside_tail_step (P := P) (Y := Y) hd (filter_subset ..)
    (fun x hx => (mem_filter.mp hx).2) hn (t := 1/10^16) (C := 10^15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun S hS => by simpa only [show (10:ℝ)^15 = 1000000000000000 by norm_num] using local_three_base_bound_explicit P Y S hg (filter_subset ..) hS)
    hh (ha i)
  simpa [a,T, add_assoc, show (1+2*((i:ℝ)+1))*d = (1+2*(i:ℝ))*d+2*d by ring] using step

end
end ErdosPinnedDistances
