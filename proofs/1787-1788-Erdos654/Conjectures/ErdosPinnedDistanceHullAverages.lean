import Conjectures.ErdosPinnedDistanceHullLocal
import Conjectures.ErdosPinnedDistanceHullRanks
import Conjectures.ErdosPinnedDistanceHullRegular

/-! A finite inequality relating the farthest-site rank, the local incidence bound,
and the expected number of hull vertices in a half sample. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset
noncomputable section
open Classical

def sampleAverage (P : Finset Plane) (k : ℕ) (f : Finset Plane → ℝ) : ℝ :=
  (∑ S ∈ P.powersetCard k, f S)/P.card.choose k

private theorem average_const (P : Finset Plane) {k : ℕ} (hn : k ≤ P.card) (c : ℝ) :
    sampleAverage P k (fun _ => c) = c := by
  have h : (P.card.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  simp [sampleAverage,card_powersetCard,field,h]

private theorem average_add (P : Finset Plane) (k : ℕ) (f g : Finset Plane → ℝ) :
    sampleAverage P k (fun S => f S+g S) = sampleAverage P k f + sampleAverage P k g := by
  simp [sampleAverage,sum_add_distrib,add_div]

private theorem average_mul (P : Finset Plane) (k : ℕ) (c : ℝ) (f : Finset Plane → ℝ) :
    sampleAverage P k (fun S => c*f S) = c*sampleAverage P k f := by
  simp [sampleAverage,← mul_sum,mul_div_assoc]

private theorem average_mono (P : Finset Plane) (k : ℕ) {f g : Finset Plane → ℝ}
    (h : ∀ S ∈ P.powersetCard k, f S ≤ g S) : sampleAverage P k f ≤ sampleAverage P k g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem average_tail_lower (P : Finset Plane) (hc : NoFourCocircular P) (k : ℕ)
    (hk : 0 < k) (hn : 16*k ≤ P.card) :
    1/(8*(k:ℝ)) ≤ sampleAverage P k (tailDensity P) := by
  let n := P.card
  let l := n/(2*k)
  have h2k : 0 < 2*k := by omega
  have hl8 : 8 ≤ l := (Nat.le_div_iff_mul_le h2k).mpr (by dsimp [n]; omega)
  have hlP : l ≤ P.card := Nat.div_le_self ..
  have hsmall : 2*k*l ≤ P.card := Nat.mul_div_le n (2*k)
  have hupper : n < 2*k*(l+1) := by
    have h := Nat.mod_add_div n (2*k)
    have hr := Nat.mod_lt n h2k
    dsimp [l]
    nlinarith
  have hbound : P.card ≤ 4*k*(l-3) := by
    have hh : l-3+3=l := by omega
    have hh' : 2*k*(l+1) ≤ 4*k*(l-3) := by nlinarith [Nat.mul_sub_left_distrib k l 3]
    exact hupper.le.trans hh'
  let F := P.powersetCard k
  let counts (S : Finset Plane) := ∑ x ∈ P, (tailSites P S x).card
  have ht (x : Plane) : (l-3)*F.card ≤ 2*∑ S ∈ F, (tailSites P S x).card :=
    farthest_rank_lower P hc x k l hk (by omega) hlP hsmall
  have hsum : P.card*((l-3)*F.card) ≤ 2*∑ S ∈ F, counts S := by
    have h := sum_le_sum (s := P) fun x _ => ht x
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,sum_comm (s := P) (t := F),counts] using h
  have hfinal : P.card^2*F.card ≤ 8*k*∑ S ∈ F, counts S := by
    calc
      _ ≤ P.card*(4*k*(l-3))*F.card := by rw [pow_two]; gcongr
      _ = (4*k)*(P.card*((l-3)*F.card)) := by ring
      _ ≤ (4*k)*(2*∑ S ∈ F, counts S) := Nat.mul_le_mul_left _ hsum
      _ = _ := by ring
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hn' : (0:ℝ) < P.card := by exact_mod_cast (show 0 < P.card by omega)
  have hf : (0:ℝ) < P.card.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ P.card)
  unfold sampleAverage tailDensity
  rw [← sum_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hf' : ((P.card:ℝ)^2)*((P.card.choose k):ℝ) ≤
      8*(k:ℝ)*∑ S ∈ F,(counts S:ℝ) := by
    rw [← card_powersetCard k P]; exact_mod_cast hfinal
  simpa [counts,F,mul_comm] using hf'

theorem average_tail_upper (P : Finset Plane) (K C : ℝ)
    (hc : NoFourCocircular P) (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K)
    (hx : Set.InjOn (fun p : Plane => p 0) (P : Set Plane))
    (hy : Set.InjOn (fun p : Plane => p 1) (P : Set Plane))
    (hC : 0 ≤ C) (hlocal : LocalTriangleBound P C) (k : ℕ) (hk : 3 ≤ k) (hn : k ≤ P.card) :
    sampleAverage P k (tailDensity P) ≤ exceptionalPairs P/(P.card:ℝ)^2 +
      C*((sampleAverage P k (conflictMoment P K 4))^(1/3:ℝ) +
        sampleAverage P k (conflictMoment P K 2) + 152*k*(P.card:ℝ)^(-1/9:ℝ)) +
      (((P.powersetCard k).filter (fun S => ¬NoThreeCollinear S)).card : ℝ)/P.card.choose k := by
  let e := exceptionalPairs P/(P.card:ℝ)^2
  let d := 152*(k:ℝ)*(P.card:ℝ)^(-1/9:ℝ)
  let b4 := conflictMoment P K 4
  let b2 := conflictMoment P K 2
  let bad (S : Finset Plane) : ℝ := if ¬NoThreeCollinear S then 1 else 0
  have h₄ (S : Finset Plane) : 0 ≤ b4 S := sum_nonneg fun _ _ => by positivity
  have h₂ (S : Finset Plane) : 0 ≤ b2 S := sum_nonneg fun _ _ => by positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have he : 0 ≤ e := by
    dsimp [e]; rw [← bad_sum]; positivity
  have hn' : 0 < P.card := by omega
  have hpoint (S : Finset Plane) (hS : S ∈ P.powersetCard k) :
      tailDensity P S ≤ e+C*((b4 S)^(1/3:ℝ)+b2 S+d)+bad S := by
    obtain ⟨hSP,hs⟩ := mem_powersetCard.mp hS
    by_cases hreg : NoThreeCollinear S
    · simpa [e,d,b4,b2,bad,hreg,hs] using local_tail_density P S K C hn' hSP (by omega) hreg
        hc hframe hx hy hC hlocal
    · have ht : tailDensity P S ≤ 1 := by
        have hh : ∑ x ∈ P, (tailSites P S x).card ≤ P.card^2 := by
          calc
            _ ≤ ∑ _x ∈ P, P.card := sum_le_sum fun _ _ => Finset.card_le_card (filter_subset ..)
            _ = _ := by simp [pow_two]
        apply (div_le_one (sq_pos_of_pos (Nat.cast_pos.mpr hn'))).mpr
        exact_mod_cast hh
      have hnon := mul_nonneg hC (add_nonneg (add_nonneg (Real.rpow_nonneg (h₄ S) (1/3:ℝ)) (h₂ S)) hd)
      simp [bad,hreg]
      linarith
  have H := average_mono P k hpoint
  simp only [average_add,average_const P hn,average_mul] at H
  have hj : sampleAverage P k (fun S => (b4 S)^(1/3:ℝ)) ≤ (sampleAverage P k b4)^(1/3:ℝ) := by
    simpa only [sampleAverage,card_powersetCard] using
      average_cube_root (P.powersetCard k) (powersetCard_nonempty.mpr hn) b4 (fun S _ => h₄ S)
  have hbad : sampleAverage P k bad =
      (((P.powersetCard k).filter (fun S => ¬NoThreeCollinear S)).card : ℝ)/P.card.choose k := by
    unfold sampleAverage bad
    rw [sum_boole]
  rw [hbad] at H
  apply H.trans
  gcongr

end
end HullSampling
end ErdosPinnedDistances
