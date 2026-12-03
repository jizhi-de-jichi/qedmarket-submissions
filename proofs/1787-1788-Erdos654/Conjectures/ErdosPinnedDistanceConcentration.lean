import Conjectures.ErdosPinnedDistanceQuadruples

/-! Finite pair-marginal discrepancies and the threefold disk enlargement used for tightness. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

def pinBaseWeight (P : Finset Plane) (q : Plane × Plane) : ℝ :=
  ∑ b ∈ P, (completions P q.1 q.2 b : ℝ)

def baseBaseWeight (P : Finset Plane) (q : Plane × Plane) : ℝ :=
  ∑ x ∈ P, (completions P x q.1 q.2 : ℝ)

private theorem pinBaseWeight_le (P : Finset Plane) (x a : Plane) : pinBaseWeight P (x,a) ≤ 2 := by
  unfold pinBaseWeight
  rw [← Nat.cast_sum, pin_base_multiplicity]
  split <;> norm_num

private theorem baseBaseWeight_le {P : Finset Plane} (h : NoThreeCollinear P) (a b : Plane) :
    baseBaseWeight P (a,b) ≤ 2 := by
  unfold baseBaseWeight
  rw [← Nat.cast_sum]
  exact_mod_cast base_base_multiplicity h a b

private theorem discrepancy {P : Finset Plane} {w : Plane × Plane → ℝ}
    (hle : ∀ q ∈ P ×ˢ P, w q ≤ 2) (ht : ∑ q ∈ P ×ˢ P, w q = quadrupleCount P)
    (S : Finset (Plane × Plane)) (hS : S ⊆ P ×ˢ P) :
    0 ≤ 2 * (S.card : ℝ) - ∑ q ∈ S, w q ∧
      2 * (S.card : ℝ) - ∑ q ∈ S, w q ≤ 2 * ((P.card : ℝ) + exceptionalPairs P) := by
  have diff (T : Finset (Plane × Plane)) :
      ∑ q ∈ T, (2-w q) = 2 * (T.card : ℝ) - ∑ q ∈ T, w q := by
    rw [sum_sub_distrib]; simp [mul_comm]
  rw [← diff]
  constructor
  · exact sum_nonneg fun q hq => sub_nonneg.mpr (hle q (hS hq))
  · calc
      _ ≤ ∑ q ∈ P ×ˢ P, (2 - w q) :=
        sum_le_sum_of_subset_of_nonneg hS fun q hq _ => sub_nonneg.mpr (hle q hq)
      _ = _ := by rw [diff, ht, quadrupleCount_eq]; simp [pairMass]; ring

/-- The unnormalized pair law is obtained from constant multiplicity two by deleting
at most twice the sum of the diagonal count and the exceptional-pair count. -/
theorem pinBase_discrepancy (P : Finset Plane) (S : Finset (Plane × Plane)) (hS : S ⊆ P ×ˢ P) :
    0 ≤ 2 * (S.card : ℝ) - ∑ q ∈ S, pinBaseWeight P q ∧
      2 * (S.card : ℝ) - ∑ q ∈ S, pinBaseWeight P q ≤
        2 * ((P.card : ℝ) + exceptionalPairs P) := by
  apply discrepancy (fun q _ => pinBaseWeight_le P q.1 q.2) _ S hS
  rw [sum_product]; rfl

theorem baseBase_discrepancy {P : Finset Plane} (h : NoThreeCollinear P)
    (S : Finset (Plane × Plane)) (hS : S ⊆ P ×ˢ P) :
    0 ≤ 2 * (S.card : ℝ) - ∑ q ∈ S, baseBaseWeight P q ∧
      2 * (S.card : ℝ) - ∑ q ∈ S, baseBaseWeight P q ≤
        2 * ((P.card : ℝ) + exceptionalPairs P) := by
  apply discrepancy (fun q _ => baseBaseWeight_le h q.1 q.2) _ S hS
  rw [sum_product]
  unfold baseBaseWeight quadrupleCount
  simp only
  conv_lhs => enter [2,a]; rw [sum_comm]
  rw [sum_comm]

private theorem completions_zero_of_far {P : Finset Plane} {o x a b : Plane} {R : ℝ}
    (hx : dist x o ≤ R) (hb : dist b o ≤ R) (ha : 3 * R < dist a o) :
    completions P x a b = 0 := by
  rw [completions_eq, ite_eq_right]
  rintro ⟨_,_,hm⟩
  have hd : dist x b = dist x a := (mem_filter.mp (mem_of_mem_erase hm)).2
  have h₁ := dist_triangle_left a o x
  have h₂ := dist_triangle_right x b o
  linarith [dist_comm a x, dist_comm b o, dist_comm x o, dist_comm b x, dist_comm o a]

/-- If a disk contains at least two thirds of the sites, the mass outside its threefold
enlargement is bounded in terms of the exceptional ordered pairs. Uniform in center and radius. -/
theorem threefold_disk_tail {P : Finset Plane} (h : NoThreeCollinear P) (o : Plane) (R : ℝ)
    (hmass : 2 * P.card ≤ 3 * (P.filter (fun x => dist x o ≤ R)).card) :
    (P.card : ℝ) * ((P.filter (fun a => 3 * R < dist a o)).card : ℝ) ≤
      3 * ((P.card : ℝ) + exceptionalPairs P) := by
  let B := P.filter (fun x => dist x o ≤ R)
  let A := P.filter (fun a => 3 * R < dist a o)
  let C := P \ B
  have hB : B ⊆ P := filter_subset ..
  have hA : A ⊆ P := filter_subset ..
  have hC : C ⊆ P := sdiff_subset
  have near (x a : Plane) (hx : x ∈ B) (ha : a ∈ A) :
      pinBaseWeight P (x,a) = ∑ b ∈ C, (completions P x a b : ℝ) := by
    symm
    apply sum_subset hC
    intro b hb hbC
    have hbB : b ∈ B := by by_contra hn; exact hbC (mem_sdiff.mpr ⟨hb,hn⟩)
    rw [completions_zero_of_far (mem_filter.mp hx).2 (mem_filter.mp hbB).2 (mem_filter.mp ha).2]
    norm_num
  have perBase (a : Plane) (ha : a ∈ A) :
      ∑ x ∈ P, pinBaseWeight P (x,a) ≤ 4 * (C.card : ℝ) := by
    have h₁ : ∑ x ∈ C, pinBaseWeight P (x,a) ≤ ∑ _x ∈ C, (2 : ℝ) :=
      sum_le_sum fun x _ => pinBaseWeight_le P x a
    have h₂ : ∑ x ∈ B, pinBaseWeight P (x,a) ≤ ∑ _b ∈ C, (2 : ℝ) := by
      rw [sum_congr rfl (fun x hx => near x a hx ha), sum_comm]
      apply sum_le_sum
      intro b _
      exact (sum_le_sum_of_subset_of_nonneg hB (fun x _ _ => Nat.cast_nonneg _)).trans
        (baseBaseWeight_le h a b)
    have hpart := sum_sdiff (f := fun x => pinBaseWeight P (x,a)) hB
    change ∑ x ∈ C, _ + ∑ x ∈ B, _ = _ at hpart
    simp only [sum_const, nsmul_eq_mul] at h₁ h₂
    linarith
  have low := (pinBase_discrepancy P (P ×ˢ A) (product_subset_product (by rfl) hA)).2
  rw [sum_product, sum_comm] at low
  have high := sum_le_sum (s := A) perBase
  simp only [sum_const, nsmul_eq_mul] at high
  simp only [card_product, Nat.cast_mul] at low
  have hcc : (C.card : ℝ) = (P.card : ℝ) - B.card := by
    rw [show C = P \ B from rfl,card_sdiff_of_subset hB,Nat.cast_sub (card_le_card hB)]
  have hm : (2 : ℝ) * P.card ≤ 3 * B.card := by exact_mod_cast hmass
  have hmul := mul_nonneg (sub_nonneg.mpr hm) (Nat.cast_nonneg (α := ℝ) A.card)
  change (P.card : ℝ) * A.card ≤ _
  rw [hcc] at high
  nlinarith

end
end ErdosPinnedDistances
