import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! The finite mass extraction from comparable dyadic carrier groups in Appendix C. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

private theorem sum_over_neighbors {α β : Type*} (I : Finset α) (J : Finset β)
    (near : α → β → Prop) {L : ℕ} (deg : ∀ i ∈ I, (J.filter (near i)).card ≤ L)
    (a : α → ℝ) (mass : ∑ i ∈ I, a i ≤ 1) (hn : ∀ i ∈ I, 0 ≤ a i) {u : ℝ} (hu : 0 ≤ u) :
    (∑ i ∈ I, ∑ j ∈ J, if near i j then u*a i else 0) ≤ L*u := by
  have row (i) (hi : i ∈ I) : (∑ j ∈ J, if near i j then u*a i else 0) ≤ (L*u)*a i := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (deg i hi)) (mul_nonneg hu (hn i hi))
  have h := sum_le_sum row
  rw [← mul_sum] at h
  exact h.trans ((mul_le_mul_of_nonneg_left mass (mul_nonneg (Nat.cast_nonneg _) hu)).trans_eq (mul_one _))

private theorem heavy_count {α : Type*} (I : Finset α) (a : α → ℝ) (mass : ∑ i ∈ I, a i ≤ 1)
    (hn : ∀ i ∈ I, 0 ≤ a i) (u : ℝ) :
    ((I.filter (fun i => u ≤ a i)).card : ℝ)*u ≤ 1 := by
  let H := I.filter (fun i => u ≤ a i)
  have h := sum_le_sum (s := H) (fun i hi => (mem_filter.mp hi).2)
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i hi _ => hn i hi)).trans mass)

/-- A dense collection of comparable pin–base pairs has a dense source and target
group. Only the number L of groups comparable to any one group enters the bound. -/
theorem heavy_neighboring_carrier_groups {α β : Type*} (I : Finset α) (J : Finset β)
    (near : α → β → Prop) {L : ℕ} (rowDeg : ∀ i ∈ I, (J.filter (near i)).card ≤ L)
    (colDeg : ∀ j ∈ J, (I.filter (fun i => near i j)).card ≤ L)
    (a : α → ℝ) (b : β → ℝ) (c : α → β → ℝ) {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u)
    (cutoff : 8*(L : ℝ)*u ≤ δ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ j ∈ J, 0 ≤ b j)
    (massA : ∑ i ∈ I, a i ≤ 1) (massB : ∑ j ∈ J, b j ≤ 1)
    (dom : ∀ i ∈ I, ∀ j ∈ J, c i j ≤ a i*b j)
    (support : ∀ i ∈ I, ∀ j ∈ J, ¬ near i j → c i j = 0)
    (dense : δ ≤ ∑ i ∈ I, ∑ j ∈ J, c i j) :
    ∃ i ∈ I, ∃ j ∈ J, near i j ∧ u ≤ a i ∧ u ≤ b j ∧ δ*u^2/2 ≤ c i j := by
  let A := I.filter (fun i => u ≤ a i)
  let B := J.filter (fun j => u ≤ b j)
  let v := δ*u^2/2
  have hA : (A.card : ℝ)*u ≤ 1 := heavy_count I a massA ha u
  have hB : (B.card : ℝ)*u ≤ 1 := heavy_count J b massB hb u
  have hv : 0 < v := by dsimp [v]; positivity
  by_contra! no
  have pt (i) (hi : i ∈ I) (j) (hj : j ∈ J) : c i j ≤
      ((if near i j then u*a i else 0) + (if near i j then u*b j else 0)) +
      (if i ∈ A ∧ j ∈ B then v else 0) := by
    have hz : 0 ≤ (if i ∈ A ∧ j ∈ B then v else 0) := by split <;> simp [hv.le]
    by_cases he : near i j
    · simp only [he,ite_true]
      by_cases hia : i ∈ A
      · by_cases hjb : j ∈ B
        · have hl := no i hi j hj he (mem_filter.mp hia).2 (mem_filter.mp hjb).2
          change c i j < v at hl
          simp only [hia,hjb,and_self,ite_true]
          linarith [mul_nonneg hu.le (ha i hi),mul_nonneg hu.le (hb j hj)]
        · have small : b j < u := lt_of_not_ge (fun h => hjb (mem_filter.mpr ⟨hj,h⟩))
          nlinarith only [hz,dom i hi j hj,mul_le_mul_of_nonneg_left small.le (ha i hi),mul_nonneg hu.le (hb j hj)]
      · have small : a i < u := lt_of_not_ge (fun h => hia (mem_filter.mpr ⟨hi,h⟩))
        nlinarith only [hz,dom i hi j hj,mul_le_mul_of_nonneg_right small.le (hb j hj),mul_nonneg hu.le (ha i hi)]
    · simp only [he,ite_false,add_zero,zero_add,support i hi j hj he]
      exact hz
  have h := sum_le_sum fun i hi => sum_le_sum (pt i hi)
  simp only [sum_add_distrib] at h
  have ha' := sum_over_neighbors I J near rowDeg a massA ha hu.le
  have hb' : (∑ i ∈ I, ∑ j ∈ J, if near i j then u*b j else 0) ≤ L*u := by
    rw [sum_comm]
    exact sum_over_neighbors J I (fun j i => near i j) colDeg b massB hb hu.le
  have idRow (i) : (∑ j ∈ J, if i ∈ A ∧ j ∈ B then v else 0) = if i ∈ A then (B.card : ℝ)*v else 0 := by
    by_cases hi : i ∈ A
    · have he : J.filter (fun j => j ∈ B) = B := by ext; simp [B]
      simp only [hi,true_and,ite_true,← sum_filter,he,sum_const,nsmul_eq_mul]
    · simp [hi]
  have hheavy : (∑ i ∈ I, ∑ j ∈ J, if i ∈ A ∧ j ∈ B then v else 0) ≤ δ/2 := by
    simp_rw [idRow]
    have eq : I.filter (fun i => i ∈ A) = A := by ext; simp [A]
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul]
    have ab := mul_le_mul hA hB (mul_nonneg (Nat.cast_nonneg _) hu.le) zero_le_one
    dsimp [v]
    nlinarith only [mul_le_mul_of_nonneg_left ab hδ.le]
  linarith only [h,ha',hb',hheavy,dense,cutoff,hδ]

/-- Dyadic groups whose indices differ by at most d give at most 2d+1 neighbors. -/
theorem neighboring_dyadic_count (S : Finset ℕ) (i d : ℕ) :
    (S.filter (fun j => i ≤ j+d ∧ j ≤ i+d)).card ≤ 2*d+1 := by
  have hs : S.filter (fun j => i ≤ j+d ∧ j ≤ i+d) ⊆ Icc (i-d) (i+d) := by
    intro j hj
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨by omega,h₂⟩
  apply (card_le_card hs).trans
  rw [Nat.card_Icc]
  omega

/-- Multiplicatively comparable positive populations give neighboring dyadic groups. -/
theorem comparable_dyadic_indices {m n A d : ℕ} (hA : A ≤ 2^d)
    (h : m ≤ A*n) : Nat.log 2 m ≤ Nat.log 2 n + d := by
  have hpow : n < 2^(Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have hm : m < 2^((Nat.log 2 n + d)+1) := by
    calc
      _ ≤ A*n := h
      _ ≤ 2^d*n := Nat.mul_le_mul_right _ hA
      _ < 2^d*2^(Nat.log 2 n+1) := Nat.mul_lt_mul_of_pos_left hpow (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hlog := (Nat.log_lt_of_lt_pow' (b := 2) (by omega : Nat.log 2 n + d + 1 ≠ 0) hm)
  omega

end
end ErdosPinnedDistances
