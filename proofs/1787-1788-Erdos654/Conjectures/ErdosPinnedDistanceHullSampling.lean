import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Double-sampling estimates for conflict sets in a finite range decomposition. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset
noncomputable section
open Classical

/-- Retaining an arbitrary certificate of at most seven members in a random half-sample
has probability at least four to the power minus seven. -/
theorem half_sample_certificate {α : Type*} (F D : Finset α) (m : ℕ)
    (hF : F.card = 2*m) (hm : 14 ≤ m) (hD : D ⊆ F) (hd : D.card ≤ 7) :
    (F.powersetCard m).card ≤ 4^7 * ((F.powersetCard m).filter (D ⊆ ·)).card := by
  classical
  let d := D.card
  have hdm : d ≤ m := by dsimp [d]; omega
  rw [card_filter_powersetCard_subset D F m hD hdm,card_powersetCard,hF]
  change (2*m).choose m ≤ 4^7 * (2*m-d).choose (m-d)
  have h1 := (2*m).descFactorial_le_pow d
  have h2 := m.pow_sub_le_descFactorial d
  have h3 : 2*m ≤ 4*(m+1-d) := by dsimp [d]; omega
  have h4 := Nat.pow_le_pow_left h3 d
  rw [mul_pow 4] at h4
  have h5 : (2*m).choose d ≤ 4^7 * m.choose d := by
    apply le_of_mul_le_mul_left (a := d.factorial) _ (Nat.factorial_pos d)
    rw [← Nat.descFactorial_eq_factorial_mul_choose,mul_left_comm,← Nat.descFactorial_eq_factorial_mul_choose]
    exact h1.trans (h4.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd) h2))
  apply le_of_mul_le_mul_right (a := m.choose d) _ (Nat.choose_pos hdm)
  rw [Nat.choose_mul hdm]
  calc
    _ ≤ (4^7 * m.choose d) * (2*m-d).choose (m-d) := Nat.mul_le_mul_right _ h5
    _ = _ := by ac_rfl

/-- The binomial expansion bounds every conflict moment, with an explicit factorial constant. -/
theorem missed_conflict_moment (m k : ℕ) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    b^k*(1-b)^m ≤ (k.factorial : ℝ) / ((m:ℝ)+1)^k := by
  have hterm :
      b^k*(1-b)^m * (m+k).choose k ≤ (b+(1-b))^(m+k) := by
    rw [add_pow]
    have h := single_le_sum (s := range (m+k+1))
      (f := fun i => b^i*(1-b)^(m+k-i)*((m+k).choose i : ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (by omega : k < m+k+1))
    simpa using h
  have hc := Nat.pow_le_choose (α := ℝ) k (m+k)
  rw [show m+k+1-k=m+1 by omega] at hc
  push_cast at hc
  apply (le_div_iff₀ (by positivity)).mpr
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hf).mp hc) (by positivity : 0 ≤ b^k*(1-b)^m)
  have hterm' : b^k*(1-b)^m * (m+k).choose k ≤ 1 := by simpa using hterm
  calc
    _ ≤ _ := hh
    _ = (b^k*(1-b)^m * (m+k).choose k)*k.factorial := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hterm' hf.le

/-- Sampling without replacement can only decrease the miss probability relative to
independent draws. The identity is integral and also covers insufficient allowed sites. -/
theorem choose_miss_bound {a n : ℕ} (ha : a ≤ n) (m : ℕ) :
    a.choose m*n^m ≤ n.choose m*a^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hma : a ≤ m
    · rw [Nat.choose_eq_zero_of_lt (by omega : a < m+1)]
      simp
    have ham : m ≤ a := by omega
    have hnm := ham.trans ha
    have hsub : (a-m)*n ≤ (n-m)*a := by
      rw [Nat.sub_mul,Nat.sub_mul]
      have hm := Nat.mul_le_mul_left m ha
      rw [mul_comm n a]
      omega
    apply le_of_mul_le_mul_right (a := m+1) _ (by omega)
    calc
      _ = (a.choose (m+1)*(m+1))*(n^m*n) := by rw [pow_succ]; ac_rfl
      _ = (a.choose m*n^m)*((a-m)*n) := by rw [Nat.choose_succ_right_eq]; ac_rfl
      _ ≤ (n.choose m*a^m)*((n-m)*a) := Nat.mul_le_mul ih hsub
      _ = (n.choose (m+1)*(m+1))*(a^m*a) := by rw [Nat.choose_succ_right_eq]; ac_rfl
      _ = _ := by rw [pow_succ]; ac_rfl

/-- Weighted persistence, averaged over all possible halves of a fixed sample. -/
theorem certificate_double_count {α δ : Type*} (F : Finset α) (m : ℕ) (hF : F.card = 2*m)
    (hm : 14 ≤ m) (pieces : Finset α → Finset δ) (conflict : δ → Finset α)
    (havoid : ∀ d ∈ pieces F, Disjoint F (conflict d))
    (hpersist : ∀ d ∈ pieces F, ∃ D ⊆ F, D.card ≤ 7 ∧
      ∀ R ∈ F.powersetCard m, D ⊆ R → d ∈ pieces R)
    (w : δ → ℝ) (hw : ∀ d, 0 ≤ w d) :
    ((F.powersetCard m).card : ℝ) * ∑ d ∈ pieces F, w d ≤
      4^7 * ∑ R ∈ F.powersetCard m, ∑ d ∈ (pieces R).filter (fun d => Disjoint F (conflict d)), w d := by
  classical
  let H := F.powersetCard m
  let survives (R : Finset α) (d : δ) : ℝ :=
    if d ∈ pieces R ∧ Disjoint F (conflict d) then w d else 0
  have hd (d : δ) (hd : d ∈ pieces F) :
      (H.card : ℝ)*w d ≤ 4^7 * ∑ R ∈ H, survives R d := by
    obtain ⟨D,hDF,hD,hp⟩ := hpersist d hd
    have hc : (H.card : ℝ) ≤ 4^7 * ((H.filter (D ⊆ ·)).card : ℝ) := by
      exact_mod_cast half_sample_certificate F D m hF hm hDF hD
    have hsum : ∑ R ∈ H.filter (D ⊆ ·), survives R d = ((H.filter (D ⊆ ·)).card : ℝ) * w d := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro R hR
      obtain ⟨hR,hDR⟩ := mem_filter.mp hR
      simp [survives,hp R hR hDR,havoid d hd]
    calc
      _ ≤ (4^7*((H.filter (D ⊆ ·)).card : ℝ))*w d := mul_le_mul_of_nonneg_right hc (hw d)
      _ = 4^7 * ∑ R ∈ H.filter (D ⊆ ·), survives R d := by rw [hsum,mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by
          dsimp [survives]; split <;> simp [hw]
  rw [mul_sum]
  calc
    _ ≤ ∑ d ∈ pieces F, 4^7 * ∑ R ∈ H, survives R d := sum_le_sum hd
    _ = 4^7 * ∑ R ∈ H, ∑ d ∈ pieces F, survives R d := by rw [← mul_sum,sum_comm]
    _ ≤ _ := by
      gcongr with R hR
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact mem_filter.mpr (mem_filter.mp hd).2
      · intro d _ _
        exact hw d

end
end HullSampling
end ErdosPinnedDistances
