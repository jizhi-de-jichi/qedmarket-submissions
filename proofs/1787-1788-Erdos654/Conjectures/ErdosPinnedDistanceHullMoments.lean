import Conjectures.ErdosPinnedDistanceHullSampling

/-! The full and half sample conflict moments, with explicit finite-population constants. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset
noncomputable section
open Classical

private theorem extension_count {α : Type*} (P R B : Finset α) (m : ℕ)
    (hR : R ⊆ P) (hB : B ⊆ P) (hd : Disjoint R B) (hm : R.card = m) :
    ((P.powersetCard (2*m)).filter (fun F => R ⊆ F ∧ Disjoint F B)).card =
      (P.card - m - B.card).choose m := by
  have hRB : R ⊆ P \ B := by
    intro x hx
    exact mem_sdiff.mpr ⟨hR hx,Finset.disjoint_left.mp hd hx⟩
  have he : (P.powersetCard (2*m)).filter (fun F => R ⊆ F ∧ Disjoint F B) =
      ((P \ B).powersetCard (2*m)).filter (R ⊆ ·) := by
    ext F
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨hf,hc⟩,hr,hd⟩
      exact ⟨⟨fun x hx => mem_sdiff.mpr ⟨hf hx,Finset.disjoint_left.mp hd hx⟩,hc⟩,hr⟩
    · rintro ⟨⟨hf,hc⟩,hr⟩
      exact ⟨⟨fun _ hx => (mem_sdiff.mp (hf hx)).1,hc⟩,hr,
        Finset.disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (hf hx)).2)⟩
  rw [he,card_filter_powersetCard_subset _ _ _ hRB (by omega),card_sdiff_of_subset hB,hm]
  congr 1 <;> omega

private theorem moment_extensions (n m b k : ℕ) (hm : 0 < m) (hmn : 2*m ≤ n) (hb : b ≤ n-m) :
    ((n-m-b).choose m : ℝ)*((b:ℝ)/n)^k ≤
      ((n-m).choose m : ℝ)*(k.factorial/((m:ℝ)+1)^k) := by
  have hn : 0 < n := by omega
  have hnm : 0 < n-m := by omega
  have hy := choose_miss_bound (a := n-m-b) (n := n-m) (Nat.sub_le _ _) m
  have hc : (((n-m-b).choose m : ℕ):ℝ)*((n-m:ℕ):ℝ)^m ≤
      (((n-m).choose m : ℕ):ℝ)*((n-m-b:ℕ):ℝ)^m := by exact_mod_cast hy
  have hnm' : 0 < ((n-m:ℕ):ℝ) := by exact_mod_cast hnm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hratio : (((n-m-b:ℕ):ℝ) / ((n-m:ℕ):ℝ)) ≤ 1-(b:ℝ)/n := by
    rw [Nat.cast_sub hb, Nat.cast_sub (by omega : m ≤ n)]
    have hnm'' : 0 < (n:ℝ)-m := by rw [← Nat.cast_sub (by omega : m ≤ n)]; exact hnm'
    field_simp [hn'.ne',hnm''.ne']
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (Nat.cast_nonneg (α := ℝ) m)]
  have hmiss : (((n-m-b).choose m : ℕ):ℝ) ≤ ((n-m).choose m : ℝ)*(1-(b:ℝ)/n)^m := by
    calc
      _ ≤ ((n-m).choose m : ℝ)*(((n-m-b:ℕ):ℝ)/((n-m:ℕ):ℝ))^m := by
        rwa [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hnm' _)]
      _ ≤ _ := by gcongr
  have hfrac : (b:ℝ)/n ≤ 1 := by
    apply (div_le_one hn').mpr; exact_mod_cast (by omega : b ≤ n)
  calc
    _ ≤ (((n-m).choose m : ℝ)*(1-(b:ℝ)/n)^m)*((b:ℝ)/n)^k :=
      mul_le_mul_of_nonneg_right hmiss (by positivity)
    _ = ((n-m).choose m : ℝ)*(((b:ℝ)/n)^k*(1-(b:ℝ)/n)^m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (missed_conflict_moment m k (by positivity) hfrac) (by positivity)

/-- The total conflict moment over full samples is bounded by the total number of
pieces over half samples, after multiplying by their respective sampling denominators. -/
theorem full_sample_moment {α δ : Type*} (P : Finset α) (m k : ℕ) (hm : 14 ≤ m)
    (hn : 2*m ≤ P.card) (pieces : Finset α → Finset δ) (conflict : δ → Finset α)
    (hsubs : ∀ d, conflict d ⊆ P)
    (havoid : ∀ F ⊆ P, ∀ d ∈ pieces F, Disjoint F (conflict d))
    (hpersist : ∀ F ∈ P.powersetCard (2*m), ∀ d ∈ pieces F, ∃ D ⊆ F, D.card ≤ 7 ∧
      ∀ R ∈ F.powersetCard m, D ⊆ R → d ∈ pieces R) :
    (∑ F ∈ P.powersetCard (2*m), ∑ d ∈ pieces F, ((conflict d).card / (P.card : ℝ))^k) /
      (P.card.choose (2*m)) ≤
      (4^7*k.factorial / ((m:ℝ)+1)^k) *
      ((∑ R ∈ P.powersetCard m, ((pieces R).card : ℝ)) / P.card.choose m) := by
  let fs := P.powersetCard (2*m)
  let rs := P.powersetCard m
  let w (d : δ) := ((conflict d).card / (P.card : ℝ))^k
  let W (F R : Finset α) := ∑ d ∈ (pieces R).filter (fun d => Disjoint F (conflict d)), w d
  have hfp (F : Finset α) (hf : F ∈ fs) : F ⊆ P ∧ F.card = 2*m := mem_powersetCard.mp hf
  have hsub (F : Finset α) (hf : F ∈ fs) :
      F.powersetCard m = rs.filter (· ⊆ F) := by
    ext R
    simp only [rs,mem_filter,mem_powersetCard]
    exact ⟨fun ⟨hRF,hRm⟩ => ⟨⟨hRF.trans (hfp F hf).1,hRm⟩,hRF⟩,
      fun ⟨⟨_,hRm⟩,hRF⟩ => ⟨hRF,hRm⟩⟩
  have hcert (F : Finset α) (hf : F ∈ fs) :
      ((2*m).choose m : ℝ)*(∑ d ∈ pieces F,w d) ≤
        4^7 * ∑ R ∈ rs, if R ⊆ F then W F R else 0 := by
    have H := certificate_double_count F m (hfp F hf).2 hm pieces conflict
      (havoid F (hfp F hf).1) (hpersist F hf) w (fun d => by dsimp [w]; positivity)
    rw [card_powersetCard,(hfp F hf).2,hsub F hf,sum_filter] at H
    exact H
  have hhalf (R : Finset α) (hr : R ∈ rs) :
      ∑ F ∈ fs, (if R ⊆ F then W F R else 0) ≤
        ((P.card-m).choose m : ℝ)*(k.factorial/((m:ℝ)+1)^k)*(pieces R).card := by
    obtain ⟨hRP,hrm⟩ := mem_powersetCard.mp hr
    have hor (F : Finset α) : (if R ⊆ F then W F R else 0) =
        ∑ d ∈ pieces R, if R ⊆ F ∧ Disjoint F (conflict d) then w d else 0 := by
      by_cases hRF : R ⊆ F <;> simp [W,sum_filter,hRF]
    simp_rw [hor]
    rw [sum_comm]
    rw [← nsmul_eq_mul',← sum_const]
    apply sum_le_sum
    intro d hd
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hd' := havoid R hRP d hd
    have hb : (conflict d).card ≤ P.card - m := by
      have hc := card_le_card (show conflict d ⊆ P \ R from fun x hx =>
        mem_sdiff.mpr ⟨hsubs d hx,Finset.disjoint_left.mp hd'.symm hx⟩)
      rwa [card_sdiff_of_subset hRP,hrm] at hc
    rw [show (fs.filter fun F => R ⊆ F ∧ Disjoint F (conflict d)).card = _ from
      extension_count P R (conflict d) m hRP (hsubs d) hd' hrm]
    exact moment_extensions _ _ _ _ (by omega) hn hb
  have hraw :
      ((2*m).choose m : ℝ)*(∑ F ∈ fs, ∑ d ∈ pieces F,w d) ≤
        4^7 * (((P.card-m).choose m : ℝ)*(k.factorial/((m:ℝ)+1)^k)*
          ∑ R ∈ rs, ((pieces R).card : ℝ)) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ F ∈ fs, 4^7 * ∑ R ∈ rs, if R ⊆ F then W F R else 0 := sum_le_sum hcert
      _ = 4^7 * ∑ R ∈ rs, ∑ F ∈ fs, if R ⊆ F then W F R else 0 := by rw [← mul_sum,sum_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_sum]
        exact sum_le_sum hhalf
  have heq : ((P.card.choose (2*m):ℕ):ℝ)*((2*m).choose m : ℝ) =
      (P.card.choose m : ℝ)*((P.card-m).choose m : ℝ) := by
    exact_mod_cast (by simpa [two_mul] using
      (Nat.choose_mul (n := P.card) (k := 2*m) (s := m) (by omega)))
  have hn₂ : (0:ℝ) < P.card.choose (2*m) := by exact_mod_cast Nat.choose_pos hn
  have hnm : (0:ℝ) < P.card.choose m := by exact_mod_cast Nat.choose_pos (by omega : m ≤ P.card)
  have hp : (0:ℝ) < (P.card-m).choose m := by exact_mod_cast Nat.choose_pos (by omega : m ≤ P.card-m)
  change (∑ F ∈ fs, ∑ d ∈ pieces F, w d) / _ ≤ _ * ((∑ R ∈ rs, ((pieces R).card : ℝ)) / _)
  rw [← mul_div_assoc,div_le_div_iff₀ hn₂ hnm]
  apply le_of_mul_le_mul_right (a := ((P.card-m).choose m : ℝ)) _ hp
  calc
    _ = (((2*m).choose m : ℝ)*(∑ F ∈ fs, ∑ d ∈ pieces F,w d))*(P.card.choose (2*m) : ℝ) := by
      rw [mul_assoc,← heq]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hraw hn₂.le).trans_eq (by ring)

end
end HullSampling
end ErdosPinnedDistances
