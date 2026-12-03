import Conjectures.ErdosPinnedDistanceIncidenceRichLines
import Conjectures.ErdosPinnedDistanceIncidenceTriangles

/-! Sites on more than one large carrier, and the four possible marked labels. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

/-- Lines determined by the sample and containing at least `r` sample points. -/
def largeCarriers (P : Finset Plane) (r : ℝ) :=
  (P.offDiag.image baseCarrier).filter fun l => r ≤ lineOccupancy P l

theorem proper_largeCarriers (P : Finset Plane) (r : ℝ) : ProperLineFamily (largeCarriers P r) :=
  fun l hl => proper_base_carriers (Subset.rfl : P.offDiag ⊆ P.offDiag) l (mem_filter.mp hl).1

/-- The size of a family of `c n^(2/3)`-rich lines is `O_c(n^(1/3))`. -/
theorem large_carrier_count (P : Finset Plane) {c : ℝ} (hc : 0 < c) (hn : 1 ≤ (P.card:ℝ))
    (hr : 80 ≤ c*(P.card:ℝ)^(2/3:ℝ)) :
    ((largeCarriers P (c*(P.card:ℝ)^(2/3:ℝ))).card:ℝ) ≤
      160^3*(1/c^3 + 1/c)*(P.card:ℝ)^(1/3:ℝ) := by
  let n : ℝ := P.card
  let r := c*n^(2/3:ℝ)
  let L := largeCarriers P r
  let k := ⌈r⌉₊
  have hrk : r ≤ k := Nat.le_ceil _
  have hk : 80 ≤ k := by exact_mod_cast (hr.trans hrk)
  have hL := rich_line_count_bound P L (proper_largeCarriers _ _) hk (by
    intro l hl; apply Nat.ceil_le.mpr; exact (mem_filter.mp hl).2)
  have hn' : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hr' : 0 < r := mul_pos hc (Real.rpow_pos_of_pos hn' _)
  have H : (L.card:ℝ) ≤ 160^3*(n^2/r^3 + n/r) := hL.trans (by gcongr)
  have h₁ : n^2/r^3 = 1/c^3 := by
    dsimp [r]; rw [mul_pow,← Real.rpow_mul_natCast hn'.le]; norm_num; field_simp
  have h₂ : n/r = (1/c)*n^(1/3:ℝ) := by
    dsimp [r]; rw [show n/(c*n^(2/3:ℝ)) = (1/c)*(n/n^(2/3:ℝ)) by ring]
    congr 1; nth_rw 1 [← Real.rpow_one n]; rw [← Real.rpow_sub hn']; norm_num
  rw [h₁,h₂] at H
  apply H.trans; have hh := Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 1/3)
  nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 1/c^3 by positivity)]

/-- For a fixed positive richness coefficient, the sites shared by large carriers
form a vanishing fraction of the entire sample. -/
theorem shared_large_carrier_sparsity {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ P : Finset Plane, N ≤ P.card →
      ((sharedCarrierSites P (largeCarriers P (c*(P.card:ℝ)^(2/3:ℝ)))).card:ℝ) ≤ ε*P.card := by
  let C := 160^3*(1/c^3+1/c)
  have hC : 0 < C := by dsimp [C]; positivity
  let B := max 1 (max (80/c) (C^2/ε))
  have hb₁ : 1 ≤ B := le_max_left ..
  have hb₂ : 80/c ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hb₃ : C^2/ε ≤ B := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨N,hN⟩ := exists_nat_gt (B^3)
  refine ⟨N,?_⟩; intro P hp
  let n : ℝ := P.card
  have hnN : (N:ℝ) ≤ n := by dsimp [n]; exact_mod_cast hp
  have hn : 1 ≤ n := by have := pow_le_pow_left₀ (by norm_num) hb₁ 3; norm_num at this; linarith
  have hn₀ := le_trans zero_le_one hn
  let r := n^(1/3:ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow hn (by norm_num)
  have h₃ : r^3=n := by dsimp [r]; rw [← Real.rpow_mul_natCast hn₀]; norm_num
  have h₂ : r^2=n^(2/3:ℝ) := by dsimp [r]; rw [← Real.rpow_mul_natCast hn₀]; norm_num
  have hbr : B ≤ r := by
    by_contra! h; have h' := pow_lt_pow_left₀ h (zero_le_one.trans hr) (by decide : 3 ≠ 0)
    rw [h₃] at h'; linarith
  have h80 : 80 ≤ c*n^(2/3:ℝ) := by
    rw [← h₂]; have h := (div_le_iff₀ hc).mp (hb₂.trans hbr)
    nlinarith only [h,mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by decide : 2 ≠ 0)) hc.le]
  let L := largeCarriers P (c*n^(2/3:ℝ))
  have hL : (L.card:ℝ) ≤ C*r := large_carrier_count P hc hn h80
  have hs : ((sharedCarrierSites P L).card:ℝ) ≤ (L.card:ℝ)^2 := by exact_mod_cast shared_carrier_sites_bound P L (proper_largeCarriers P _)
  have hεC := (div_le_iff₀ hε).mp (hb₃.trans hbr)
  change _ ≤ ε*n
  calc
    _ ≤ (C*r)^2 := hs.trans (pow_le_pow_left₀ (by positivity) hL 2)
    _ = C^2*r^2 := mul_pow ..
    _ ≤ (r*ε)*r^2 := mul_le_mul_of_nonneg_right hεC (sq_nonneg r)
    _ = _ := by rw [← h₃]; ring

/-- Number of ordered good quadruples having at least one label in `T`. -/
def quadruplesMeeting (P T : Finset Plane) : ℕ :=
  ∑ x ∈ P, ∑ a ∈ P, ∑ b ∈ P, (P.filter fun c => GoodTriple P x a b c ∧ (x ∈ T ∨ a ∈ T ∨ b ∈ T ∨ c ∈ T)).card

/-- Losing a set of `m` sites in any of the four labels costs at most `8nm`
ordered good quadruples, including the two orders of the remaining bases. -/
theorem quadruples_meeting_bound (P T : Finset Plane) : quadruplesMeeting P T ≤ 8*P.card*T.card := by
  let f (x a b c) : ℕ := if GoodTriple P x a b c then 1 else 0
  let g (z) (x a b c : Plane) := if z ∈ T then f x a b c else 0
  let mass (F : Plane → Plane → Plane → Plane → ℕ) := ∑ x ∈ P, ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, F x a b c
  have per (x a : Plane) : ∑ b ∈ P, ∑ c ∈ P, f x a b c ≤ 2 := by
    simp only [f,← card_filter]; change ∑ b ∈ P, completions P x a b ≤ 2
    rw [pin_base_multiplicity]; split <;> omega
  have count : ∑ z ∈ P, (if z ∈ T then 2 else 0 : ℕ) ≤ 2*T.card := by
    rw [← sum_filter]; simpa [mul_comm] using Nat.mul_le_mul_left 2 (card_le_card (show P.filter (· ∈ T) ⊆ T from fun _ h => (mem_filter.mp h).2))
  have base : mass (fun x a b c => g a x a b c) ≤ 2*P.card*T.card := by
    calc
      _ ≤ ∑ _x ∈ P, ∑ a ∈ P, (if a ∈ T then 2 else 0 : ℕ) := by
        apply sum_le_sum fun x _ => sum_le_sum fun a _ => ?_
        by_cases h : a∈T <;> simp [g,h,per]
      _ ≤ ∑ _x ∈ P, 2*T.card := sum_le_sum fun _ _ => count
      _ = _ := by simp; ring
  have pin : mass (fun x a b c => g x x a b c) ≤ 2*P.card*T.card := by
    calc
      _ ≤ ∑ x ∈ P, ∑ _a ∈ P, (if x ∈ T then 2 else 0 : ℕ) := by
        apply sum_le_sum fun x _ => sum_le_sum fun a _ => ?_
        by_cases h : x∈T <;> simp [g,h,per]
      _ = ∑ _a ∈ P, ∑ x ∈ P, (if x ∈ T then 2 else 0 : ℕ) := sum_comm
      _ ≤ ∑ _a ∈ P, 2*T.card := sum_le_sum fun _ _ => count
      _ = _ := by simp; ring
  have hswap₁ (z x a b c : Plane) : g z x a b c = g z x b a c := by
    have he : GoodTriple P x a b c ↔ GoodTriple P x b a c := ⟨fun h => h.swap_first,fun h => h.swap_first⟩
    simp [g,f,he]
  have hswap₂ (z x a b c : Plane) : g z x a b c = g z x a c b := by
    have he : GoodTriple P x a b c ↔ GoodTriple P x a c b := ⟨fun h => h.swap_last,fun h => h.swap_last⟩
    simp [g,f,he]
  have H₂ : mass (fun x a b c => g b x a b c) = mass (fun x a b c => g a x a b c) := by
    unfold mass; apply sum_congr rfl; intro x _; rw [sum_comm]; apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _; apply sum_congr rfl; intro c _; exact hswap₁ ..
  have H₃ : mass (fun x a b c => g c x a b c) = mass (fun x a b c => g b x a b c) := by
    unfold mass; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro a _
    rw [sum_comm]; apply sum_congr rfl; intro b _; apply sum_congr rfl; intro c _; exact hswap₂ ..
  have step (x a b c : Plane) : (if GoodTriple P x a b c ∧ (x∈T ∨ a∈T ∨ b∈T ∨ c∈T) then 1 else 0 : ℕ) ≤
      g x x a b c + g a x a b c + g b x a b c + g c x a b c := by
    split
    · rename_i ht; obtain ⟨h,ht⟩ := ht; rcases ht with h' | h' | h' | h' <;> simp [g,f,h,h'] <;> omega
    · exact Nat.zero_le _
  calc
    _ ≤ mass (fun x a b c => g x x a b c + g a x a b c + g b x a b c + g c x a b c) := by
      simp only [quadruplesMeeting,card_filter]; exact sum_le_sum fun x _ => sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => step x a b c
    _ = mass (fun x a b c => g x x a b c) + mass (fun x a b c => g a x a b c) + mass (fun x a b c => g b x a b c) + mass (fun x a b c => g c x a b c) := by simp [mass,sum_add_distrib]
    _ ≤ (2*P.card*T.card)+(2*P.card*T.card)+(2*P.card*T.card)+(2*P.card*T.card) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add pin base) (H₂.le.trans base)) ((H₃.trans H₂).le.trans base)
    _ = _ := by ring

end
end ErdosPinnedDistances
