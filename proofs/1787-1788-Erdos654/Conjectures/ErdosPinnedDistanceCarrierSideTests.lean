import Conjectures.ErdosPinnedDistanceCarrierExceptions

/-! Weighted tests of the three base sides among the wholly unmarked good samples. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

def unmarkedSamples {ι : Type*} (P : Finset Plane) (g : Plane → Option ι) :=
  (goodSamples P).filter (unmarkedSample P g)

def baseSideSum (f : Plane → Plane → ℝ) (q : SamplePoint) :=
  f q.2.1 q.2.2.1 + f q.2.1 q.2.2.2 + f q.2.2.1 q.2.2.2

private theorem unmarked_swap_sum {ι : Type*} (P : Finset Plane) (g : Plane → Option ι)
    (F : SamplePoint → ℝ) :
    let U := unmarkedSamples P g
    (∑ q ∈ U, F q) = ∑ q ∈ U, F (q.1,q.2.2.1,q.2.1,q.2.2.2) ∧
    (∑ q ∈ U, F q) = ∑ q ∈ U, F (q.1,q.2.1,q.2.2.2,q.2.2.1) := by
  let s (q : SamplePoint) : SamplePoint := (q.1,q.2.2.1,q.2.1,q.2.2.2)
  let t (q : SamplePoint) : SamplePoint := (q.1,q.2.1,q.2.2.2,q.2.2.1)
  have mems (q) (hq : q ∈ unmarkedSamples P g) : s q ∈ unmarkedSamples P g := by
    obtain ⟨hg,hu⟩ := mem_filter.mp hq
    obtain ⟨labels,h⟩ := mem_filter.mp hg
    obtain ⟨hx,ha,hb,hc⟩ := (by simpa only [mem_product] using labels :
      q.1 ∈ P ∧ q.2.1 ∈ P ∧ q.2.2.1 ∈ P ∧ q.2.2.2 ∈ P)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,h.swap_first⟩,?_⟩
    · simpa only [s,mem_product] using And.intro hx ⟨hb,ha,hc⟩
    · simpa only [s,unmarkedSample,← h.equal_distances.1] using hu
  have memt (q) (hq : q ∈ unmarkedSamples P g) : t q ∈ unmarkedSamples P g := by
    obtain ⟨hg,hu⟩ := mem_filter.mp hq
    obtain ⟨labels,h⟩ := mem_filter.mp hg
    obtain ⟨hx,ha,hb,hc⟩ := (by simpa only [mem_product] using labels :
      q.1 ∈ P ∧ q.2.1 ∈ P ∧ q.2.2.1 ∈ P ∧ q.2.2.2 ∈ P)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,h.swap_last⟩,hu⟩
    simpa only [t,mem_product] using And.intro hx ⟨ha,hc,hb⟩
  exact ⟨sum_nbij' s s mems mems (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl),
    sum_nbij' t t memt memt (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)⟩

theorem unmarked_side_test (P : Finset Plane) (R t : ℝ) (K : ℕ)
    (f : Plane → Plane → ℝ) (hf : ∀ a b, 0 ≤ f a b) (hf' : ∀ a b, f a b ≤ 1) :
    let L := largeCarriers P R
    let g := siteAssignment P L (retainedCarriers P L t)
    (∑ q ∈ unmarkedSamples P g, baseSideSum f q) ≤
      3*(K*(∑ a ∈ P, ∑ b ∈ P, f a b) + (richUnmarked P R t K).card) := by
  let L := largeCarriers P R
  let g := siteAssignment P L (retainedCarriers P L t)
  let U := unmarkedSamples P g
  let G := goodSamples P
  let low (a b : Plane) := lineOccupancy P (baseAxis (a,b)) ≤ K
  let w (q : SamplePoint) := f q.2.1 q.2.2.1
  let f₀ (q : SamplePoint) := if low q.2.1 q.2.2.1 then w q else 0
  have hsum : ∑ q ∈ G, f₀ q ≤ K*(∑ a ∈ P, ∑ b ∈ P, f a b) := by
    unfold G goodSamples
    rw [sum_filter]
    simp only [sum_product]
    have row (x a b) : (∑ c ∈ P, if GoodTriple P x a b c then f₀ (x,a,b,c) else 0) =
        (completions P x a b:ℝ)*(if low a b then f a b else 0) := by
      rw [← sum_filter]; by_cases h : low a b <;> simp [f₀,w,h,completions]
    simp_rw [row]
    rw [sum_comm]
    conv_lhs => enter [2,a]; rw [sum_comm]
    simp_rw [← sum_mul,← Nat.cast_sum,mul_sum]
    apply sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    by_cases hl : low a b
    · simp only [hl,ite_true]; apply mul_le_mul_of_nonneg_right _ (hf ..)
      exact_mod_cast (base_pair_completions_le_axis P P a b).trans hl
    · simp [hl,mul_nonneg (Nat.cast_nonneg K) (hf a b)]
  have hr : (∑ q ∈ U, if low q.2.1 q.2.2.1 then (0:ℝ) else 1) = (richUnmarked P R t K).card := by
    have flip (q : SamplePoint) : (if low q.2.1 q.2.2.1 then (0:ℝ) else 1) =
        (if ¬ low q.2.1 q.2.2.1 then 1 else 0) := by split <;> simp_all
    have sets : U.filter (fun q => ¬ low q.2.1 q.2.2.1) = richUnmarked P R t K := by
      ext q; simp [U,unmarkedSamples,richUnmarked,L,g,low,and_assoc]
    rw [← sets,← Finset.sum_boole]
    exact sum_congr rfl fun q _ => flip q
  have bound : ∑ q ∈ U, w q ≤ K*(∑ a ∈ P, ∑ b ∈ P, f a b) + (richUnmarked P R t K).card := by
    calc
      _ ≤ ∑ q ∈ U, (f₀ q + if low q.2.1 q.2.2.1 then 0 else 1) := by
        apply sum_le_sum; intro q _
        by_cases hl : low q.2.1 q.2.2.1 <;> simp [f₀,hl,w,hf']
      _ = (∑ q ∈ U, f₀ q) + (richUnmarked P R t K).card := by rw [sum_add_distrib,hr]
      _ ≤ _ := by
        apply add_le_add_left
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intro q _ _; dsimp [f₀,w]; split <;> simp [hf])).trans hsum
  have eq₁ := (unmarked_swap_sum P g (fun q => f q.2.1 q.2.2.2)).2
  have eq₂ := (unmarked_swap_sum P g (fun q => f q.2.2.1 q.2.2.2)).1
  change (∑ q ∈ U, baseSideSum f q) ≤ _
  simp only [baseSideSum,sum_add_distrib]
  dsimp only at eq₁ eq₂
  change (∑ q ∈ U, f q.2.1 q.2.2.1) ≤ _ at bound
  linarith only [bound,eq₁,eq₂]

/-- Each pin–base marginal has unnormalized multiplicity at most two, including
configurations with three or more collinear sites. -/
theorem pin_base_test_le (P : Finset Plane) (i : Fin 3) (f : Plane → Plane → ℝ) (hf : ∀ x a, 0 ≤ f x a) :
    (∑ q ∈ goodSamples P, f q.1 (sampleCoord q i.succ)) ≤ 2*∑ x ∈ P, ∑ a ∈ P, f x a := by
  let G := goodSamples P
  have all : unmarkedSamples P (fun _ => (none : Option Unit)) = G := by
    ext q; simp [unmarkedSamples,unmarkedSample,markedBases,G]
  have f₁ : (∑ q ∈ G, f q.1 q.2.1) ≤ 2*∑ x ∈ P, ∑ a ∈ P, f x a := by
    unfold G goodSamples; rw [sum_filter]; simp only [sum_product,mul_sum]
    apply sum_le_sum fun x _ => sum_le_sum fun a _ => ?_
    have row (b) : (∑ c ∈ P, if GoodTriple P x a b c then f x a else 0) = (completions P x a b:ℝ)*f x a := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
    simp_rw [row,← sum_mul,← Nat.cast_sum,pin_base_multiplicity]
    split <;> simp [hf]
  have h₂ := (unmarked_swap_sum P (fun _ => (none:Option Unit)) (fun q => f q.1 q.2.2.1)).1
  have h₃ := (unmarked_swap_sum P (fun _ => (none:Option Unit)) (fun q => f q.1 q.2.2.2)).2
  dsimp only at h₂ h₃; rw [all] at h₂ h₃
  fin_cases i
  · exact f₁
  · exact h₂.trans_le f₁
  · exact (h₃.trans h₂).trans_le f₁

end
end ErdosPinnedDistances
