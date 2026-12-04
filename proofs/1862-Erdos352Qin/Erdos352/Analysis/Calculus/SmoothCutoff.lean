module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

public section

open Function Set
open scoped ContDiff

namespace Erdos352

theorem exists_contDiff_support_eq_eq_one_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ∞} {s t : Set E}
    (hs : IsOpen s) (ht : IsClosed t) (hst : t ⊆ s) :
    ∃ f : E → ℝ, ContDiff ℝ n f ∧ range f ⊆ Icc 0 1 ∧ support f = s ∧
      ∀ x, x ∈ t ↔ f x = 1 := by
  obtain ⟨f, hfSupport, hfSmooth, hfRange⟩ := hs.exists_contDiff_support_eq (n := n)
  obtain ⟨g, hgSupport, hgSmooth, hgRange⟩ := ht.isOpen_compl.exists_contDiff_support_eq (n := n)
  have hfNonneg (x : E) : 0 ≤ f x := (hfRange (mem_range_self x)).1
  have hgNonneg (x : E) : 0 ≤ g x := (hgRange (mem_range_self x)).1
  have hsum (x : E) : 0 < f x + g x := by
    by_cases hx : x ∈ t
    · have hfx : f x ≠ 0 := by
        change x ∈ support f
        rw [hfSupport]
        exact hst hx
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hfNonneg x) (Ne.symm hfx)) (hgNonneg x)
    · have hgx : g x ≠ 0 := by
        change x ∈ support g
        rw [hgSupport]
        exact hx
      exact add_pos_of_nonneg_of_pos (hfNonneg x) (lt_of_le_of_ne (hgNonneg x) (Ne.symm hgx))
  refine ⟨fun x ↦ f x / (f x + g x), hfSmooth.div (hfSmooth.add hgSmooth) (fun x ↦ (hsum x).ne'),
    ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨div_nonneg (hfNonneg x) (hsum x).le,
      (div_le_one (hsum x)).2 (le_add_of_nonneg_right (hgNonneg x))⟩
  · rw [← hfSupport]
    ext x
    simp [mem_support, (hsum x).ne']
  · intro x
    rw [div_eq_iff (hsum x).ne']
    rw [one_mul]
    constructor
    · intro hx
      have hg0 : g x = 0 := by
        by_contra hgx
        change x ∈ support g at hgx
        rw [hgSupport] at hgx
        exact hgx hx
      simp [hg0]
    · intro heq
      have hsumEq : f x + g x = f x + 0 := by simpa only [add_zero] using heq.symm
      have hg0 : g x = 0 := add_left_cancel hsumEq
      by_contra hx
      have hgx : x ∈ support g := by rwa [hgSupport]
      exact hgx hg0

end Erdos352
