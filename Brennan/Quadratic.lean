import Brennan.Statement

/-! A bounded univalent function whose derivative vanishes at a boundary point. -/

noncomputable section

namespace BrennanConjecture.Port

open Set

def quadratic (z : ℂ) : ℂ := z - z ^ 2 / 2

theorem quadratic_hasDerivAt (z : ℂ) : HasDerivAt quadratic (1 - z) z := by
  have h := (hasDerivAt_id z).sub (((hasDerivAt_id z).pow 2).div_const 2)
  convert h using 1 <;> try rfl
  simp only [id_eq]
  ring

theorem quadratic_normalized : IsUnivalentNormalized quadratic := by
  refine ⟨?_, ?_, by simp [quadratic], ?_⟩
  · unfold quadratic
    exact analyticOn_id.sub ((analyticOn_id.pow 2).div analyticOn_const (by norm_num))
  · intro z hz w hw he
    have hfactor : (z - w) * (1 - (z + w) / 2) = 0 := by
      change z - z ^ 2 / 2 = w - w ^ 2 / 2 at he
      linear_combination he
    have hsum : 1 - (z + w) / 2 ≠ 0 := by
      intro hzero
      have heq : z + w = 2 := by linear_combination -2 * hzero
      have hnorm := norm_add_le z w
      rw [heq] at hnorm
      norm_num at hnorm
      have hz' : ‖z‖ < 1 := hz
      have hw' : ‖w‖ < 1 := hw
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hsum)
  · simpa only [sub_zero] using (quadratic_hasDerivAt 0).deriv

theorem quadratic_bounded : Bornology.IsBounded (quadratic '' unitDisk) := by
  refine isBounded_iff_forall_norm_le.2 ⟨2, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' : ‖z‖ < 1 := hz
  calc
    ‖quadratic z‖ ≤ ‖z‖ + ‖z ^ 2 / 2‖ := norm_sub_le _ _
    _ = ‖z‖ + ‖z‖ ^ 2 / 2 := by rw [norm_div, norm_pow]; norm_num
    _ ≤ 2 := by nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz'.le)]

end BrennanConjecture.Port
