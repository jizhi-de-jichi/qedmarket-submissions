module

public import Erdos352.Analysis.Fourier.ShearProjection.Defs
public import Erdos352.Analysis.Fourier.VerticalCutoff
public import Mathlib.Data.Int.Interval

import Erdos352.Analysis.FiniteSum.IntervalSums
import Erdos352.Analysis.Fourier.ShearProjection.Bilinearity
import Erdos352.Analysis.Fourier.VerticalSpectrum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open MeasureTheory Set
open scoped ENNReal

namespace Erdos352

private lemma eq_cutoff_add_sum_sub (cutoff : ℝ → ℝ) (input : ℝ × ℝ → ℂ)
    {lower upper : ℤ} (hle : lower ≤ upper + 1) :
    verticalFrequencyCutoff cutoff ((2 : ℝ) ^ upper) input =
      verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (lower - 1)) input +
        ∑ k ∈ Finset.Icc lower upper,
          (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ k) input -
            verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (k - 1)) input) := by
  have hsum := Finset.sum_Icc_int_sub
    (fun k ↦ verticalFrequencyCutoff cutoff ((2 : ℝ) ^ k) input) hle
  rw [hsum, add_sub_cancel]

theorem lintegral_enorm_shearProjectionDoubleDifference_verticalFrequencyCutoff_restrict_le
    {cutoff : ℝ → ℝ} (hcont : Continuous cutoff)
    (hsupp : Function.support cutoff ⊆ Icc (-2) 2)
    (shift : ℝ) (lines : Set (ℝ × ℝ))
    {left right : ℝ × ℝ → ℂ}
    (hleft1 : MemLp left 1 volume) (hleft2 : MemLp left 2 volume)
    (hright1 : MemLp right 1 volume) (hright2 : MemLp right 2 volume)
    {leftWindow rightWindow : Set ℝ}
    (hleftBounded : Bornology.IsBounded leftWindow)
    (hrightBounded : Bornology.IsBounded rightWindow)
    (hleftSupport : HorizontallySupported left leftWindow)
    (hrightSupport : HorizontallySupported right rightWindow)
    (N : ℕ) :
    (∫⁻ line in lines,
      ‖shearProjectionDoubleDifference shift
        (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (N : ℤ)) left)
        (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (N : ℤ)) right) line‖ₑ) ≤
      (∫⁻ line in lines,
        ‖shearProjectionDoubleDifference shift
          (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (0 : ℤ)) left)
          (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (0 : ℤ)) right) line‖ₑ) +
        ∑ j ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ((∫⁻ line in lines,
              ‖shearProjectionDoubleDifference shift
                (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ j) left -
                  verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (j - 1)) left)
                (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (j / 3)) right) line‖ₑ) +
            (∫⁻ line in lines,
              ‖shearProjectionDoubleDifference shift
                (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (j / 3)) left)
                (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ j) right -
                  verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (j - 1)) right) line‖ₑ) +
            (∑ k ∈ Finset.Icc (j / 3 + 1) j,
              ∫⁻ line in lines,
                ‖shearProjectionDoubleDifference shift
                  (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ j) left -
                    verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (j - 1)) left)
                  (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ k) right -
                    verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (k - 1)) right) line‖ₑ) +
            (∑ k ∈ Finset.Icc (j / 3 + 1) (j - 1),
              ∫⁻ line in lines,
                ‖shearProjectionDoubleDifference shift
                  (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ k) left -
                    verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (k - 1)) left)
                  (verticalFrequencyCutoff cutoff ((2 : ℝ) ^ j) right -
                    verticalFrequencyCutoff cutoff ((2 : ℝ) ^ (j - 1)) right) line‖ₑ)) := by
  let L (index : ℤ) (input : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
    verticalFrequencyCutoff cutoff ((2 : ℝ) ^ index) input
  let B (index : ℤ) (input : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
    L index input - L (index - 1) input
  have hLMemLeft (index : ℤ) : MemLp (L index left) 2 volume :=
    memLp_verticalFrequencyCutoff hcont hsupp (zpow_pos two_pos index) hleft1 hleft2
  have hLMemRight (index : ℤ) : MemLp (L index right) 2 volume :=
    memLp_verticalFrequencyCutoff hcont hsupp (zpow_pos two_pos index) hright1 hright2
  have hBMemLeft (index : ℤ) : MemLp (B index left) 2 volume :=
    (hLMemLeft index).sub (hLMemLeft (index - 1))
  have hBMemRight (index : ℤ) : MemLp (B index right) 2 volume :=
    (hLMemRight index).sub (hLMemRight (index - 1))
  have hLSuppLeft (index : ℤ) : HorizontallySupported (L index left) leftWindow :=
    horizontallySupported_verticalFrequencyCutoff cutoff _ hleftSupport
  have hLSuppRight (index : ℤ) : HorizontallySupported (L index right) rightWindow :=
    horizontallySupported_verticalFrequencyCutoff cutoff _ hrightSupport
  have hBSuppLeft (index : ℤ) : HorizontallySupported (B index left) leftWindow :=
    horizontallySupported_verticalFrequencyCutoff_sub cutoff index hleftSupport
  have hBSuppRight (index : ℤ) : HorizontallySupported (B index right) rightWindow :=
    horizontallySupported_verticalFrequencyCutoff_sub cutoff index hrightSupport
  have houter (n : ℕ) :
      (∫⁻ line in lines, ‖shearProjectionDoubleDifference shift
          (L (n : ℤ) left) (L (n : ℤ) right) line‖ₑ) ≤
        (∫⁻ line in lines, ‖shearProjectionDoubleDifference shift
            (L (0 : ℤ) left) (L (0 : ℤ) right) line‖ₑ) +
          ∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ),
            ((∫⁻ line in lines, ‖shearProjectionDoubleDifference shift
                (B j left) (L j right) line‖ₑ) +
              (∫⁻ line in lines, ‖shearProjectionDoubleDifference shift
                (L (j - 1) left) (B j right) line‖ₑ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hsucc : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      have hsplitLeft : L ((n + 1 : ℕ) : ℤ) left =
          B ((n + 1 : ℕ) : ℤ) left + L (n : ℤ) left := by
        dsimp only [B]
        rw [hsucc, sub_add_cancel]
      have hsplitRight : L ((n + 1 : ℕ) : ℤ) right =
          L (n : ℤ) right + B ((n + 1 : ℕ) : ℤ) right := by
        dsimp only [B]
        rw [hsucc, add_sub_cancel]
      have hstepLeft :=
        lintegral_enorm_shearProjectionDoubleDifference_add_left_restrict_le shift
          (hBMemLeft ((n + 1 : ℕ) : ℤ)) (hLMemLeft (n : ℤ))
          (hLMemRight ((n + 1 : ℕ) : ℤ))
          hleftBounded hrightBounded
          (hBSuppLeft ((n + 1 : ℕ) : ℤ)) (hLSuppLeft (n : ℤ))
          (hLSuppRight ((n + 1 : ℕ) : ℤ)) lines
      rw [← hsplitLeft] at hstepLeft
      have hstepRight :=
        lintegral_enorm_shearProjectionDoubleDifference_add_right_restrict_le shift
          (hLMemLeft (n : ℤ))
          (hLMemRight (n : ℤ)) (hBMemRight ((n + 1 : ℕ) : ℤ))
          hleftBounded hrightBounded
          (hLSuppLeft (n : ℤ))
          (hLSuppRight (n : ℤ)) (hBSuppRight ((n + 1 : ℕ) : ℤ)) lines
      rw [← hsplitRight] at hstepRight
      have hIcc : Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) =
          insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) (n : ℤ)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (1 : ℤ) (n : ℤ) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnot]
      refine hstepLeft.trans ((add_le_add le_rfl hstepRight).trans ?_)
      refine (add_le_add le_rfl (add_le_add ih le_rfl)).trans_eq ?_
      rw [hsucc]
      ac_rfl
  have hterm {j : ℤ} (hj : 1 ≤ j) :
      (∫⁻ line in lines, ‖shearProjectionDoubleDifference shift
          (B j left) (L j right) line‖ₑ) +
        (∫⁻ line in lines, ‖shearProjectionDoubleDifference shift
          (L (j - 1) left) (B j right) line‖ₑ) ≤
        (∫⁻ line in lines, ‖shearProjectionDoubleDifference shift
            (B j left) (L (j / 3) right) line‖ₑ) +
          (∫⁻ line in lines, ‖shearProjectionDoubleDifference shift
            (L (j / 3) left) (B j right) line‖ₑ) +
          (∑ k ∈ Finset.Icc (j / 3 + 1) j,
            ∫⁻ line in lines, ‖shearProjectionDoubleDifference shift
              (B j left) (B k right) line‖ₑ) +
          (∑ k ∈ Finset.Icc (j / 3 + 1) (j - 1),
            ∫⁻ line in lines, ‖shearProjectionDoubleDifference shift
              (B k left) (B j right) line‖ₑ) := by
    have hsub : (j / 3 + 1 : ℤ) - 1 = j / 3 := by omega
    have hteleRight : L j right =
        L (j / 3) right + ∑ k ∈ Finset.Icc (j / 3 + 1) j, B k right := by
      simpa only [L, B, hsub] using
        eq_cutoff_add_sum_sub cutoff right (by omega : j / 3 + 1 ≤ j + 1)
    have haddRight :=
      lintegral_enorm_shearProjectionDoubleDifference_add_right_restrict_le shift
        (hBMemLeft j) (hLMemRight (j / 3))
        (memLp_finsetSum' (Finset.Icc (j / 3 + 1) j) fun k _ ↦ hBMemRight k)
        hleftBounded hrightBounded (hBSuppLeft j) (hLSuppRight (j / 3))
        (HorizontallySupported.finsetSum (Finset.Icc (j / 3 + 1) j) fun k _ ↦ hBSuppRight k)
        lines
    rw [← hteleRight] at haddRight
    have hsumRight :=
      lintegral_enorm_shearProjectionDoubleDifference_sum_right_restrict_le shift
        (Finset.Icc (j / 3 + 1) j) (hBMemLeft j) (fun k _ ↦ hBMemRight k)
        hleftBounded hrightBounded (hBSuppLeft j) (fun k _ ↦ hBSuppRight k) lines
    have hfirst := haddRight.trans (add_le_add le_rfl hsumRight)
    have hteleLeft : L (j - 1) left =
        L (j / 3) left + ∑ k ∈ Finset.Icc (j / 3 + 1) (j - 1), B k left := by
      simpa only [L, B, hsub] using
        eq_cutoff_add_sum_sub cutoff left (by omega : j / 3 + 1 ≤ (j - 1) + 1)
    have haddLeft :=
      lintegral_enorm_shearProjectionDoubleDifference_add_left_restrict_le shift
        (hLMemLeft (j / 3))
        (memLp_finsetSum' (Finset.Icc (j / 3 + 1) (j - 1)) fun k _ ↦ hBMemLeft k)
        (hBMemRight j) hleftBounded hrightBounded (hLSuppLeft (j / 3))
        (HorizontallySupported.finsetSum (Finset.Icc (j / 3 + 1) (j - 1)) fun k _ ↦ hBSuppLeft k)
        (hBSuppRight j) lines
    rw [← hteleLeft] at haddLeft
    have hsumLeft :=
      lintegral_enorm_shearProjectionDoubleDifference_sum_left_restrict_le shift
        (Finset.Icc (j / 3 + 1) (j - 1)) (fun k _ ↦ hBMemLeft k) (hBMemRight j)
        hleftBounded hrightBounded (fun k _ ↦ hBSuppLeft k) (hBSuppRight j) lines
    have hsecond := haddLeft.trans (add_le_add le_rfl hsumLeft)
    refine (add_le_add hfirst hsecond).trans_eq ?_
    ac_rfl
  refine (houter N).trans (add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦ ?_))
  exact hterm (Finset.mem_Icc.mp hj).1

end Erdos352
