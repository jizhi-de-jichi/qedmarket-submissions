module

public import Erdos352.Analysis.Fourier.ShearProjection.Defs
public import Erdos352.Analysis.Fourier.VerticalSpectrum
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Erdos352.Analysis.Fourier.ShearProjection.Congruence
import Erdos352.Analysis.Fourier.ShearProjection.LocalIntegrability
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

public section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace Erdos352

theorem exists_closedIcc_subset_pair {leftWindow rightWindow : Set ℝ}
    (hleft : Bornology.IsBounded leftWindow) (hright : Bornology.IsBounded rightWindow) :
    ∃ radius : ℝ, 0 ≤ radius ∧ leftWindow ⊆ Icc (-radius) radius ∧
      rightWindow ⊆ Icc (-radius) radius := by
  obtain ⟨radius, hradius, hsub⟩ := (hleft.union hright).subset_closedBall_lt 0 (0 : ℝ)
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hsub
  exact ⟨radius, hradius.le, subset_union_left.trans hsub, subset_union_right.trans hsub⟩

private lemma exists_horizontallySupported_rep {input : ℝ × ℝ → ℂ}
    {window enclosure : Set ℝ} (hsubset : window ⊆ enclosure)
    (hinput : MemLp input 2 volume) (hsupport : HorizontallySupported input window) :
    ∃ rep : ℝ × ℝ → ℂ, MemLp rep 2 volume ∧
      Function.support rep ⊆ Prod.fst ⁻¹' enclosure ∧ input =ᵐ[volume] rep :=
  have hae : input =ᵐ[volume] (Prod.fst ⁻¹' enclosure).indicator input :=
    (hsupport.mono hsubset).ae_eq_indicator
  ⟨_, hinput.ae_eq hae, Set.support_indicator_subset, hae⟩

private lemma horizontallySupported_neg {input : ℝ × ℝ → ℂ} {window : Set ℝ}
    (hsupport : HorizontallySupported input window) :
    HorizontallySupported (-input) window := by
  filter_upwards [hsupport] with point hpoint houtside
  simp only [Pi.neg_apply, hpoint houtside, neg_zero]

@[simp]
theorem shearProjectionDoubleDifference_zero_left (shift : ℝ) (right : ℝ × ℝ → ℂ) :
    shearProjectionDoubleDifference shift 0 right = 0 := by
  ext line
  simp only [shearProjectionDoubleDifference, Pi.zero_apply, sub_self, mul_zero, zero_mul,
    integral_zero]

@[simp]
theorem shearProjectionDoubleDifference_zero_right (shift : ℝ) (left : ℝ × ℝ → ℂ) :
    shearProjectionDoubleDifference shift left 0 = 0 := by
  ext line
  simp only [shearProjectionDoubleDifference, Pi.zero_apply, sub_self, mul_zero, integral_zero]

theorem shearProjectionDoubleDifference_neg_left (shift : ℝ) (left right : ℝ × ℝ → ℂ) :
    shearProjectionDoubleDifference shift (-left) right =
      -shearProjectionDoubleDifference shift left right := by
  ext line
  simp only [shearProjectionDoubleDifference, Pi.neg_apply]
  rw [← integral_neg]
  refine congrArg (integral volume) ?_
  ext coords
  ring

theorem shearProjectionDoubleDifference_neg_right (shift : ℝ) (left right : ℝ × ℝ → ℂ) :
    shearProjectionDoubleDifference shift left (-right) =
      -shearProjectionDoubleDifference shift left right := by
  ext line
  simp only [shearProjectionDoubleDifference, Pi.neg_apply]
  rw [← integral_neg]
  refine congrArg (integral volume) ?_
  ext coords
  ring

theorem shearProjectionDoubleDifference_sub_left_ae_of_horizontallySupported
    (shift : ℝ) {left₁ left₂ right : ℝ × ℝ → ℂ}
    (hleft₁ : MemLp left₁ 2 volume) (hleft₂ : MemLp left₂ 2 volume)
    (hright : MemLp right 2 volume)
    {leftWindow rightWindow : Set ℝ}
    (hleftBounded : Bornology.IsBounded leftWindow)
    (hrightBounded : Bornology.IsBounded rightWindow)
    (hleft₁Support : HorizontallySupported left₁ leftWindow)
    (hleft₂Support : HorizontallySupported left₂ leftWindow)
    (hrightSupport : HorizontallySupported right rightWindow) :
    shearProjectionDoubleDifference shift (left₁ - left₂) right =ᵐ[volume]
      shearProjectionDoubleDifference shift left₁ right -
        shearProjectionDoubleDifference shift left₂ right := by
  obtain ⟨radius, _, hleftSub, hrightSub⟩ :=
    exists_closedIcc_subset_pair hleftBounded hrightBounded
  let interval : Set ℝ := Icc (-radius) radius
  have hintervalMeas : MeasurableSet interval := measurableSet_Icc
  have hintervalFin : volume interval ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hgapBound : ∀ x ∈ interval, ∀ z ∈ interval, |z - x| ≤ 2 * radius := by
    intro x hx z hz
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hz.1, hz.2]
  obtain ⟨rep₁, hrep₁Mem, hrep₁Supp, hrep₁Ae⟩ :=
    exists_horizontallySupported_rep hleftSub hleft₁ hleft₁Support
  obtain ⟨rep₂, hrep₂Mem, hrep₂Supp, hrep₂Ae⟩ :=
    exists_horizontallySupported_rep hleftSub hleft₂ hleft₂Support
  obtain ⟨repR, hrepRMem, hrepRSupp, hrepRAe⟩ :=
    exists_horizontallySupported_rep hrightSub hright hrightSupport
  have hsub := shearProjectionDoubleDifference_sub_left_ae hrep₁Mem hrep₂Mem hrepRMem
    hintervalMeas hintervalMeas hintervalFin hintervalFin hrep₁Supp hrep₂Supp hrepRSupp
    hgapBound shift
  have hcongrSub := shearProjectionDoubleDifference_congr_ae shift (hrep₁Ae.sub hrep₂Ae) hrepRAe
  have hcongr₁ := shearProjectionDoubleDifference_congr_ae shift hrep₁Ae hrepRAe
  have hcongr₂ := shearProjectionDoubleDifference_congr_ae shift hrep₂Ae hrepRAe
  filter_upwards [hsub, hcongrSub, hcongr₁, hcongr₂] with line hs hcs hc1 hc2
  rw [hcs, hs, Pi.sub_apply, Pi.sub_apply, hc1, hc2]

theorem shearProjectionDoubleDifference_sub_right_ae_of_horizontallySupported
    (shift : ℝ) {left right₁ right₂ : ℝ × ℝ → ℂ}
    (hleft : MemLp left 2 volume)
    (hright₁ : MemLp right₁ 2 volume) (hright₂ : MemLp right₂ 2 volume)
    {leftWindow rightWindow : Set ℝ}
    (hleftBounded : Bornology.IsBounded leftWindow)
    (hrightBounded : Bornology.IsBounded rightWindow)
    (hleftSupport : HorizontallySupported left leftWindow)
    (hright₁Support : HorizontallySupported right₁ rightWindow)
    (hright₂Support : HorizontallySupported right₂ rightWindow) :
    shearProjectionDoubleDifference shift left (right₁ - right₂) =ᵐ[volume]
      shearProjectionDoubleDifference shift left right₁ -
        shearProjectionDoubleDifference shift left right₂ := by
  obtain ⟨radius, _, hleftSub, hrightSub⟩ :=
    exists_closedIcc_subset_pair hleftBounded hrightBounded
  let interval : Set ℝ := Icc (-radius) radius
  have hintervalMeas : MeasurableSet interval := measurableSet_Icc
  have hintervalFin : volume interval ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hgapBound : ∀ x ∈ interval, ∀ z ∈ interval, |z - x| ≤ 2 * radius := by
    intro x hx z hz
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hz.1, hz.2]
  obtain ⟨repL, hrepLMem, hrepLSupp, hrepLAe⟩ :=
    exists_horizontallySupported_rep hleftSub hleft hleftSupport
  obtain ⟨rep₁, hrep₁Mem, hrep₁Supp, hrep₁Ae⟩ :=
    exists_horizontallySupported_rep hrightSub hright₁ hright₁Support
  obtain ⟨rep₂, hrep₂Mem, hrep₂Supp, hrep₂Ae⟩ :=
    exists_horizontallySupported_rep hrightSub hright₂ hright₂Support
  have hsub := shearProjectionDoubleDifference_sub_right_ae hrepLMem hrep₁Mem hrep₂Mem
    hintervalMeas hintervalMeas hintervalFin hintervalFin hrepLSupp hrep₁Supp hrep₂Supp
    hgapBound shift
  have hcongrSub := shearProjectionDoubleDifference_congr_ae shift hrepLAe (hrep₁Ae.sub hrep₂Ae)
  have hcongr₁ := shearProjectionDoubleDifference_congr_ae shift hrepLAe hrep₁Ae
  have hcongr₂ := shearProjectionDoubleDifference_congr_ae shift hrepLAe hrep₂Ae
  filter_upwards [hsub, hcongrSub, hcongr₁, hcongr₂] with line hs hcs hc1 hc2
  rw [hcs, hs, Pi.sub_apply, Pi.sub_apply, hc1, hc2]

theorem shearProjectionDoubleDifference_add_left_ae
    (shift : ℝ) {left₁ left₂ right : ℝ × ℝ → ℂ}
    (hleft₁ : MemLp left₁ 2 volume) (hleft₂ : MemLp left₂ 2 volume)
    (hright : MemLp right 2 volume)
    {leftWindow rightWindow : Set ℝ}
    (hleftBounded : Bornology.IsBounded leftWindow)
    (hrightBounded : Bornology.IsBounded rightWindow)
    (hleft₁Support : HorizontallySupported left₁ leftWindow)
    (hleft₂Support : HorizontallySupported left₂ leftWindow)
    (hrightSupport : HorizontallySupported right rightWindow) :
    shearProjectionDoubleDifference shift (left₁ + left₂) right =ᵐ[volume]
      shearProjectionDoubleDifference shift left₁ right +
        shearProjectionDoubleDifference shift left₂ right := by
  have hsub := shearProjectionDoubleDifference_sub_left_ae_of_horizontallySupported
    shift hleft₁ hleft₂.neg hright hleftBounded hrightBounded
    hleft₁Support (horizontallySupported_neg hleft₂Support) hrightSupport
  simpa only [sub_neg_eq_add, shearProjectionDoubleDifference_neg_left] using hsub

theorem shearProjectionDoubleDifference_add_right_ae
    (shift : ℝ) {left right₁ right₂ : ℝ × ℝ → ℂ}
    (hleft : MemLp left 2 volume)
    (hright₁ : MemLp right₁ 2 volume) (hright₂ : MemLp right₂ 2 volume)
    {leftWindow rightWindow : Set ℝ}
    (hleftBounded : Bornology.IsBounded leftWindow)
    (hrightBounded : Bornology.IsBounded rightWindow)
    (hleftSupport : HorizontallySupported left leftWindow)
    (hright₁Support : HorizontallySupported right₁ rightWindow)
    (hright₂Support : HorizontallySupported right₂ rightWindow) :
    shearProjectionDoubleDifference shift left (right₁ + right₂) =ᵐ[volume]
      shearProjectionDoubleDifference shift left right₁ +
        shearProjectionDoubleDifference shift left right₂ := by
  have hsub := shearProjectionDoubleDifference_sub_right_ae_of_horizontallySupported
    shift hleft hright₁ hright₂.neg hleftBounded hrightBounded
    hleftSupport hright₁Support (horizontallySupported_neg hright₂Support)
  simpa only [sub_neg_eq_add, shearProjectionDoubleDifference_neg_right] using hsub

theorem shearProjectionDoubleDifference_sum_left_ae
    (shift : ℝ) {ι : Type*} (indices : Finset ι)
    {left : ι → ℝ × ℝ → ℂ} {right : ℝ × ℝ → ℂ}
    (hleft : ∀ i ∈ indices, MemLp (left i) 2 volume)
    (hright : MemLp right 2 volume)
    {leftWindow rightWindow : Set ℝ}
    (hleftBounded : Bornology.IsBounded leftWindow)
    (hrightBounded : Bornology.IsBounded rightWindow)
    (hleftSupport : ∀ i ∈ indices, HorizontallySupported (left i) leftWindow)
    (hrightSupport : HorizontallySupported right rightWindow) :
    shearProjectionDoubleDifference shift (∑ i ∈ indices, left i) right =ᵐ[volume]
      ∑ i ∈ indices, shearProjectionDoubleDifference shift (left i) right := by
  induction indices using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty, shearProjectionDoubleDifference_zero_left]
    exact EventuallyEq.rfl
  | cons head tail hmem ih =>
    have htail : ∀ i ∈ tail, MemLp (left i) 2 volume :=
      fun i hi ↦ hleft i (Finset.mem_cons_of_mem hi)
    have htailSupp : ∀ i ∈ tail, HorizontallySupported (left i) leftWindow :=
      fun i hi ↦ hleftSupport i (Finset.mem_cons_of_mem hi)
    have hadd := shearProjectionDoubleDifference_add_left_ae shift
      (hleft head (Finset.mem_cons_self head tail))
      (memLp_finsetSum' tail htail) hright hleftBounded hrightBounded
      (hleftSupport head (Finset.mem_cons_self head tail))
      (HorizontallySupported.finsetSum tail htailSupp) hrightSupport
    simp only [Finset.sum_cons]
    exact hadd.trans (EventuallyEq.rfl.fun_add (ih htail htailSupp))

theorem shearProjectionDoubleDifference_sum_right_ae
    (shift : ℝ) {κ : Type*} (indices : Finset κ)
    {left : ℝ × ℝ → ℂ} {right : κ → ℝ × ℝ → ℂ}
    (hleft : MemLp left 2 volume)
    (hright : ∀ j ∈ indices, MemLp (right j) 2 volume)
    {leftWindow rightWindow : Set ℝ}
    (hleftBounded : Bornology.IsBounded leftWindow)
    (hrightBounded : Bornology.IsBounded rightWindow)
    (hleftSupport : HorizontallySupported left leftWindow)
    (hrightSupport : ∀ j ∈ indices, HorizontallySupported (right j) rightWindow) :
    shearProjectionDoubleDifference shift left (∑ j ∈ indices, right j) =ᵐ[volume]
      ∑ j ∈ indices, shearProjectionDoubleDifference shift left (right j) := by
  induction indices using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty, shearProjectionDoubleDifference_zero_right]
    exact EventuallyEq.rfl
  | cons head tail hmem ih =>
    have htail : ∀ j ∈ tail, MemLp (right j) 2 volume :=
      fun j hj ↦ hright j (Finset.mem_cons_of_mem hj)
    have htailSupp : ∀ j ∈ tail, HorizontallySupported (right j) rightWindow :=
      fun j hj ↦ hrightSupport j (Finset.mem_cons_of_mem hj)
    have hadd := shearProjectionDoubleDifference_add_right_ae shift hleft
      (hright head (Finset.mem_cons_self head tail))
      (memLp_finsetSum' tail htail) hleftBounded hrightBounded
      hleftSupport (hrightSupport head (Finset.mem_cons_self head tail))
      (HorizontallySupported.finsetSum tail htailSupp)
    simp only [Finset.sum_cons]
    exact hadd.trans (EventuallyEq.rfl.fun_add (ih htail htailSupp))

theorem shearProjectionDoubleDifference_sum_sum_ae
    (shift : ℝ) {ι κ : Type*} (leftIndices : Finset ι) (rightIndices : Finset κ)
    {left : ι → ℝ × ℝ → ℂ} {right : κ → ℝ × ℝ → ℂ}
    (hleft : ∀ i ∈ leftIndices, MemLp (left i) 2 volume)
    (hright : ∀ j ∈ rightIndices, MemLp (right j) 2 volume)
    {leftWindow rightWindow : Set ℝ}
    (hleftBounded : Bornology.IsBounded leftWindow)
    (hrightBounded : Bornology.IsBounded rightWindow)
    (hleftSupport : ∀ i ∈ leftIndices, HorizontallySupported (left i) leftWindow)
    (hrightSupport : ∀ j ∈ rightIndices, HorizontallySupported (right j) rightWindow) :
    shearProjectionDoubleDifference shift
        (∑ i ∈ leftIndices, left i) (∑ j ∈ rightIndices, right j) =ᵐ[volume]
      ∑ i ∈ leftIndices, ∑ j ∈ rightIndices,
        shearProjectionDoubleDifference shift (left i) (right j) := by
  have hleftStep := shearProjectionDoubleDifference_sum_left_ae shift leftIndices
    hleft (memLp_finsetSum' rightIndices hright) hleftBounded hrightBounded
    hleftSupport (HorizontallySupported.finsetSum rightIndices hrightSupport)
  have hrightEach : ∀ᵐ line : ℝ × ℝ ∂volume, ∀ i ∈ leftIndices,
      shearProjectionDoubleDifference shift (left i) (∑ j ∈ rightIndices, right j) line =
        (∑ j ∈ rightIndices, shearProjectionDoubleDifference shift (left i) (right j)) line :=
    (ae_ball_iff leftIndices.finite_toSet.countable).mpr fun i hi ↦
      shearProjectionDoubleDifference_sum_right_ae shift rightIndices
        (hleft i hi) hright hleftBounded hrightBounded
        (hleftSupport i hi) hrightSupport
  filter_upwards [hleftStep, hrightEach] with line hl hr
  rw [hl]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ by simpa only [Finset.sum_apply] using hr i hi

private lemma lintegral_enorm_finsetSum_restrict_le {ι : Type*} (indices : Finset ι)
    {terms : ι → ℝ × ℝ → ℂ} (hterm : ∀ i ∈ indices, AEStronglyMeasurable (terms i) volume)
    (lines : Set (ℝ × ℝ)) :
    (∫⁻ line in lines, ‖(∑ i ∈ indices, terms i) line‖ₑ) ≤
      ∑ i ∈ indices, ∫⁻ line in lines, ‖terms i line‖ₑ := by
  calc
    (∫⁻ line in lines, ‖(∑ i ∈ indices, terms i) line‖ₑ)
      ≤ ∫⁻ line in lines, ∑ i ∈ indices, ‖terms i line‖ₑ := by
        refine lintegral_mono fun line ↦ ?_
        rw [Finset.sum_apply]
        exact enorm_sum_le indices fun i ↦ terms i line
    _ = ∑ i ∈ indices, ∫⁻ line in lines, ‖terms i line‖ₑ :=
        lintegral_finsetSum' indices fun i hi ↦ (hterm i hi).enorm.restrict

theorem lintegral_enorm_shearProjectionDoubleDifference_add_left_restrict_le
    (shift : ℝ) {left₁ left₂ right : ℝ × ℝ → ℂ}
    (hleft₁ : MemLp left₁ 2 volume) (hleft₂ : MemLp left₂ 2 volume)
    (hright : MemLp right 2 volume)
    {leftWindow rightWindow : Set ℝ}
    (hleftBounded : Bornology.IsBounded leftWindow)
    (hrightBounded : Bornology.IsBounded rightWindow)
    (hleft₁Support : HorizontallySupported left₁ leftWindow)
    (hleft₂Support : HorizontallySupported left₂ leftWindow)
    (hrightSupport : HorizontallySupported right rightWindow)
    (lines : Set (ℝ × ℝ)) :
    (∫⁻ line in lines,
      ‖shearProjectionDoubleDifference shift (left₁ + left₂) right line‖ₑ) ≤
      (∫⁻ line in lines, ‖shearProjectionDoubleDifference shift left₁ right line‖ₑ) +
        ∫⁻ line in lines, ‖shearProjectionDoubleDifference shift left₂ right line‖ₑ := by
  have hae := ae_restrict_of_ae (μ := (volume : Measure (ℝ × ℝ))) (s := lines)
    (shearProjectionDoubleDifference_add_left_ae shift hleft₁ hleft₂ hright
      hleftBounded hrightBounded hleft₁Support hleft₂Support hrightSupport)
  have hm₁ : AEMeasurable (fun line ↦ ‖shearProjectionDoubleDifference shift left₁ right line‖ₑ)
      ((volume : Measure (ℝ × ℝ)).restrict lines) :=
    (aestronglyMeasurable_shearProjectionDoubleDifference shift
      hleft₁.aestronglyMeasurable hright.aestronglyMeasurable).enorm.restrict
  calc
    (∫⁻ line in lines, ‖shearProjectionDoubleDifference shift (left₁ + left₂) right line‖ₑ)
      = ∫⁻ line in lines, ‖shearProjectionDoubleDifference shift left₁ right line +
          shearProjectionDoubleDifference shift left₂ right line‖ₑ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with line hline
        rw [hline, Pi.add_apply]
    _ ≤ ∫⁻ line in lines, (‖shearProjectionDoubleDifference shift left₁ right line‖ₑ +
          ‖shearProjectionDoubleDifference shift left₂ right line‖ₑ) :=
        lintegral_mono fun _ ↦ enorm_add_le _ _
    _ = (∫⁻ line in lines, ‖shearProjectionDoubleDifference shift left₁ right line‖ₑ) +
          ∫⁻ line in lines, ‖shearProjectionDoubleDifference shift left₂ right line‖ₑ :=
        lintegral_add_left' hm₁ _

theorem lintegral_enorm_shearProjectionDoubleDifference_add_right_restrict_le
    (shift : ℝ) {left right₁ right₂ : ℝ × ℝ → ℂ}
    (hleft : MemLp left 2 volume)
    (hright₁ : MemLp right₁ 2 volume) (hright₂ : MemLp right₂ 2 volume)
    {leftWindow rightWindow : Set ℝ}
    (hleftBounded : Bornology.IsBounded leftWindow)
    (hrightBounded : Bornology.IsBounded rightWindow)
    (hleftSupport : HorizontallySupported left leftWindow)
    (hright₁Support : HorizontallySupported right₁ rightWindow)
    (hright₂Support : HorizontallySupported right₂ rightWindow)
    (lines : Set (ℝ × ℝ)) :
    (∫⁻ line in lines,
      ‖shearProjectionDoubleDifference shift left (right₁ + right₂) line‖ₑ) ≤
      (∫⁻ line in lines, ‖shearProjectionDoubleDifference shift left right₁ line‖ₑ) +
        ∫⁻ line in lines, ‖shearProjectionDoubleDifference shift left right₂ line‖ₑ := by
  have hae := ae_restrict_of_ae (μ := (volume : Measure (ℝ × ℝ))) (s := lines)
    (shearProjectionDoubleDifference_add_right_ae shift hleft hright₁ hright₂
      hleftBounded hrightBounded hleftSupport hright₁Support hright₂Support)
  have hm₁ : AEMeasurable (fun line ↦ ‖shearProjectionDoubleDifference shift left right₁ line‖ₑ)
      ((volume : Measure (ℝ × ℝ)).restrict lines) :=
    (aestronglyMeasurable_shearProjectionDoubleDifference shift
      hleft.aestronglyMeasurable hright₁.aestronglyMeasurable).enorm.restrict
  calc
    (∫⁻ line in lines, ‖shearProjectionDoubleDifference shift left (right₁ + right₂) line‖ₑ)
      = ∫⁻ line in lines, ‖shearProjectionDoubleDifference shift left right₁ line +
          shearProjectionDoubleDifference shift left right₂ line‖ₑ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with line hline
        rw [hline, Pi.add_apply]
    _ ≤ ∫⁻ line in lines, (‖shearProjectionDoubleDifference shift left right₁ line‖ₑ +
          ‖shearProjectionDoubleDifference shift left right₂ line‖ₑ) :=
        lintegral_mono fun _ ↦ enorm_add_le _ _
    _ = (∫⁻ line in lines, ‖shearProjectionDoubleDifference shift left right₁ line‖ₑ) +
          ∫⁻ line in lines, ‖shearProjectionDoubleDifference shift left right₂ line‖ₑ :=
        lintegral_add_left' hm₁ _

theorem lintegral_enorm_shearProjectionDoubleDifference_sum_left_restrict_le
    (shift : ℝ) {ι : Type*} (indices : Finset ι)
    {left : ι → ℝ × ℝ → ℂ} {right : ℝ × ℝ → ℂ}
    (hleft : ∀ i ∈ indices, MemLp (left i) 2 volume)
    (hright : MemLp right 2 volume)
    {leftWindow rightWindow : Set ℝ}
    (hleftBounded : Bornology.IsBounded leftWindow)
    (hrightBounded : Bornology.IsBounded rightWindow)
    (hleftSupport : ∀ i ∈ indices, HorizontallySupported (left i) leftWindow)
    (hrightSupport : HorizontallySupported right rightWindow)
    (lines : Set (ℝ × ℝ)) :
    (∫⁻ line in lines,
      ‖shearProjectionDoubleDifference shift (∑ i ∈ indices, left i) right line‖ₑ) ≤
      ∑ i ∈ indices, ∫⁻ line in lines,
        ‖shearProjectionDoubleDifference shift (left i) right line‖ₑ := by
  have hae := ae_restrict_of_ae (μ := (volume : Measure (ℝ × ℝ))) (s := lines)
    (shearProjectionDoubleDifference_sum_left_ae shift indices hleft hright
      hleftBounded hrightBounded hleftSupport hrightSupport)
  calc
    (∫⁻ line in lines,
        ‖shearProjectionDoubleDifference shift (∑ i ∈ indices, left i) right line‖ₑ)
      = ∫⁻ line in lines,
          ‖(∑ i ∈ indices, shearProjectionDoubleDifference shift (left i) right) line‖ₑ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with line hline
        rw [hline]
    _ ≤ ∑ i ∈ indices, ∫⁻ line in lines,
          ‖shearProjectionDoubleDifference shift (left i) right line‖ₑ :=
        lintegral_enorm_finsetSum_restrict_le indices
          (fun i hi ↦ aestronglyMeasurable_shearProjectionDoubleDifference shift
            (hleft i hi).aestronglyMeasurable hright.aestronglyMeasurable) lines

theorem lintegral_enorm_shearProjectionDoubleDifference_sum_right_restrict_le
    (shift : ℝ) {κ : Type*} (indices : Finset κ)
    {left : ℝ × ℝ → ℂ} {right : κ → ℝ × ℝ → ℂ}
    (hleft : MemLp left 2 volume)
    (hright : ∀ j ∈ indices, MemLp (right j) 2 volume)
    {leftWindow rightWindow : Set ℝ}
    (hleftBounded : Bornology.IsBounded leftWindow)
    (hrightBounded : Bornology.IsBounded rightWindow)
    (hleftSupport : HorizontallySupported left leftWindow)
    (hrightSupport : ∀ j ∈ indices, HorizontallySupported (right j) rightWindow)
    (lines : Set (ℝ × ℝ)) :
    (∫⁻ line in lines,
      ‖shearProjectionDoubleDifference shift left (∑ j ∈ indices, right j) line‖ₑ) ≤
      ∑ j ∈ indices, ∫⁻ line in lines,
        ‖shearProjectionDoubleDifference shift left (right j) line‖ₑ := by
  have hae := ae_restrict_of_ae (μ := (volume : Measure (ℝ × ℝ))) (s := lines)
    (shearProjectionDoubleDifference_sum_right_ae shift indices hleft hright
      hleftBounded hrightBounded hleftSupport hrightSupport)
  calc
    (∫⁻ line in lines,
        ‖shearProjectionDoubleDifference shift left (∑ j ∈ indices, right j) line‖ₑ)
      = ∫⁻ line in lines,
          ‖(∑ j ∈ indices, shearProjectionDoubleDifference shift left (right j)) line‖ₑ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with line hline
        rw [hline]
    _ ≤ ∑ j ∈ indices, ∫⁻ line in lines,
          ‖shearProjectionDoubleDifference shift left (right j) line‖ₑ :=
        lintegral_enorm_finsetSum_restrict_le indices
          (fun j hj ↦ aestronglyMeasurable_shearProjectionDoubleDifference shift
            hleft.aestronglyMeasurable (hright j hj).aestronglyMeasurable) lines

theorem lintegral_enorm_shearProjectionDoubleDifference_sum_sum_restrict_le
    (shift : ℝ) {ι κ : Type*} (leftIndices : Finset ι) (rightIndices : Finset κ)
    {left : ι → ℝ × ℝ → ℂ} {right : κ → ℝ × ℝ → ℂ}
    (hleft : ∀ i ∈ leftIndices, MemLp (left i) 2 volume)
    (hright : ∀ j ∈ rightIndices, MemLp (right j) 2 volume)
    {leftWindow rightWindow : Set ℝ}
    (hleftBounded : Bornology.IsBounded leftWindow)
    (hrightBounded : Bornology.IsBounded rightWindow)
    (hleftSupport : ∀ i ∈ leftIndices, HorizontallySupported (left i) leftWindow)
    (hrightSupport : ∀ j ∈ rightIndices, HorizontallySupported (right j) rightWindow)
    (lines : Set (ℝ × ℝ)) :
    (∫⁻ line in lines,
      ‖shearProjectionDoubleDifference shift
        (∑ i ∈ leftIndices, left i) (∑ j ∈ rightIndices, right j) line‖ₑ) ≤
      ∑ i ∈ leftIndices, ∑ j ∈ rightIndices,
        ∫⁻ line in lines, ‖shearProjectionDoubleDifference shift (left i) (right j) line‖ₑ := by
  have hae := ae_restrict_of_ae (μ := (volume : Measure (ℝ × ℝ))) (s := lines)
    (shearProjectionDoubleDifference_sum_sum_ae shift leftIndices rightIndices hleft hright
      hleftBounded hrightBounded hleftSupport hrightSupport)
  have hinnerMeas (i : ι) (hi : i ∈ leftIndices) :
      AEStronglyMeasurable
        (∑ j ∈ rightIndices, shearProjectionDoubleDifference shift (left i) (right j)) volume := by
    have hfun :
        (∑ j ∈ rightIndices, shearProjectionDoubleDifference shift (left i) (right j)) =
          fun a ↦ ∑ j ∈ rightIndices,
            shearProjectionDoubleDifference shift (left i) (right j) a := by
      ext a
      simp only [Finset.sum_apply]
    rw [hfun]
    exact Finset.aestronglyMeasurable_fun_sum rightIndices fun j hj ↦
      aestronglyMeasurable_shearProjectionDoubleDifference shift
        (hleft i hi).aestronglyMeasurable (hright j hj).aestronglyMeasurable
  calc
    (∫⁻ line in lines,
        ‖shearProjectionDoubleDifference shift
          (∑ i ∈ leftIndices, left i) (∑ j ∈ rightIndices, right j) line‖ₑ)
      = ∫⁻ line in lines,
          ‖(∑ i ∈ leftIndices, ∑ j ∈ rightIndices,
            shearProjectionDoubleDifference shift (left i) (right j)) line‖ₑ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with line hline
        rw [hline]
    _ ≤ ∑ i ∈ leftIndices, ∫⁻ line in lines,
          ‖(∑ j ∈ rightIndices, shearProjectionDoubleDifference shift (left i) (right j)) line‖ₑ :=
        lintegral_enorm_finsetSum_restrict_le leftIndices hinnerMeas lines
    _ ≤ ∑ i ∈ leftIndices, ∑ j ∈ rightIndices,
          ∫⁻ line in lines, ‖shearProjectionDoubleDifference shift (left i) (right j) line‖ₑ :=
        Finset.sum_le_sum fun i hi ↦ lintegral_enorm_finsetSum_restrict_le rightIndices
          (fun j hj ↦ aestronglyMeasurable_shearProjectionDoubleDifference shift
            (hleft i hi).aestronglyMeasurable (hright j hj).aestronglyMeasurable) lines

end Erdos352
