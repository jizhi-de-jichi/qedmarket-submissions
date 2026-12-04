module

public import Erdos352.Analysis.Integration.IntervalPartition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Set

namespace Erdos352

@[expose] def shearCell (center : ℝ) : Set ℝ := Ico (center - 1 / 32) (center + 1 / 32)

@[expose] noncomputable def shearCellRescale (center coord : ℝ) : ℝ := (coord - center) / (1 / 16)

theorem shearCellRescale_mem {center coord : ℝ} (hcoord : coord ∈ shearCell center) :
    shearCellRescale center coord ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  rcases hcoord with ⟨hlo, hhi⟩
  change center - 1 / 32 ≤ coord at hlo
  change coord < center + 1 / 32 at hhi
  exact ⟨by unfold shearCellRescale; linarith, by unfold shearCellRescale; linarith⟩

@[expose] noncomputable def shearCellCenter (anchor : ℝ) (index : ℤ) : ℝ :=
  anchor + (index : ℝ) * (1 / 16) + 1 / 32

theorem shearCell_shearCellCenter (anchor : ℝ) (index : ℤ) :
    shearCell (shearCellCenter anchor index) =
      Ico (anchor + (index : ℝ) * (1 / 16)) (anchor + ((index : ℝ) + 1) * (1 / 16)) := by
  unfold shearCellCenter shearCell
  congr 1 <;> ring

theorem pairwise_disjoint_shearCell (anchor : ℝ) :
    Pairwise fun first second : ℤ ↦ Disjoint (shearCell (shearCellCenter anchor first))
      (shearCell (shearCellCenter anchor second)) := by
  intro first second hne
  simp only [shearCell_shearCellCenter]
  exact pairwise_disjoint_Ico_int_mul (by norm_num : (0 : ℝ) ≤ 1 / 16) anchor hne

open scoped Classical in
theorem subset_iUnion_shearCell_filter {window : Set ℝ} {anchor radius : ℝ} {indices : Finset ℤ}
    (hwindow : window ⊆ Icc (anchor - radius) (anchor + radius))
    (hcover : Icc (anchor - radius) (anchor + radius) ⊆
      ⋃ index ∈ indices, shearCell (shearCellCenter anchor index)) :
    window ⊆ ⋃ index ∈ indices.filter
      (fun index ↦ (shearCell (shearCellCenter anchor index) ∩ window).Nonempty),
      shearCell (shearCellCenter anchor index) := by
  intro coord hcoord
  obtain ⟨index, hindex, hcell⟩ := mem_iUnion₂.mp (hcover (hwindow hcoord))
  have hhit : (shearCell (shearCellCenter anchor index) ∩ window).Nonempty :=
    ⟨coord, hcell, hcoord⟩
  exact mem_iUnion₂.mpr ⟨index, Finset.mem_filter.mpr ⟨hindex, hhit⟩, hcell⟩

end Erdos352
