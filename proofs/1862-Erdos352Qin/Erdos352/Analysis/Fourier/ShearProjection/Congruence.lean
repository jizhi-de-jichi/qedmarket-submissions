module

public import Erdos352.Analysis.Fourier.ShearProjection.Defs

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod

public section

open MeasureTheory MeasureTheory.Measure

namespace Erdos352

private theorem quasiMeasurePreserving_prod_add {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {coord shift : α → ℝ}
    (hcoord : QuasiMeasurePreserving coord μ volume) (hshift : Measurable shift) :
    QuasiMeasurePreserving (fun pair : α × ℝ ↦ (coord pair.1, pair.2 + shift pair.1))
      (μ.prod volume) volume := by
  have hmeas : Measurable (fun pair : α × ℝ ↦ pair.2 + shift pair.1) :=
    measurable_snd.add (hshift.comp measurable_fst)
  have hskew := (MeasurePreserving.id μ).skew_product
    (g := fun point ordinate ↦ ordinate + shift point) hmeas
    (ae_of_all μ fun point ↦ map_add_right_eq_self (volume : Measure ℝ) (shift point))
  exact (MeasureTheory.QuasiMeasurePreserving.prodMap hcoord
    (QuasiMeasurePreserving.id (volume : Measure ℝ))).comp
    hskew.quasiMeasurePreserving

private theorem measurePreserving_prod_swap_middle {α β γ : Type*}
    [MeasureSpace α] [MeasureSpace β] [MeasureSpace γ]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)] [SFinite (volume : Measure γ)] :
    MeasurePreserving (fun pair : (α × β) × γ ↦ ((pair.1.1, pair.2), pair.1.2)) := by
  have hassoc := measurePreserving_prodAssoc (volume : Measure α) (volume : Measure β)
    (volume : Measure γ)
  have hswap := (MeasurePreserving.id (volume : Measure α)).prod
    (measurePreserving_swap : MeasurePreserving (Prod.swap : β × γ → γ × β)
      ((volume : Measure β).prod volume) ((volume : Measure γ).prod volume))
  have hassocInv := (measurePreserving_prodAssoc (volume : Measure α) (volume : Measure γ)
    (volume : Measure β)).symm MeasurableEquiv.prodAssoc
  exact hassocInv.comp (hswap.comp hassoc)

theorem shearProjection_congr_ae {left right : ℝ × ℝ → ℂ} (heq : left =ᵐ[volume] right) :
    shearProjection left =ᵐ[volume] shearProjection right := by
  have hmap : QuasiMeasurePreserving
      (fun pair : (ℝ × ℝ) × ℝ ↦ (pair.2, pair.1.2 + pair.1.1 * pair.2)) volume volume :=
    (quasiMeasurePreserving_prod_add
      (quasiMeasurePreserving_snd : QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ)
        ((volume : Measure ℝ).prod volume) volume)
      (measurable_fst.mul measurable_snd)).comp
        (measurePreserving_prod_swap_middle (α := ℝ) (β := ℝ) (γ := ℝ)).quasiMeasurePreserving
  have hpull : ∀ᵐ pair : (ℝ × ℝ) × ℝ ∂(volume : Measure (ℝ × ℝ)).prod volume,
      left (pair.2, pair.1.2 + pair.1.1 * pair.2) = right (pair.2, pair.1.2 + pair.1.1 * pair.2) :=
    hmap.ae heq
  have hsections := ae_ae_of_ae_prod hpull
  filter_upwards [hsections] with line hline
  exact integral_congr_ae hline

private theorem quasiMeasurePreserving_shearCoord (useSecond : Bool) (offset : ℝ → ℝ)
    (hoffset : Measurable offset) :
    QuasiMeasurePreserving
      (fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦
        let coord := if useSecond then pair.2.2 else pair.2.1
        (coord, pair.1.2 + pair.1.1 * coord + offset (pair.2.2 - pair.2.1)))
      volume volume := by
  let coordMap : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ if useSecond then q.2.2 else q.2.1
  have hcoord : QuasiMeasurePreserving coordMap volume volume := by
    cases useSecond
    · exact (quasiMeasurePreserving_fst : QuasiMeasurePreserving (Prod.fst : ℝ × ℝ → ℝ)
        ((volume : Measure ℝ).prod volume) volume).comp
        (quasiMeasurePreserving_snd : QuasiMeasurePreserving (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ)
          ((volume : Measure ℝ).prod volume) volume)
    · exact (quasiMeasurePreserving_snd : QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ)
        ((volume : Measure ℝ).prod volume) volume).comp
        (quasiMeasurePreserving_snd : QuasiMeasurePreserving (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ)
          ((volume : Measure ℝ).prod volume) volume)
  have hcoordMeas : Measurable coordMap := hcoord.measurable
  have hshiftMeas : Measurable fun q : ℝ × (ℝ × ℝ) ↦
      q.1 * coordMap q + offset (q.2.2 - q.2.1) :=
    (measurable_fst.mul hcoordMeas).add
      (hoffset.comp ((measurable_snd.comp measurable_snd).sub
        (measurable_fst.comp measurable_snd)))
  have hadd := quasiMeasurePreserving_prod_add hcoord hshiftMeas
  have hswap := (measurePreserving_prod_swap_middle (α := ℝ) (β := ℝ)
    (γ := ℝ × ℝ)).quasiMeasurePreserving
  simpa only [Function.comp_def, add_assoc] using hadd.comp hswap

theorem shearProjectionDoubleDifference_congr_ae (shift : ℝ) {left left' right right' : ℝ × ℝ → ℂ}
    (hleft : left =ᵐ[volume] left') (hright : right =ᵐ[volume] right') :
    shearProjectionDoubleDifference shift left right =ᵐ[volume]
      shearProjectionDoubleDifference shift left' right' := by
  have hoffsetShift : Measurable fun gap : ℝ ↦ -(shift / gap) :=
    (measurable_const.div measurable_id).neg
  have hoffsetZero : Measurable fun _ : ℝ ↦ (0 : ℝ) := measurable_const
  have hL1 := (quasiMeasurePreserving_shearCoord false _ hoffsetShift).ae hleft
  have hL2 := (quasiMeasurePreserving_shearCoord false _ hoffsetZero).ae hleft
  have hR1 := (quasiMeasurePreserving_shearCoord true _ hoffsetShift).ae hright
  have hR2 := (quasiMeasurePreserving_shearCoord true _ hoffsetZero).ae hright
  have hall : ∀ᵐ pair : (ℝ × ℝ) × (ℝ × ℝ) ∂(volume : Measure (ℝ × ℝ)).prod volume,
      (left (pair.2.1, pair.1.2 + pair.1.1 * pair.2.1 - shift / (pair.2.2 - pair.2.1)) =
        left' (pair.2.1, pair.1.2 + pair.1.1 * pair.2.1 - shift / (pair.2.2 - pair.2.1))) ∧
      (left (pair.2.1, pair.1.2 + pair.1.1 * pair.2.1) =
        left' (pair.2.1, pair.1.2 + pair.1.1 * pair.2.1)) ∧
      (right (pair.2.2, pair.1.2 + pair.1.1 * pair.2.2 - shift / (pair.2.2 - pair.2.1)) =
        right' (pair.2.2, pair.1.2 + pair.1.1 * pair.2.2 - shift / (pair.2.2 - pair.2.1))) ∧
      (right (pair.2.2, pair.1.2 + pair.1.1 * pair.2.2) =
        right' (pair.2.2, pair.1.2 + pair.1.1 * pair.2.2)) := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [hL1, hL2, hR1, hR2] with pair hpL1 hpL2 hpR1 hpR2
    dsimp only at hpL1 hpL2 hpR1 hpR2
    simp only [sub_eq_add_neg, add_zero] at hpL1 hpL2 hpR1 hpR2 ⊢
    exact ⟨hpL1, hpL2, hpR1, hpR2⟩
  filter_upwards [ae_ae_of_ae_prod hall] with line hline
  refine integral_congr_ae ?_
  filter_upwards [hline] with coords hcoords
  rcases hcoords with ⟨h1, h2, h3, h4⟩
  dsimp only
  rw [h1, h2, h3, h4]

end Erdos352
