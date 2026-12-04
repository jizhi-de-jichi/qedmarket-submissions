module

public import Erdos352.Geometry.Euclidean.Triangle.Area
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

public section

open scoped ENNReal EuclideanGeometry
open MeasureTheory Set

namespace Erdos352

@[expose] noncomputable def affineLinePoint (line : ℝ × ℝ) (coord : ℝ) : ℝ² :=
  !₂[coord, line.2 + line.1 * coord]

@[expose] noncomputable def shiftedLinePoint (line : ℝ × ℝ) (coord shift : ℝ) : ℝ² :=
  !₂[coord, line.2 + line.1 * coord - shift]

theorem triangleArea_affineLinePoint_eq {first second shift : ℝ} (horder : first < second)
    (line : ℝ × ℝ) (coord : ℝ) :
    EuclideanGeometry.triangleArea (shiftedLinePoint line first (shift / (second - first)))
      (shiftedLinePoint line second (shift / (second - first))) (affineLinePoint line coord) =
      shift / 2 := by
  rw [EuclideanGeometry.triangleArea_eq_det]
  simp only [shiftedLinePoint, affineLinePoint, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hgap : second - first ≠ 0 := sub_ne_zero.mpr horder.ne'
  trans (second - first) * (shift / (second - first)) / 2
  · ring
  · rw [mul_div_cancel₀ _ hgap]

private lemma measurable_shiftedShearIntegrand (shift : ℝ) {left right : Set (ℝ × ℝ)}
    (hleft : MeasurableSet left) (hright : MeasurableSet right) :
    Measurable fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (left ×ˢ right).indicator (fun _ ↦ ENNReal.ofReal (pair.2.2 - pair.2.1))
        ((pair.2.1, pair.1.2 + pair.1.1 * pair.2.1 - shift / (pair.2.2 - pair.2.1)),
         (pair.2.2, pair.1.2 + pair.1.1 * pair.2.2 - shift / (pair.2.2 - pair.2.1))) := by
  have hg : Measurable ((left ×ˢ right).indicator
      fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ ENNReal.ofReal (q.2.1 - q.1.1)) :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst))).indicator
      (hleft.prod hright)
  have h11 : Measurable fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦ pair.1.1 :=
    measurable_fst.comp measurable_fst
  have h12 : Measurable fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦ pair.1.2 :=
    measurable_snd.comp measurable_fst
  have h21 : Measurable fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦ pair.2.1 :=
    measurable_fst.comp measurable_snd
  have h22 : Measurable fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦ pair.2.2 :=
    measurable_snd.comp measurable_snd
  have hdiv : Measurable fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦ shift / (pair.2.2 - pair.2.1) :=
    measurable_const.div (h22.sub h21)
  have hmap : Measurable fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ((pair.2.1, pair.1.2 + pair.1.1 * pair.2.1 - shift / (pair.2.2 - pair.2.1)),
       (pair.2.2, pair.1.2 + pair.1.1 * pair.2.2 - shift / (pair.2.2 - pair.2.1))) :=
    (h21.prodMk ((h12.add (h11.mul h21)).sub hdiv)).prodMk
      (h22.prodMk ((h12.add (h11.mul h22)).sub hdiv))
  have heq :
      (fun pair : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (left ×ˢ right).indicator (fun _ ↦ ENNReal.ofReal (pair.2.2 - pair.2.1))
          ((pair.2.1, pair.1.2 + pair.1.1 * pair.2.1 - shift / (pair.2.2 - pair.2.1)),
           (pair.2.2, pair.1.2 + pair.1.1 * pair.2.2 - shift / (pair.2.2 - pair.2.1)))) =
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (left ×ˢ right).indicator (fun r ↦ ENNReal.ofReal (r.2.1 - r.1.1)) q) ∘
        (fun pair ↦
          ((pair.2.1, pair.1.2 + pair.1.1 * pair.2.1 - shift / (pair.2.2 - pair.2.1)),
           (pair.2.2, pair.1.2 + pair.1.1 * pair.2.2 - shift / (pair.2.2 - pair.2.1)))) := by
    funext pair
    dsimp only [Function.comp_apply, Set.indicator]
  rw [heq]
  exact hg.comp hmap

private lemma lintegral_ordinate_prod_indicator {leftSection rightSection : Set ℝ}
    (hleft : MeasurableSet leftSection) (hright : MeasurableSet rightSection) :
    (∫⁻ q : ℝ × ℝ,
      (leftSection ×ˢ rightSection).indicator (fun _ ↦ (1 : ℝ≥0∞)) q ∂volume.prod volume) =
      volume leftSection * volume rightSection := by
  have hind_eq :
      (fun q : ℝ × ℝ ↦ (leftSection ×ˢ rightSection).indicator (fun _ ↦ (1 : ℝ≥0∞)) q) =
        fun q ↦ leftSection.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.1 *
          rightSection.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.2 := by
    funext ⟨y, w⟩
    by_cases hy : y ∈ leftSection <;> by_cases hw : w ∈ rightSection <;>
      simp [Set.indicator, hy, hw]
  rw [hind_eq, lintegral_prod_mul (measurable_const.indicator hleft).aemeasurable
    (measurable_const.indicator hright).aemeasurable,
    lintegral_indicator_const hleft, lintegral_indicator_const hright, one_mul, one_mul]

private lemma lintegral_line_shiftedShearIntegrand_of_lt {left right : Set (ℝ × ℝ)}
    (hleft : MeasurableSet left) (hright : MeasurableSet right) (shift : ℝ) {coords : ℝ × ℝ}
    (hlt : coords.1 < coords.2) :
    (∫⁻ line : ℝ × ℝ,
      (left ×ˢ right).indicator (fun _ ↦ ENNReal.ofReal (coords.2 - coords.1))
        ((coords.1, line.2 + line.1 * coords.1 - shift / (coords.2 - coords.1)),
         (coords.2, line.2 + line.1 * coords.2 - shift / (coords.2 - coords.1)))) =
      volume (Prod.mk coords.1 ⁻¹' left) * volume (Prod.mk coords.2 ⁻¹' right) := by
  let gap : ℝ := coords.2 - coords.1
  have hgap : 0 < gap := sub_pos.mpr hlt
  let leftSection : Set ℝ := Prod.mk coords.1 ⁻¹' left
  let rightSection : Set ℝ := Prod.mk coords.2 ⁻¹' right
  have hA : MeasurableSet leftSection := measurable_prodMk_left hleft
  have hB : MeasurableSet rightSection := measurable_prodMk_left hright
  let ind : ℝ × ℝ → ℝ≥0∞ := (leftSection ×ˢ rightSection).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hind : Measurable ind := measurable_const.indicator (hA.prod hB)
  have hrewrite :
      (fun line : ℝ × ℝ ↦
        (left ×ˢ right).indicator (fun _ ↦ ENNReal.ofReal gap)
          ((coords.1, line.2 + line.1 * coords.1 - shift / gap),
           (coords.2, line.2 + line.1 * coords.2 - shift / gap))) =
      fun line : ℝ × ℝ ↦ ENNReal.ofReal gap *
        ind (line.2 + line.1 * coords.1 - shift / gap,
          line.2 + line.1 * coords.2 - shift / gap) := by
    funext line
    by_cases hmem :
        (coords.1, line.2 + line.1 * coords.1 - shift / gap) ∈ left ∧
          (coords.2, line.2 + line.1 * coords.2 - shift / gap) ∈ right
    · simp [ind, leftSection, rightSection, hmem]
    · simp [ind, leftSection, rightSection, hmem]
  have hline_meas : Measurable fun line : ℝ × ℝ ↦
      ind (line.2 + line.1 * coords.1 - shift / gap, line.2 + line.1 * coords.2 - shift / gap) :=
    hind.comp (((measurable_snd.add (measurable_fst.mul measurable_const)).sub
      measurable_const).prodMk
      ((measurable_snd.add (measurable_fst.mul measurable_const)).sub measurable_const))
  change (∫⁻ line : ℝ × ℝ, (left ×ˢ right).indicator (fun _ ↦ ENNReal.ofReal gap)
    ((coords.1, line.2 + line.1 * coords.1 - shift / gap),
     (coords.2, line.2 + line.1 * coords.2 - shift / gap))) =
    volume leftSection * volume rightSection
  rw [hrewrite, lintegral_const_mul _ hline_meas, Measure.volume_eq_prod ℝ ℝ,
    lintegral_prod _ hline_meas.aemeasurable]
  have hshift :
      (∫⁻ m : ℝ, ∫⁻ b : ℝ, ind (b + m * coords.1 - shift / gap, b + m * coords.2 - shift / gap)) =
        ∫⁻ m : ℝ, ∫⁻ firstOrd : ℝ, ind (firstOrd, firstOrd + gap * m) := by
    refine lintegral_congr fun m ↦ ?_
    have halg :
        (fun b : ℝ ↦ ind (b + m * coords.1 - shift / gap, b + m * coords.2 - shift / gap)) =
          fun b : ℝ ↦ ind (b + (m * coords.1 - shift / gap),
            (b + (m * coords.1 - shift / gap)) + gap * m) := by
      funext b
      congr 2 <;> [ring; (dsimp only [gap]; ring)]
    rw [halg, lintegral_add_right_eq_self (fun firstOrd ↦ ind (firstOrd, firstOrd + gap * m))
      (m * coords.1 - shift / gap)]
  have houter :
      (∫⁻ m : ℝ, ∫⁻ firstOrd : ℝ, ind (firstOrd, firstOrd + gap * m)) =
        ENNReal.ofReal |gap⁻¹| *
          ∫⁻ scaledSlope : ℝ, ∫⁻ firstOrd : ℝ, ind (firstOrd, firstOrd + scaledSlope) := by
    have hinner : Measurable fun scaledSlope : ℝ ↦
        ∫⁻ firstOrd : ℝ, ind (firstOrd, firstOrd + scaledSlope) :=
      (hind.comp (measurable_snd.prodMk (measurable_snd.add measurable_fst))).lintegral_prod_right'
    calc
      (∫⁻ m : ℝ, ∫⁻ firstOrd : ℝ, ind (firstOrd, firstOrd + gap * m))
        = ∫⁻ scaledSlope : ℝ, (∫⁻ firstOrd : ℝ, ind (firstOrd, firstOrd + scaledSlope))
            ∂Measure.map (gap * ·) volume :=
          (lintegral_map hinner (measurable_const_mul gap)).symm
      _ = ∫⁻ scaledSlope : ℝ, (∫⁻ firstOrd : ℝ, ind (firstOrd, firstOrd + scaledSlope))
            ∂(ENNReal.ofReal |gap⁻¹| • volume) := by
          rw [Real.map_volume_mul_left hgap.ne']
      _ = ENNReal.ofReal |gap⁻¹| *
            ∫⁻ scaledSlope : ℝ, ∫⁻ firstOrd : ℝ, ind (firstOrd, firstOrd + scaledSlope) :=
          lintegral_smul_measure _ _
  have hswap :
      (∫⁻ scaledSlope : ℝ, ∫⁻ firstOrd : ℝ, ind (firstOrd, firstOrd + scaledSlope)) =
        volume leftSection * volume rightSection := by
    have hcomp_meas : Measurable fun p : ℝ × ℝ ↦ ind (p.2, p.2 + p.1) :=
      hind.comp (measurable_snd.prodMk (measurable_snd.add measurable_fst))
    rw [← lintegral_prod _ hcomp_meas.aemeasurable,
      (measurePreserving_prod_add_swap (volume : Measure ℝ)
        (volume : Measure ℝ)).lintegral_comp hind,
      lintegral_ordinate_prod_indicator hA hB]
  rw [hshift, houter, hswap, abs_of_pos (inv_pos.mpr hgap), ← mul_assoc,
    ← ENNReal.ofReal_mul hgap.le, mul_inv_cancel₀ hgap.ne', ENNReal.ofReal_one, one_mul]

private lemma lintegral_line_shiftedShearIntegrand {left right : Set (ℝ × ℝ)}
    (hleft : MeasurableSet left) (hright : MeasurableSet right)
    (horder : ∀ ⦃first second⦄, first ∈ left → second ∈ right → first.1 < second.1)
    (shift : ℝ) (coords : ℝ × ℝ) :
    (∫⁻ line : ℝ × ℝ,
      (left ×ˢ right).indicator (fun _ ↦ ENNReal.ofReal (coords.2 - coords.1))
        ((coords.1, line.2 + line.1 * coords.1 - shift / (coords.2 - coords.1)),
         (coords.2, line.2 + line.1 * coords.2 - shift / (coords.2 - coords.1)))) =
      volume (Prod.mk coords.1 ⁻¹' left) * volume (Prod.mk coords.2 ⁻¹' right) := by
  rcases lt_or_ge coords.1 coords.2 with hlt | hle
  · exact lintegral_line_shiftedShearIntegrand_of_lt hleft hright shift hlt
  · have hzero : ENNReal.ofReal (coords.2 - coords.1) = 0 :=
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hle)
    have hlin_zero : (∫⁻ line : ℝ × ℝ,
        (left ×ˢ right).indicator (fun _ ↦ ENNReal.ofReal (coords.2 - coords.1))
          ((coords.1, line.2 + line.1 * coords.1 - shift / (coords.2 - coords.1)),
           (coords.2, line.2 + line.1 * coords.2 - shift / (coords.2 - coords.1)))) = 0 := by
      simp [hzero]
    rw [hlin_zero]
    by_cases h1 : (Prod.mk coords.1 ⁻¹' left).Nonempty
    · obtain ⟨y, hy⟩ := h1
      have h2 : Prod.mk coords.2 ⁻¹' right = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro w hw
        exact absurd (horder hy hw) (not_lt_of_ge hle)
      rw [h2, measure_empty, mul_zero]
    · rw [Set.not_nonempty_iff_eq_empty.mp h1, measure_empty, zero_mul]

@[expose] noncomputable def shiftedShearIntersection (shift : ℝ) (left right : Set (ℝ × ℝ))
    (line : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ coords : ℝ × ℝ,
    let gap := coords.2 - coords.1
    let first := (coords.1, line.2 + line.1 * coords.1 - shift / gap)
    let second := (coords.2, line.2 + line.1 * coords.2 - shift / gap)
    (left ×ˢ right).indicator (fun _ ↦ ENNReal.ofReal gap) (first, second)

theorem lintegral_shiftedShearIntersection_eq_mul {left right : Set (ℝ × ℝ)}
    (hleft : MeasurableSet left) (hright : MeasurableSet right)
    (horder : ∀ ⦃first second⦄, first ∈ left → second ∈ right → first.1 < second.1) (shift : ℝ) :
    (∫⁻ line : ℝ × ℝ, shiftedShearIntersection shift left right line) =
      volume left * volume right := by
  have hmeas : Measurable (Function.uncurry fun line coords : ℝ × ℝ ↦
      (left ×ˢ right).indicator (fun _ ↦ ENNReal.ofReal (coords.2 - coords.1))
        ((coords.1, line.2 + line.1 * coords.1 - shift / (coords.2 - coords.1)),
         (coords.2, line.2 + line.1 * coords.2 - shift / (coords.2 - coords.1)))) :=
    measurable_shiftedShearIntegrand shift hleft hright
  simp only [shiftedShearIntersection]
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  simp_rw [lintegral_line_shiftedShearIntegrand hleft hright horder shift]
  rw [Measure.volume_eq_prod ℝ ℝ,
    lintegral_prod_mul (measurable_measure_prodMk_left hleft).aemeasurable
      (measurable_measure_prodMk_left hright).aemeasurable,
    Measure.prod_apply hleft, Measure.prod_apply hright]

end Erdos352
