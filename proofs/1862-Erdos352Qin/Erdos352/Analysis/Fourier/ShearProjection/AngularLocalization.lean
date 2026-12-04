/-
Adapted for Lean v4.34.0-rc2 and Mathlib 85e3a25 on 2026-12-04. See NOTICE.
-/
module

public import Erdos352.Analysis.Fourier.FrequencyPartition
public import Erdos352.Analysis.Fourier.ShearProjection.BandCutoffs
public import Erdos352.Analysis.Fourier.ShearProjection.StripOverlap

import Erdos352.Analysis.Fourier.ShearProjection.AngularCutoffs
import Erdos352.Analysis.Fourier.ShearProjection.BilinearKernel
import Erdos352.Analysis.GeometricMeasure.PlaneCoordinates
import Erdos352.Analysis.Integration.LpNorm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal

namespace Erdos352

local notation "Plane" => ℝ × ℝ
local notation "Fourier" => Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 2)) ℂ

private theorem memLp_comp_planeEquiv_symm_iff {input : Plane → ℂ} :
    MemLp (input ∘ planeEquiv.symm) 2 volume ↔ MemLp input 2 volume := by
  constructor
  · intro hinput
    simpa [Function.comp_def] using hinput.comp_measurePreserving measurePreserving_planeEquiv
  · exact fun hinput ↦ hinput.comp_measurePreserving (measurePreserving_planeEquiv.symm planeEquiv)

theorem exists_hasPlanarSpectrum {input : Plane → ℂ} (hinput : MemLp input 2 volume) :
    ∃ spectrum : Plane → ℂ, HasPlanarSpectrum input spectrum := by
  let inputPlane := input ∘ planeEquiv.symm
  have hplane : MemLp inputPlane 2 volume := memLp_comp_planeEquiv_symm_iff.mpr hinput
  let transform := Fourier (hplane.toLp inputPlane)
  let spectrum := ⇑transform ∘ planeEquiv
  have hspectrum : spectrum ∘ planeEquiv.symm = ⇑transform := by
    ext point
    simp [spectrum, Function.comp_def]
  have hmem : MemLp (spectrum ∘ planeEquiv.symm) 2 volume := hspectrum ▸ Lp.memLp transform
  refine ⟨spectrum, hplane, hmem, ?_⟩
  apply Lp.ext
  change ⇑transform =ᵐ[volume] ⇑(hmem.toLp (spectrum ∘ planeEquiv.symm))
  simpa only [hspectrum] using hmem.coeFn_toLp.symm

theorem exists_hasPlanarSpectrum_of_memLp {spectrum : Plane → ℂ}
    (hspectrum : MemLp spectrum 2 volume) :
    ∃ input : Plane → ℂ, MemLp input 2 volume ∧ HasPlanarSpectrum input spectrum := by
  let density := spectrum ∘ planeEquiv.symm
  have hdensity : MemLp density 2 volume := memLp_comp_planeEquiv_symm_iff.mpr hspectrum
  let inverse := (Fourier).symm (hdensity.toLp density)
  let input := ⇑inverse ∘ planeEquiv
  have hinverse : input ∘ planeEquiv.symm = ⇑inverse := by
    ext point
    simp [input, Function.comp_def]
  have hmem : MemLp (input ∘ planeEquiv.symm) 2 volume := hinverse ▸ Lp.memLp inverse
  have htoLp : hmem.toLp (input ∘ planeEquiv.symm) = inverse := by
    apply Lp.ext
    simpa only [hinverse] using hmem.coeFn_toLp
  exact ⟨input, memLp_comp_planeEquiv_symm_iff.mp hmem, hmem, hdensity,
    by change Fourier (hmem.toLp _) = _; rw [htoLp]; exact (Fourier).apply_symm_apply _⟩

theorem HasPlanarSpectrum.eLpNorm_eq {input spectrum : Plane → ℂ}
    (h : HasPlanarSpectrum input spectrum) :
    eLpNorm input 2 volume = eLpNorm spectrum 2 volume := by
  obtain ⟨hinput, hspectrum, hfourier⟩ := h
  change MemLp (input ∘ planeEquiv.symm) 2 volume at hinput
  change MemLp (spectrum ∘ planeEquiv.symm) 2 volume at hspectrum
  have hpres := measurePreserving_planeEquiv.symm planeEquiv
  have hnorm {fn : Plane → ℂ} (hfn : MemLp (fn ∘ planeEquiv.symm) 2 volume) :
      ‖hfn.toLp _‖ₑ = eLpNorm fn 2 volume := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hfn.coeFn_toLp]
    exact eLpNorm_comp_measurePreserving
      (memLp_comp_planeEquiv_symm_iff.mp hfn).aestronglyMeasurable hpres
  rw [← hnorm hinput, ← hnorm hspectrum]
  change Fourier (hinput.toLp _) = hspectrum.toLp _ at hfourier
  rw [← hfourier]
  exact ((Fourier).toLinearIsometry.enorm_map _).symm

theorem HasPlanarSpectrum.memLp_spectrum {input spectrum : Plane → ℂ}
    (h : HasPlanarSpectrum input spectrum) : MemLp spectrum 2 volume :=
  memLp_comp_planeEquiv_symm_iff.mp h.choose_spec.choose

theorem HasPlanarSpectrum.memLp_input {input spectrum : Plane → ℂ}
    (h : HasPlanarSpectrum input spectrum) : MemLp input 2 volume :=
  memLp_comp_planeEquiv_symm_iff.mp h.choose

private theorem HasPlanarSpectrum.ae_eq_finsetSum {input spectrum : Plane → ℂ}
    (hinput : HasPlanarSpectrum input spectrum) {indices : Finset ℤ}
    {piece density : ℤ → Plane → ℂ}
    (hpiece : ∀ index ∈ indices, HasPlanarSpectrum (piece index) (density index))
    (hsum : spectrum =ᵐ[volume] fun point ↦ ∑ index ∈ indices, density index point) :
    input =ᵐ[volume] fun point ↦ ∑ index ∈ indices, piece index point := by
  classical
  obtain ⟨hinput, hspectrum, hfourier⟩ := hinput
  have hmem (index : ℤ) (hi : index ∈ indices) := (hpiece index hi).choose
  have hspec (index : ℤ) (hi : index ∈ indices) := (hpiece index hi).choose_spec.choose
  let parts (index : ℤ) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    if hi : index ∈ indices then (hmem index hi).toLp _ else 0
  have hparts (index : ℤ) (hi : index ∈ indices) :
      (parts index : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
        fun point ↦ piece index (point 0, point 1) := by
    dsimp only [parts]
    rw [dite_eq_left hi]
    exact (hmem index hi).coeFn_toLp
  have htrans (index : ℤ) (hi : index ∈ indices) :
      (Fourier (parts index) : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
        fun point ↦ density index (point 0, point 1) := by
    dsimp only [parts]
    rw [dite_eq_left hi, (hpiece index hi).choose_spec.choose_spec]
    exact (hspec index hi).coeFn_toLp
  have hsumLp : hinput.toLp _ = ∑ index ∈ indices, parts index := by
    apply (Fourier).injective
    rw [hfourier, map_sum]
    apply Lp.ext
    refine hspectrum.coeFn_toLp.trans ?_
    have hs : (fun point : EuclideanSpace ℝ (Fin 2) ↦ spectrum (point 0, point 1)) =ᵐ[volume]
        fun point ↦ ∑ index ∈ indices, density index (point 0, point 1) :=
      (measurePreserving_planeEquiv.symm planeEquiv).quasiMeasurePreserving.ae hsum
    refine hs.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_finsetSum _ _).symm
    filter_upwards [(eventually_all_finset indices).2 htrans] with point hpoint
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun index hi ↦ (hpoint index hi).symm
  have hcoe := congrArg (fun fn : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ↦
    (fn : EuclideanSpace ℝ (Fin 2) → ℂ)) hsumLp
  have hphysical := hinput.coeFn_toLp.symm.trans
    (hcoe.eventuallyEq.trans (Lp.coeFn_finsetSum _ _))
  have hphysical := hphysical.trans (show _ =ᵐ[volume]
      (fun point : EuclideanSpace ℝ (Fin 2) ↦
        ∑ index ∈ indices, piece index (point 0, point 1)) from by
    filter_upwards [(eventually_all_finset indices).2 hparts] with point hpoint
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl hpoint)
  exact measurePreserving_planeEquiv.quasiMeasurePreserving.ae hphysical

private theorem exists_finset_sum_unitTranslateBump_eq_one_on_band (upper : ℝ)
    {scale : ℝ} (hscale : 1 ≤ scale) :
    ∃ indices : Finset ℤ, (indices.card : ℝ) ≤ (max (upper + 3 / 2) 1 + 1) * scale ∧
      (∀ index ∈ indices, (index : ℝ) / scale ∈ Icc (-2) (max upper 1 + 2)) ∧
      ∀ ratio ∈ Icc (-1 / 4) (upper - 3 / 4),
        ∑ index ∈ indices, unitTranslateBump (scale * ratio - (index : ℝ)) = 1 := by
  let shift := ⌈scale / 4⌉
  have hpos : 0 < scale := zero_lt_one.trans_le hscale
  have hshiftLo : 1 / 4 ≤ (shift : ℝ) / scale := by
    apply (le_div_iff₀ hpos).2
    simpa only [div_mul_eq_mul_div, one_mul] using Int.le_ceil (scale / 4)
  have hshiftHi : (shift : ℝ) / scale ≤ 5 / 4 := by
    apply (div_le_iff₀ hpos).2
    linarith [Int.ceil_lt_add_one (scale / 4)]
  obtain ⟨indices, hcard, hcenters, hpartition⟩ :=
    exists_finset_sum_unitTranslateBump_mul_eq_one (upper + 3 / 2) hscale
  let translate : ℤ ↪ ℤ := ⟨fun index ↦ index - shift, by intro first second h; dsimp at h; omega⟩
  refine ⟨indices.map translate, by simpa only [Finset.card_map] using hcard, ?_, ?_⟩
  · intro index hindex
    obtain ⟨old, hold, rfl⟩ := Finset.mem_map.mp hindex
    change ((old - shift : ℤ) : ℝ) / scale ∈ Icc _ _
    rw [Int.cast_sub, sub_div]
    obtain ⟨hlo, hhi⟩ := hcenters old hold
    have hupper : max (upper + 3 / 2) 1 ≤ max upper 1 + 2 :=
      max_le (by linarith [le_max_left upper 1]) (by linarith [le_max_right upper 1])
    exact ⟨by linarith, by linarith⟩
  · intro ratio hratio
    have hshifted : ratio + (shift : ℝ) / scale ∈ Icc 0 (upper + 3 / 2 - 1) :=
      ⟨by linarith [hratio.1], by linarith [hratio.2]⟩
    rw [Finset.sum_map, ← hpartition _ hshifted]
    apply Finset.sum_congr rfl
    intro index _
    change unitTranslateBump (scale * ratio - ((index - shift : ℤ) : ℝ)) = _
    congr 1
    rw [Int.cast_sub, mul_add, mul_div_cancel₀ _ hpos.ne']
    ring

private noncomputable def angularArgument (scale : ℝ) (index : ℤ) (point : Plane) : ℝ :=
  scale * (point.1 / point.2) - (index : ℝ)

private theorem measurable_angular_argument (scale : ℝ) (index : ℤ) :
    Measurable (angularArgument scale index) := by
  unfold angularArgument
  fun_prop

private theorem memLp_angular_mul {fn : Plane → ℂ} (hfn : MemLp fn 2 volume)
    {bump : ℝ → ℝ} (hbump : Measurable bump) {bound : ℝ} (hbound : ∀ value, |bump value| ≤ bound)
    (scale : ℝ) (index : ℤ) :
    MemLp (fun point ↦ (bump (angularArgument scale index point) : ℂ) * fn point) 2 volume := by
  refine (hfn.norm.const_mul bound).mono' ?_ (ae_of_all _ fun point ↦ ?_)
  · exact (Complex.continuous_ofReal.measurable.comp
      (hbump.comp (measurable_angular_argument scale index))).aestronglyMeasurable.mul
      hfn.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _)

private theorem sum_eLpNorm_sq_eq_lintegral (indices : Finset ℤ) {fn : ℤ → Plane → ℂ}
    (hfn : ∀ index ∈ indices, MemLp (fn index) 2 volume) :
    (∑ index ∈ indices, eLpNorm (fn index) 2 volume ^ (2 : ℕ)) =
      ∫⁻ point, ∑ index ∈ indices, ‖fn index point‖ₑ ^ (2 : ℕ) := by
  rw [lintegral_finsetSum']
  · exact Finset.sum_congr rfl fun index hi ↦
      (lintegral_sq_enorm_eq_eLpNorm_sq (hfn index hi).aestronglyMeasurable).symm
  · exact fun index hi ↦ ((hfn index hi).aestronglyMeasurable.aemeasurable.enorm).pow_const _

private theorem sum_enorm_sq_unitTranslateBump_mul_le (indices : Finset ℤ)
    (value : ℝ) (number : ℂ) (hsum : ∑ index ∈ indices,
      unitTranslateBump (value - (index : ℝ)) = 1) :
    (∑ index ∈ indices, ‖(unitTranslateBump (value - (index : ℝ)) : ℂ) * number‖ₑ ^ (2 : ℕ)) ≤
      ‖number‖ₑ ^ (2 : ℕ) := by
  let weight (index : ℤ) := unitTranslateBump (value - (index : ℝ))
  have hnonneg (index : ℤ) : 0 ≤ weight index := unitTranslateBump_nonneg _
  have hnorm (index : ℤ) : ‖(weight index : ℂ)‖ₑ = ENNReal.ofReal (weight index) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]
  calc
    _ = (∑ index ∈ indices, ENNReal.ofReal (weight index) ^ (2 : ℕ)) * ‖number‖ₑ ^ (2 : ℕ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun index _ ↦ by rw [enorm_mul, mul_pow, hnorm]
    _ ≤ 1 * ‖number‖ₑ ^ (2 : ℕ) := by
      gcongr
      calc
        _ ≤ ∑ index ∈ indices, ENNReal.ofReal (weight index) := by
          apply Finset.sum_le_sum
          intro index _
          rw [← ENNReal.ofReal_pow (hnonneg index)]
          have hu : weight index ≤ 1 := unitTranslateBump_le_one _
          exact ENNReal.ofReal_le_ofReal (by
            simpa only [pow_two, mul_one] using
              mul_le_mul_of_nonneg_left hu (hnonneg index))
        _ = 1 := by rw [← ENNReal.ofReal_sum_of_nonneg (fun index _ ↦ hnonneg index), hsum]; simp
    _ = _ := one_mul _

private theorem norm_sum_angular_mul_sq_le {bump : ℝ → ℝ}
    (hsupp : support bump ⊆ Icc (-2) 2) {bound : ℝ} (hbound : ∀ value, |bump value| ≤ bound)
    (indices : Finset ℤ) (value : ℝ) (fn : ℤ → ℂ) :
    ‖∑ index ∈ indices, (bump (value - (index : ℝ)) : ℂ) * fn index‖ ^ (2 : ℕ) ≤
      (5 * bound ^ (2 : ℕ)) * ∑ index ∈ indices, ‖fn index‖ ^ (2 : ℕ) := by
  classical
  let active := indices.filter fun index : ℤ ↦ bump (value - (index : ℝ)) ≠ 0
  have hcard : active.card ≤ 5 := card_filter_sub_ne_zero_le hsupp value indices
  have hfilter : (∑ index ∈ active, (bump (value - (index : ℝ)) : ℂ) * fn index) =
      ∑ index ∈ indices, (bump (value - (index : ℝ)) : ℂ) * fn index := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro index _
    by_cases hindex : bump (value - (index : ℝ)) = 0 <;> simp [hindex]
  rw [← hfilter]
  calc
    _ ≤ (∑ index ∈ active, |bump (value - (index : ℝ))| * ‖fn index‖) ^ (2 : ℕ) := by
      gcongr
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
        norm_sum_le active (fun index : ℤ ↦ (bump (value - (index : ℝ)) : ℂ) * fn index)
    _ ≤ (∑ index ∈ active, |bump (value - (index : ℝ))| ^ (2 : ℕ)) *
        ∑ index ∈ active, ‖fn index‖ ^ (2 : ℕ) :=
      Finset.sum_mul_sq_le_sq_mul_sq active (fun index ↦ |bump (value - (index : ℝ))|)
        (fun index ↦ ‖fn index‖)
    _ ≤ _ := by
      apply mul_le_mul
      · calc
          _ ≤ ∑ _index ∈ active, bound ^ (2 : ℕ) := by
            exact Finset.sum_le_sum fun index _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hbound _) _
          _ = (active.card : ℝ) * bound ^ (2 : ℕ) := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ sq_nonneg _
      · positivity
      · positivity

private theorem eLpNorm_sum_angular_mul_sq_le {bump : ℝ → ℝ}
    (hsupp : support bump ⊆ Icc (-2) 2) (hmeas : Measurable bump) {bound : ℝ}
    (hbound : ∀ value, |bump value| ≤ bound) (indices : Finset ℤ) (scale : ℝ)
    {fn : ℤ → Plane → ℂ} (hfn : ∀ index ∈ indices, MemLp (fn index) 2 volume) :
    eLpNorm (fun point ↦ ∑ index ∈ indices, (bump (angularArgument scale index point) : ℂ) *
        fn index point) 2 volume ^ (2 : ℕ) ≤
      ENNReal.ofReal (5 * bound ^ (2 : ℕ)) *
        ∑ index ∈ indices, eLpNorm (fn index) 2 volume ^ (2 : ℕ) := by
  have hsum := memLp_finsetSum indices fun index hi ↦
    memLp_angular_mul (hfn index hi) hmeas hbound scale index
  rw [← lintegral_sq_enorm_eq_eLpNorm_sq hsum.aestronglyMeasurable,
    sum_eLpNorm_sq_eq_lintegral indices hfn, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro point
  have hlocal := norm_sum_angular_mul_sq_le hsupp hbound indices
    (scale * (point.1 / point.2)) (fun index ↦ fn index point)
  simpa only [angularArgument, ENNReal.ofReal_mul (by positivity : 0 ≤ 5 * bound ^ (2 : ℕ)),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm] using ENNReal.ofReal_le_ofReal hlocal

private theorem exists_angular_strip_recombination {bump : ℝ → ℝ}
    (hmeas : Measurable bump) (hsupp : support bump ⊆ Icc (-2) 2)
    {bound scale radius : ℝ} (hbound : ∀ value, |bump value| ≤ bound)
    (hscale : 1 ≤ scale) (hradius : 0 ≤ radius) (indices : Finset ℤ) {piece : ℤ → Plane → ℂ}
    (hpiece : ∀ index ∈ indices, MemLp (piece index) 2 volume) :
    ∃ localRight : (ℤ × ℤ) → Plane → ℂ,
      (∀ gridPoint : ℤ × ℤ, ∃ localSpectrum : ℤ → Plane → ℂ,
        (∀ index ∈ indices,
          HasPlanarSpectrum
            ((shearedGridStrip ((index : ℝ) / scale) scale radius gridPoint).indicator
              (piece index)) (localSpectrum index)) ∧
        HasPlanarSpectrum (localRight gridPoint) (fun point ↦ ∑ index ∈ indices,
          (bump (angularArgument scale index point) : ℂ) * localSpectrum index point)) ∧
      ∀ grid : Finset (ℤ × ℤ),
        (∑ gridPoint ∈ grid, eLpNorm (localRight gridPoint) 2 volume ^ (2 : ℕ)) ≤
          (ENNReal.ofReal (5 * bound ^ (2 : ℕ)) * ENNReal.ofReal ((2 * radius + 1) ^ (2 : ℕ))) *
            ENNReal.ofReal scale * ∑ index ∈ indices, eLpNorm (piece index) 2 volume ^ (2 : ℕ) := by
  classical
  let restrict (gridPoint : ℤ × ℤ) (index : ℤ) :=
    (shearedGridStrip ((index : ℝ) / scale) scale radius gridPoint).indicator (piece index)
  have hs (gridPoint : ℤ × ℤ) (index : ℤ) (hi : index ∈ indices) :
      ∃ spectrum, HasPlanarSpectrum (restrict gridPoint index) spectrum :=
    exists_hasPlanarSpectrum <| (hpiece index hi).indicator
      (isClosed_shearedGridStrip ((index : ℝ) / scale) scale radius gridPoint).measurableSet
  let spectrum (gridPoint : ℤ × ℤ) (index : ℤ) :=
    if hi : index ∈ indices then (hs gridPoint index hi).choose else 0
  have hspec (gridPoint : ℤ × ℤ) (index : ℤ) (hi : index ∈ indices) :
      HasPlanarSpectrum (restrict gridPoint index) (spectrum gridPoint index) := by
    simpa only [spectrum, dite_eq_left hi] using (hs gridPoint index hi).choose_spec
  have hmem (gridPoint : ℤ × ℤ) (index : ℤ) (hi : index ∈ indices) :
      MemLp (spectrum gridPoint index) 2 volume :=
    (hspec gridPoint index hi).memLp_spectrum
  let density (gridPoint : ℤ × ℤ) (point : Plane) := ∑ index ∈ indices,
    (bump (angularArgument scale index point) : ℂ) * spectrum gridPoint index point
  have hlocal (gridPoint : ℤ × ℤ) : ∃ fn : Plane → ℂ,
      MemLp fn 2 volume ∧ HasPlanarSpectrum fn (density gridPoint) :=
    exists_hasPlanarSpectrum_of_memLp (memLp_finsetSum indices fun index hi ↦
      memLp_angular_mul (hmem gridPoint index hi) hmeas hbound scale index)
  let localRight (gridPoint : ℤ × ℤ) := (hlocal gridPoint).choose
  have hlocalSpec (gridPoint : ℤ × ℤ) :
      HasPlanarSpectrum (localRight gridPoint) (density gridPoint) :=
    (hlocal gridPoint).choose_spec.2
  refine ⟨localRight, fun gridPoint ↦ ⟨spectrum gridPoint, hspec gridPoint, hlocalSpec gridPoint⟩,
    fun grid ↦ ?_⟩
  let factor := ENNReal.ofReal (5 * bound ^ (2 : ℕ))
  calc
    _ ≤ ∑ gridPoint ∈ grid, factor *
        ∑ index ∈ indices, eLpNorm (restrict gridPoint index) 2 volume ^ (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro gridPoint _
      rw [(hlocalSpec gridPoint).eLpNorm_eq]
      have hestimate := eLpNorm_sum_angular_mul_sq_le hsupp hmeas hbound indices scale
        (hmem gridPoint)
      rwa [Finset.sum_congr rfl (fun index hi ↦ by rw [← (hspec gridPoint index hi).eLpNorm_eq])]
        at hestimate
    _ = factor * ∑ index ∈ indices,
        ∑ gridPoint ∈ grid, eLpNorm (restrict gridPoint index) 2 volume ^ (2 : ℕ) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ factor * ∑ index ∈ indices, ENNReal.ofReal ((2 * radius + 1) ^ 2 * scale) *
        eLpNorm (piece index) 2 volume ^ (2 : ℕ) := by
      gcongr with index hi
      exact sum_eLpNorm_indicator_shearedGridStrip_sq_le (hpiece index hi).aestronglyMeasurable
        ((index : ℝ) / scale) hscale hradius grid
    _ = _ := by rw [← Finset.mul_sum, ENNReal.ofReal_mul (sq_nonneg _), ← mul_assoc, ← mul_assoc]

theorem exists_angular_localization_square_sum (upper radius : ℝ) (hradius : 1 ≤ radius)
    {bump : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ bump) (hsupp : tsupport bump ⊆ Icc (-2) 2) :
      ∃ constant : ℝ≥0∞, constant < ⊤ ∧
        ∀ (scale : ℝ), 1 ≤ scale →
          ∃ indices : Finset ℤ, (indices.card : ℝ≥0∞) ≤ constant * ENNReal.ofReal scale ∧
            (∀ index ∈ indices, (index : ℝ) / scale ∈ Icc (-2) (max upper 1 + 2)) ∧
            ∀ {input spectrum : Plane → ℂ}, HasPlanarSpectrum input spectrum →
              (∀ᵐ point ∂volume, point.1 / point.2 ∉ Icc (-1 / 4) (upper - 3 / 4) →
                spectrum point = 0) →
              ∃ (piece : ℤ → Plane → ℂ) (localRight : (ℤ × ℤ) → Plane → ℂ),
                (∀ index ∈ indices, MemLp (piece index) 2 volume ∧
                  HasPlanarSpectrum (piece index) (fun point ↦
                    (unitTranslateBump (scale * (point.1 / point.2) - (index : ℝ)) : ℂ) *
                      spectrum point)) ∧
                (input =ᵐ[volume] fun line ↦ ∑ index ∈ indices, piece index line) ∧
                (spectrum =ᵐ[volume] fun point ↦ ∑ index ∈ indices,
                  (unitTranslateBump (scale * (point.1 / point.2) - (index : ℝ)) : ℂ) *
                    spectrum point) ∧
                (∑ index ∈ indices, eLpNorm (piece index) 2 volume ^ (2 : ℕ)) ≤
                  constant * eLpNorm input 2 volume ^ (2 : ℕ) ∧
                (∀ gridPoint : ℤ × ℤ, ∃ localSpectrum : ℤ → Plane → ℂ,
                  (∀ index ∈ indices,
                    HasPlanarSpectrum
                      ((shearedGridStrip ((index : ℝ) / scale) scale radius gridPoint).indicator
                        (piece index)) (localSpectrum index)) ∧
                  HasPlanarSpectrum (localRight gridPoint) (fun point ↦ ∑ index ∈ indices,
                    (bump (scale * (point.1 / point.2) - (index : ℝ)) : ℂ) *
                      localSpectrum index point)) ∧
                ∀ grid : Finset (ℤ × ℤ),
                  (∑ gridPoint ∈ grid, eLpNorm (localRight gridPoint) 2 volume ^ (2 : ℕ)) ≤
                    constant * ENNReal.ofReal scale * eLpNorm input 2 volume ^ (2 : ℕ) := by
  classical
  have hsupp' := (subset_tsupport bump).trans hsupp
  obtain ⟨bound, hbound⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).bddAbove_image
    hsmooth.continuous.abs.continuousOn
  have hbump (value : ℝ) : |bump value| ≤ max bound 0 := by
    by_cases hvalue : value ∈ support bump
    · exact (hbound (mem_image_of_mem _ (hsupp' hvalue))).trans (le_max_left _ _)
    · simp [notMem_support.mp hvalue]
  let count := ENNReal.ofReal (max (upper + 3 / 2) 1 + 1)
  let overlap := ENNReal.ofReal (5 * (max bound 0) ^ (2 : ℕ)) *
    ENNReal.ofReal ((2 * radius + 1) ^ (2 : ℕ))
  let constant := max 1 (max count overlap)
  have hcount : count ≤ constant := (le_max_left count overlap).trans (le_max_right _ _)
  have hoverlap : overlap ≤ constant := (le_max_right count overlap).trans (le_max_right _ _)
  have hconstant : constant < ⊤ := by
    simp [constant, count, overlap, ENNReal.mul_lt_top]
  refine ⟨constant, hconstant, fun scale hscale ↦ ?_⟩
  obtain ⟨indices, hcard, hcenters, hpartition⟩ :=
    exists_finset_sum_unitTranslateBump_eq_one_on_band upper hscale
  refine ⟨indices, ?_, hcenters, fun hplanar hsupported ↦ ?_⟩
  · rw [← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_le_ofReal hcard).trans (by
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_left hcount _)
  rename_i input spectrum
  have hspectrum := hplanar.memLp_spectrum
  let density (index : ℤ) (point : Plane) :=
    (unitTranslateBump (angularArgument scale index point) : ℂ) * spectrum point
  have hmem (index : ℤ) : MemLp (density index) 2 volume :=
    memLp_angular_mul hspectrum continuous_unitTranslateBump.measurable
      (fun value ↦ by
        rw [abs_of_nonneg (unitTranslateBump_nonneg _)]
        exact unitTranslateBump_le_one value) scale index
  choose piece hpiece hpieceSpec using fun index ↦ exists_hasPlanarSpectrum_of_memLp (hmem index)
  have hsum : spectrum =ᵐ[volume] fun point ↦ ∑ index ∈ indices, density index point := by
    filter_upwards [hsupported] with point hpoint
    by_cases hratio : point.1 / point.2 ∈ Icc (-1 / 4) (upper - 3 / 4)
    · simp only [density, angularArgument, ← Finset.sum_mul, ← Complex.ofReal_sum,
        hpartition _ hratio,
        Complex.ofReal_one, one_mul]
    · simp [density, hpoint hratio]
  have henergy : (∑ index ∈ indices, eLpNorm (piece index) 2 volume ^ (2 : ℕ)) ≤
      eLpNorm input 2 volume ^ (2 : ℕ) := by
    rw [Finset.sum_congr rfl (fun index _ ↦ by rw [(hpieceSpec index).eLpNorm_eq]),
      sum_eLpNorm_sq_eq_lintegral indices (fun index _ ↦ hmem index), hplanar.eLpNorm_eq,
      ← lintegral_sq_enorm_eq_eLpNorm_sq hspectrum.aestronglyMeasurable]
    apply lintegral_mono_ae
    filter_upwards [hsupported] with point hpoint
    by_cases hratio : point.1 / point.2 ∈ Icc (-1 / 4) (upper - 3 / 4)
    · exact sum_enorm_sq_unitTranslateBump_mul_le indices _ _ (hpartition _ hratio)
    · simp [density, hpoint hratio]
  obtain ⟨localRight, hlocal, hstrip⟩ :=
    exists_angular_strip_recombination hsmooth.continuous.measurable
      hsupp' hbump hscale (zero_le_one.trans hradius) indices (fun index _ ↦ hpiece index)
  refine ⟨piece, localRight, fun index _ ↦ ⟨hpiece index, hpieceSpec index⟩,
    hplanar.ae_eq_finsetSum (fun index _ ↦ hpieceSpec index) hsum, hsum, ?_, hlocal,
    fun grid ↦ ?_⟩
  · have hone' : (1 : ℝ≥0∞) ≤ constant := le_max_left _ _
    calc
      _ ≤ eLpNorm input 2 volume ^ (2 : ℕ) := henergy
      _ = 1 * eLpNorm input 2 volume ^ (2 : ℕ) := (one_mul _).symm
      _ ≤ _ := by gcongr
  · exact (hstrip grid).trans (by gcongr)

theorem exists_hasPlanarSpectrum_indicator_shearBandCutoff (upper : ℝ)
    {right rightSpectrum : Plane → ℂ} (hright : HasPlanarSpectrum right rightSpectrum)
    {angular vertical : ℝ → ℝ}
    (hangular : tsupport angular ⊆ Icc (-1 / 4) (upper - 3 / 4)) :
    ∃ localized spectrum : Plane → ℂ, MemLp localized 2 volume ∧
      HasPlanarSpectrum localized spectrum ∧ eLpNorm localized 2 volume ≤ eLpNorm right 2 volume ∧
      (∀ point : Plane, point.1 / point.2 ∉ Icc (-1 / 4) (upper - 3 / 4) → spectrum point = 0) ∧
      ∀ radius point,
        shearBandCutoff angular vertical 0 radius point * spectrum point =
          shearBandCutoff angular vertical 0 radius point * rightSpectrum point := by
  let region : Set Plane := {point | point.1 / point.2 ∈ Icc (-1 / 4) (upper - 3 / 4)}
  have hmeas : MeasurableSet region :=
    (measurable_fst.div measurable_snd) isClosed_Icc.measurableSet
  let spectrum := region.indicator rightSpectrum
  have hmem : MemLp spectrum 2 volume := hright.memLp_spectrum.indicator hmeas
  obtain ⟨localized, hlocal, hplanar⟩ := exists_hasPlanarSpectrum_of_memLp hmem
  refine ⟨localized, spectrum, hlocal, hplanar, ?_, ?_, ?_⟩
  · rw [hplanar.eLpNorm_eq, hright.eLpNorm_eq]
    exact eLpNorm_indicator_le _
  · intro point houtside
    exact Set.indicator_of_notMem (show point ∉ region from houtside) _
  · intro radius point
    by_cases hpoint : point ∈ region
    · rw [show spectrum point = rightSpectrum point from Set.indicator_of_mem hpoint _]
    · have hzero : angular (point.1 / point.2) = 0 :=
        notMem_support.mp fun hmem ↦ hpoint (hangular (subset_tsupport _ hmem))
      simp [shearBandCutoff, hzero]

theorem exists_hasPlanarSpectrum_phasedShearConvolution_shearBandCutoff
    (upper : ℝ) {leftAngular rightAngular vertical : ℝ → ℝ}
    (hleft : ContDiff ℝ ∞ leftAngular) (hright : ContDiff ℝ ∞ rightAngular)
    (hvertical : ContDiff ℝ ∞ vertical)
    (hleftSupp : tsupport leftAngular ⊆ Icc (-upper - 1 / 4) (-3 / 4))
    (hrightSupp : tsupport rightAngular ⊆ Icc (-1 / 4) (upper - 3 / 4))
    (hverticalSupp : tsupport vertical ⊆ {freq | |freq| ∈ Icc (1 / 4) 4}) :
    ∃ constant : ℝ≥0∞, constant < ⊤ ∧
      ∀ (high low : ℝ), 1 ≤ low → low ≤ high → 64 < high / low →
        ∀ (phase : Fin 3), phase ≠ 2 →
          ∀ {left right leftSpectrum rightSpectrum : Plane → ℂ},
            HasPlanarSpectrum left leftSpectrum → HasPlanarSpectrum right rightSpectrum →
            ∃ output : Plane → ℂ,
              HasPlanarSpectrum output
                (phasedShearConvolution phase (shearBandCutoff leftAngular vertical 0 high)
                  (shearBandCutoff rightAngular vertical 0 low) leftSpectrum rightSpectrum) ∧
              eLpNorm output 2 volume ≤ constant * ENNReal.ofReal (low ^ (5 / 6 : ℝ)) *
                eLpNorm left 2 volume * eLpNorm right 2 volume := by
  obtain ⟨constant, hconstant, hestimate⟩ :=
    eLpNorm_phasedShearConvolution_shearBandCutoff_le upper hleft hright hvertical hleftSupp
      hrightSupp hverticalSupp
  refine ⟨constant, hconstant, ?_⟩
  intro high low hlow hhigh hscale phase hphase left right leftSpectrum rightSpectrum hl hr
  let freqOutput := phasedShearConvolution phase (shearBandCutoff leftAngular vertical 0 high)
    (shearBandCutoff rightAngular vertical 0 low) leftSpectrum rightSpectrum
  have hleftMem := hl.memLp_spectrum
  have hrightMem := hr.memLp_spectrum
  have hfreq : eLpNorm freqOutput 2 volume ≤ constant * ENNReal.ofReal (low ^ (5 / 6 : ℝ)) *
      eLpNorm leftSpectrum 2 volume * eLpNorm rightSpectrum 2 volume := by
    simpa only [freqOutput, ite_eq_right (not_le_of_gt hscale), ite_eq_right hphase] using
      hestimate high low hlow hhigh phase leftSpectrum rightSpectrum hleftMem hrightMem
  have hfinite : eLpNorm freqOutput 2 volume < ⊤ := hfreq.trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hconstant ENNReal.ofReal_lt_top)
      hleftMem.eLpNorm_lt_top) hrightMem.eLpNorm_lt_top
  have hsymbol := (hasCompactSupport_contDiff_phasedShearSymbol_of_bandCutoffs (center := 0) phase
    (zero_lt_one.trans_le (hlow.trans hhigh)) (zero_lt_one.trans_le hlow) hleft hright hvertical
    hleftSupp hrightSupp hverticalSupp).2
  have hmeas : AEStronglyMeasurable freqOutput volume :=
    aestronglyMeasurable_phasedShearConvolution hsymbol.continuous.aestronglyMeasurable
      hleftMem.aestronglyMeasurable hrightMem.aestronglyMeasurable
  obtain ⟨output, -, houtput⟩ := exists_hasPlanarSpectrum_of_memLp
    (⟨hmeas, hfinite⟩ : MemLp freqOutput 2 volume)
  refine ⟨output, houtput, ?_⟩
  rwa [houtput.eLpNorm_eq, hl.eLpNorm_eq, hr.eLpNorm_eq]

end Erdos352
