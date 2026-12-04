module

public import Erdos352.Analysis.Integration.DyadicIntervals
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

public section

open scoped ENNReal Function
open MeasureTheory Set

namespace Erdos352

private lemma measure_prod_inter_lt_add_self {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {key : α → ℝ} (hkey : Measurable key)
    (hfiber : ∀ value, μ (key ⁻¹' {value}) = 0) {region : Set α} (hregion : MeasurableSet region) :
    let ordered := μ.prod μ ((region ×ˢ region) ∩ {pair : α × α | key pair.1 < key pair.2})
    ordered + ordered = μ region * μ region := by
  let ascending : Set (α × α) := (region ×ˢ region) ∩ {pair | key pair.1 < key pair.2}
  let descending : Set (α × α) := (region ×ˢ region) ∩ {pair | key pair.2 < key pair.1}
  let ties : Set (α × α) := {pair | key pair.1 = key pair.2}
  change μ.prod μ ascending + μ.prod μ ascending = μ region * μ region
  have hasc : MeasurableSet ascending :=
    (hregion.prod hregion).inter (measurableSet_lt (hkey.comp measurable_fst)
      (hkey.comp measurable_snd))
  have htie : μ.prod μ ties = 0 := by
    apply Measure.measure_prod_null_of_ae_null (s := ties)
      (measurableSet_eq_fun (hkey.comp measurable_fst) (hkey.comp measurable_snd))
    refine ae_of_all _ fun point ↦ ?_
    have hpre : Prod.mk point ⁻¹' ties = key ⁻¹' {key point} := by
      ext other
      exact eq_comm
    change μ (Prod.mk point ⁻¹' ties) = 0
    rw [hpre, hfiber]
  have hswap : Prod.swap ⁻¹' ascending = descending := by
    ext pair
    change (pair.2 ∈ region ∧ pair.1 ∈ region) ∧ key pair.2 < key pair.1 ↔
      (pair.1 ∈ region ∧ pair.2 ∈ region) ∧ key pair.2 < key pair.1
    exact and_congr and_comm Iff.rfl
  have hmeasure : μ.prod μ descending = μ.prod μ ascending := by
    rw [← hswap]
    exact Measure.measurePreserving_swap.measure_preimage hasc.nullMeasurableSet
  have hdisj : Disjoint ascending descending := by
    refine Set.disjoint_left.mpr fun pair hfirst hsecond ↦ ?_
    have hlt : key pair.1 < key pair.2 := hfirst.2
    have hgt : key pair.2 < key pair.1 := hsecond.2
    exact lt_asymm hlt hgt
  have hsubset : ascending ∪ descending ⊆ region ×ˢ region := by
    rintro pair (hpair | hpair) <;> exact hpair.1
  have hnull : μ.prod μ ((region ×ˢ region) \ (ascending ∪ descending)) = 0 := by
    refine measure_mono_null (fun pair hpair ↦ ?_) htie
    rcases lt_trichotomy (key pair.1) (key pair.2) with hlt | heq | hgt
    · exact (hpair.2 (Or.inl ⟨hpair.1, hlt⟩)).elim
    · exact heq
    · exact (hpair.2 (Or.inr ⟨hpair.1, hgt⟩)).elim
  calc
    μ.prod μ ascending + μ.prod μ ascending = μ.prod μ ascending + μ.prod μ descending :=
      congrArg (μ.prod μ ascending + ·) hmeasure.symm
    _ = μ.prod μ (ascending ∪ descending) := (measure_union' hdisj hasc).symm
    _ = μ.prod μ (region ×ˢ region) := measure_eq_measure_of_null_sdiff hsubset hnull
    _ = μ region * μ region := Measure.prod_prod _ _

theorem tsum_volume_inter_dyadicInterval_prod {region : Set (ℝ × ℝ)}
    (hregion : MeasurableSet region) :
    (∑' indices : {pair : ℤ × ℤ × ℤ // IsSeparatedDyadicPair pair.2.1 pair.2.2},
      volume (region ∩ Prod.fst ⁻¹' dyadicInterval indices.val.1 indices.val.2.1) *
      volume (region ∩ Prod.fst ⁻¹' dyadicInterval indices.val.1 indices.val.2.2)) =
      volume ((region ×ˢ region) ∩ {pair : (ℝ × ℝ) × (ℝ × ℝ) | pair.1.1 < pair.2.1}) := by
  let left (indices : ℤ × ℤ × ℤ) := region ∩ Prod.fst ⁻¹' dyadicInterval indices.1 indices.2.1
  let right (indices : ℤ × ℤ × ℤ) := region ∩ Prod.fst ⁻¹' dyadicInterval indices.1 indices.2.2
  let pieces (indices : {pair : ℤ × ℤ × ℤ // IsSeparatedDyadicPair pair.2.1 pair.2.2}) :=
    left indices.val ×ˢ right indices.val
  let ordered := (region ×ˢ region) ∩ {pair : (ℝ × ℝ) × (ℝ × ℝ) | pair.1.1 < pair.2.1}
  have hpartition : ∀ pair ∈ ordered, ∃! indices, pair ∈ pieces indices := by
    intro pair hpair
    obtain ⟨indices, hindices, hunique⟩ := existsUnique_mem_dyadicInterval_pair hpair.2
    refine ⟨⟨indices, hindices.1⟩, ⟨⟨hpair.1.1, hindices.2.1⟩, hpair.1.2, hindices.2.2⟩, ?_⟩
    intro other hother
    exact Subtype.ext (hunique other.val ⟨other.property, hother.1.2, hother.2.2⟩)
  have hsub (indices : {pair : ℤ × ℤ × ℤ // IsSeparatedDyadicPair pair.2.1 pair.2.2}) :
      pieces indices ⊆ ordered := by
    intro pair hpair
    have hgap := isSeparated_dyadicInterval_pair indices.property indices.val.1
      hpair.1.2 hpair.2.2
    exact ⟨⟨hpair.1.1, hpair.2.1⟩, sub_pos.mp ((zpow_pos two_pos _).trans_le hgap.1)⟩
  have hcover : (⋃ indices, pieces indices) = ordered := by
    refine subset_antisymm (iUnion_subset hsub) fun pair hpair ↦ ?_
    obtain ⟨indices, hmem, -⟩ := hpartition pair hpair
    exact mem_iUnion.mpr ⟨indices, hmem⟩
  have hdisj : Pairwise (Disjoint on pieces) := by
    intro first second hne
    refine Set.disjoint_left.mpr fun pair hfirst hsecond ↦ ?_
    obtain ⟨indices, -, hunique⟩ := hpartition pair (hsub first hfirst)
    exact hne ((hunique first hfirst).trans (hunique second hsecond).symm)
  have hmeasurable scale index : MeasurableSet (dyadicInterval scale index) := measurableSet_Ico
  change _ = volume ordered
  rw [← hcover, measure_iUnion hdisj]
  · exact tsum_congr fun indices ↦ (Measure.prod_prod (left indices.val) (right indices.val)).symm
  · exact fun indices ↦ (hregion.inter ((hmeasurable _ _).preimage measurable_fst)).prod
      (hregion.inter ((hmeasurable _ _).preimage measurable_fst))

theorem two_mul_tsum_volume_inter_dyadicInterval_prod {region : Set (ℝ × ℝ)}
    (hregion : MeasurableSet region) :
    2 * (∑' indices : {pair : ℤ × ℤ × ℤ // IsSeparatedDyadicPair pair.2.1 pair.2.2},
      volume (region ∩ Prod.fst ⁻¹' dyadicInterval indices.val.1 indices.val.2.1) *
      volume (region ∩ Prod.fst ⁻¹' dyadicInterval indices.val.1 indices.val.2.2)) =
      volume region * volume region := by
  rw [tsum_volume_inter_dyadicInterval_prod hregion, two_mul]
  apply measure_prod_inter_lt_add_self measurable_fst ?_ hregion
  intro value
  rw [← Set.prod_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

theorem tsum_rpow_mul_rpow_of_isSeparatedDyadicPair_le (energy : ℤ → ℤ → ℝ≥0∞) :
    (∑' pair : {pair : ℤ × ℤ × ℤ // IsSeparatedDyadicPair pair.2.1 pair.2.2},
      (energy pair.val.1 pair.val.2.1).rpow (1 / 2) *
        (energy pair.val.1 pair.val.2.2).rpow (1 / 2)) ≤
      2 * ∑' scale : ℤ, ∑' index : ℤ, energy scale index := by
  let S : Set (ℤ × ℤ × ℤ) := {pair | IsSeparatedDyadicPair pair.2.1 pair.2.2}
  calc
    (∑' pair : {pair : ℤ × ℤ × ℤ // IsSeparatedDyadicPair pair.2.1 pair.2.2},
        (energy pair.val.1 pair.val.2.1).rpow (1 / 2) *
          (energy pair.val.1 pair.val.2.2).rpow (1 / 2))
        = ∑' pair : ℤ × ℤ × ℤ, if IsSeparatedDyadicPair pair.2.1 pair.2.2 then
            (energy pair.1 pair.2.1).rpow (1 / 2) *
              (energy pair.1 pair.2.2).rpow (1 / 2) else 0 := by
          change (∑' pair : S,
            (energy pair.val.1 pair.val.2.1).rpow (1 / 2) *
              (energy pair.val.1 pair.val.2.2).rpow (1 / 2)) = _
          rw [tsum_subtype S fun pair ↦
            (energy pair.1 pair.2.1).rpow (1 / 2) *
              (energy pair.1 pair.2.2).rpow (1 / 2)]
          refine tsum_congr fun pair ↦ ?_
          by_cases hpair : IsSeparatedDyadicPair pair.2.1 pair.2.2
          · rw [indicator_of_mem (show pair ∈ S from hpair), ite_eq_left hpair]
          · rw [indicator_of_notMem (show pair ∉ S from hpair), ite_eq_right hpair]
    _ = ∑' scale : ℤ, ∑' pair : ℤ × ℤ, if IsSeparatedDyadicPair pair.1 pair.2 then
          (energy scale pair.1).rpow (1 / 2) *
            (energy scale pair.2).rpow (1 / 2) else 0 :=
        ENNReal.tsum_prod (f := fun scale (pair : ℤ × ℤ) ↦
          if IsSeparatedDyadicPair pair.1 pair.2 then
            (energy scale pair.1).rpow (1 / 2) *
              (energy scale pair.2).rpow (1 / 2) else 0)
    _ ≤ ∑' scale : ℤ, 2 * ∑' index : ℤ, energy scale index :=
        ENNReal.tsum_le_tsum fun scale ↦
          tsum_ite_rpow_mul_rpow_of_isSeparatedDyadicPair_le (energy scale)
    _ = 2 * ∑' scale : ℤ, ∑' index : ℤ, energy scale index := ENNReal.tsum_mul_left

end Erdos352
