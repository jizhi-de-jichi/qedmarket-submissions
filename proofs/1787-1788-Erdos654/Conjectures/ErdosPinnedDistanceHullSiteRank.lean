import Conjectures.ErdosPinnedDistanceHullRankGrid
import Mathlib.Data.Finset.Sort

/-! Strict projection order gives an explicit equally spaced empirical rank. -/

namespace ErdosPinnedDistances.HullSampling
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
open Classical

private def imageEquiv {A : Type*} (P : Finset A) (V : A → ℝ) (hV : Set.InjOn V P) : P ≃ P.image V :=
  Equiv.ofBijective (fun x : P => (⟨V x,mem_image_of_mem V x.2⟩ : P.image V))
    ⟨fun x y h => Subtype.ext (hV x.2 y.2 (congrArg Subtype.val h)),by
      rintro ⟨y,hy⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact ⟨⟨x,hx⟩,rfl⟩⟩

private def orderLabel {A : Type*} (P : Finset A) (V : A → ℝ) (hV : Set.InjOn V P) : P ≃ Fin P.card :=
  (imageEquiv P V hV).trans ((P.image V).orderIsoOfFin (Finset.card_image_of_injOn hV)).symm.toEquiv

def siteRank {A : Type*} (P : Finset A) (V : A → ℝ) (hV : Set.InjOn V P) (x : A) : ℝ :=
  if hx : x ∈ P then (orderLabel P V hV ⟨x,hx⟩ : ℕ)/ (P.card:ℝ) else 0

theorem siteRank_le_iff {A : Type*} (P : Finset A) (V : A → ℝ) (hV : Set.InjOn V P)
    {x y : A} (hx : x ∈ P) (hy : y ∈ P) : siteRank P V hV x ≤ siteRank P V hV y ↔ V x ≤ V y := by
  have hp : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  simp only [siteRank,dite_eq_left hx,dite_eq_left hy,div_le_div_iff_of_pos_right hp,Nat.cast_le]
  change ((P.image V).orderIsoOfFin _).symm (imageEquiv P V hV ⟨x,hx⟩) ≤
    ((P.image V).orderIsoOfFin _).symm (imageEquiv P V hV ⟨y,hy⟩) ↔ _
  rw [OrderIso.le_iff_le]
  rfl

theorem siteRank_mem_unit {A : Type*} (P : Finset A) (V : A → ℝ) (hV : Set.InjOn V P)
    (x : A) : siteRank P V hV x ∈ Set.Icc 0 1 := by
  by_cases hx : x ∈ P
  · have hp : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
    simp only [siteRank,dite_eq_left hx,Set.mem_Icc]
    refine ⟨by positivity,(div_le_one hp).mpr ?_⟩
    exact_mod_cast (orderLabel P V hV ⟨x,hx⟩).isLt.le
  · simp [siteRank,hx]

theorem siteRank_empirical {A : Type*} (P : Finset A) (hp : P.Nonempty) (V : A → ℝ)
    (hV : Set.InjOn V P) : empirical P hp (siteRank P V hV) =
      empirical (range P.card) (nonempty_range_iff.mpr (card_ne_zero.mpr hp)) (fun k => (k:ℝ)/P.card) := by
  apply Subtype.ext
  apply Measure.ext
  intro B hB
  change (empirical P hp (siteRank P V hV) : Measure ℝ) B = (empirical (range P.card) (nonempty_range_iff.mpr (card_ne_zero.mpr hp)) (fun k => (k:ℝ)/P.card) : Measure ℝ) B
  rw [empirical_apply _ _ _ _ hB,empirical_apply _ _ _ _ hB,card_range]
  congr 2
  let g := orderLabel P V hV
  apply card_bij (fun x h => (g ⟨x,(mem_filter.mp h).1⟩ : ℕ))
  · intro x h
    have hx := (mem_filter.mp h).1
    exact mem_filter.mpr ⟨mem_range.mpr (g ⟨x,hx⟩).isLt,by simpa [g,siteRank,hx] using (mem_filter.mp h).2⟩
  · intro x hx y hy h
    exact congrArg Subtype.val (g.injective (Fin.ext h))
  · intro k hk
    let l : Fin P.card := ⟨k,mem_range.mp (mem_filter.mp hk).1⟩
    let x := g.symm l
    have hx : x.val ∈ P.filter (fun z => siteRank P V hV z ∈ B) := mem_filter.mpr ⟨x.2,by
      simp only [siteRank,dite_eq_left x.2]
      change ((g (g.symm l):ℕ):ℝ)/P.card ∈ B
      simpa only [Equiv.apply_symm_apply] using (mem_filter.mp hk).2⟩
    exact ⟨x.val,hx,congrArg Fin.val (g.apply_symm_apply l)⟩

theorem tendsto_siteRank {A : Type*} (P : ℕ → Finset A) (hp : ∀ k, (P k).Nonempty)
    (V : ℕ → A → ℝ) (hV : ∀ k, Set.InjOn (V k) (P k)) (hl : Tendsto (fun k => (P k).card) atTop atTop) :
    Tendsto (fun k => empirical (P k) (hp k) (siteRank (P k) (V k) (hV k))) atTop (𝓝 unitRankLaw) := by
  simp_rw [siteRank_empirical]
  exact tendsto_rank_grid _ (fun k => card_pos.mpr (hp k)) hl

end
end ErdosPinnedDistances.HullSampling
