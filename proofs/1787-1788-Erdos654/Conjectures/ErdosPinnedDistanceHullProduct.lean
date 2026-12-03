import Conjectures.ErdosPinnedDistanceHullChains
import Conjectures.ErdosPinnedDistanceWeakEmpirical
import Mathlib.MeasureTheory.Constructions.Pi

/-! Independent uniform sampling of site labels is integration against the product of
the empirical site laws, including when multiple labels are mapped to one value. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset MeasureTheory
open scoped ENNReal
noncomputable section
open Classical

theorem empirical_product_law {A X : Type*} [Fintype A] [Nonempty A] [MeasurableSpace X]
    (m : ℕ) (g : A → X) :
    Measure.pi (fun _ : Fin m => (empirical univ univ_nonempty g : Measure X)) =
      (empirical (univ : Finset (Fin m → A)) univ_nonempty (fun v i => g (v i)) : Measure _) := by
  apply Measure.pi_eq
  intro s hs
  rw [empirical_apply _ _ _ _ (MeasurableSet.univ_pi hs)]
  have hR : ∀ i, (empirical univ univ_nonempty g : Measure X) (s i) =
      ((univ.filter (fun a : A => g a ∈ s i)).card : ℝ≥0∞)/Fintype.card A := by
    intro i
    simpa using empirical_apply univ univ_nonempty g (s i) (hs i)
  simp_rw [hR]
  have hset : univ.filter (fun v : Fin m → A => (fun i => g (v i)) ∈ Set.univ.pi s) =
      Fintype.piFinset (fun i => univ.filter (fun a : A => g a ∈ s i)) := by
    ext v; simp
  rw [hset,Fintype.card_piFinset,Nat.cast_prod]
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_eq_mul_inv,prod_mul_distrib,
    prod_const]
  congr 1
  simpa only [ENNReal.rpow_natCast] using (ENNReal.inv_rpow (Fintype.card A) (m:ℝ)).symm

theorem independentAverage_integral {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Finset Plane) (hp : P.Nonempty) (m : ℕ) (g : Plane → X) (f : (Fin m → X) → ℝ) :
    independentAverage P m (fun v => f (fun i => g (v i))) =
      ∫ v, f v ∂(Measure.pi (fun _ : Fin m => (empirical P hp g : Measure X))) := by
  let : Nonempty P := hp.to_subtype
  have he : (empirical P hp g : Measure X) =
      (empirical (univ : Finset P) univ_nonempty (fun a => g (a : Plane)) : Measure X) := by
    apply Measure.ext
    intro B hB
    rw [empirical_apply _ _ _ _ hB,empirical_apply _ _ _ _ hB]
    simp only [card_univ,Fintype.card_coe]
    congr 2
    symm
    exact card_bij (fun a _ => (a : Plane)) (fun a ha => mem_filter.mpr ⟨a.2,(mem_filter.mp ha).2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b,(mem_filter.mp hb).1⟩,
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩,rfl⟩)
  simp_rw [he]
  rw [empirical_product_law,empirical_integral]
  simp [independentAverage]

end
end HullSampling
end ErdosPinnedDistances
