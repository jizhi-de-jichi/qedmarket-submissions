import Conjectures.ErdosPinnedDistanceHullProportion
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A finite configuration can be put in a generic orthogonal frame without changing its
circle multiplicities, irregular-sample count, exceptional pairs, or sampled hull sizes. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset Set
noncomputable section
open Classical

def turn (t : ℝ) : Plane ≃ₗᵢ[ℝ] Plane := by
  let r := Real.sqrt (1+t^2)
  have hpos : 0 < 1+t^2 := by positivity
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr₂ : r^2=1+t^2 := Real.sq_sqrt hpos.le
  let f : Plane →ₗ[ℝ] Plane := {
    toFun := fun p => WithLp.toLp 2 ![(p 0+t*p 1)/r,(p 1-t*p 0)/r]
    map_add' := by
      intro a b
      apply PiLp.ext; intro i; fin_cases i <;>
        simp [PiLp.add_apply] <;> ring
    map_smul' := by
      intro c a
      apply PiLp.ext; intro i; fin_cases i <;>
        simp [PiLp.smul_apply,smul_eq_mul] <;> ring }
  let g : Plane →ₗᵢ[ℝ] Plane := { f with
    norm_map' := by
      intro p
      apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
      simp [f,Real.norm_eq_abs]
      field_simp
      simp only [sq_abs,hr₂]
      ring }
  exact g.toLinearIsometryEquiv rfl

theorem turn_apply₀ (t : ℝ) (p : Plane) : turn t p 0=(p 0+t*p 1)/Real.sqrt (1+t^2) := rfl
theorem turn_apply₁ (t : ℝ) (p : Plane) : turn t p 1=(p 1-t*p 0)/Real.sqrt (1+t^2) := rfl

abbrev transform (e : Plane ≃ₗᵢ[ℝ] Plane) (P : Finset Plane) := P.map e.toEquiv.toEmbedding

theorem generic_frame (P : Finset Plane) : ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (K : ℝ),
    (∀ p ∈ transform e P, -K ≤ p 1 ∧ p 1 ≤ K) ∧
    Set.InjOn (fun p : Plane => p 0) (transform e P : Set Plane) ∧
    Set.InjOn (fun p : Plane => p 1) (transform e P : Set Plane) := by
  let T := (P ×ˢ P).biUnion (fun ab =>
    {-(ab.1 0-ab.2 0)/(ab.1 1-ab.2 1),(ab.1 1-ab.2 1)/(ab.1 0-ab.2 0)})
  obtain ⟨t,ht⟩ := T.exists_notMem
  let e := turn t
  let Q := transform e P
  let K := ∑ p ∈ Q, |p 1|
  have h (p q : Plane) (hp : p ∈ P) (hq : q ∈ P) :
      t ≠ -(p 0-q 0)/(p 1-q 1) ∧ t ≠ (p 1-q 1)/(p 0-q 0) := by
    have hh : ∀ u ∈ ({-(p 0-q 0)/(p 1-q 1),(p 1-q 1)/(p 0-q 0)} : Finset ℝ), u ∈ T :=
      fun _ hu => mem_biUnion.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,hu⟩
    exact ⟨fun he => ht (he ▸ hh _ (by simp)),fun he => ht (he ▸ hh _ (by simp))⟩
  have hs : Real.sqrt (1+t^2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨e,K,fun p hp => ?_,?_,?_⟩
  · have hx : |p 1| ≤ K := single_le_sum (f := fun q : Plane => |q 1|) (fun _ _ => abs_nonneg _) hp
    exact abs_le.mp hx
  · intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hb
    intro he
    change (p 0+t*p 1)/Real.sqrt (1+t^2) = (q 0+t*q 1)/Real.sqrt (1+t^2) at he
    have H := (div_left_inj' hs).mp he
    have h₁ : p 1 = q 1 := by
      by_contra hne
      exact (h p q hp hq).1 ((eq_div_iff (sub_ne_zero.mpr hne)).mpr (by linarith))
    have h₀ : p 0 = q 0 := by rw [h₁] at H; linarith
    have hh : p=q := by apply PiLp.ext; intro i; fin_cases i <;> assumption
    rw [hh]
  · intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hb
    intro he
    change (p 1-t*p 0)/Real.sqrt (1+t^2) = (q 1-t*q 0)/Real.sqrt (1+t^2) at he
    have H := (div_left_inj' hs).mp he
    have h₀ : p 0 = q 0 := by
      by_contra hne
      exact (h p q hp hq).2 ((eq_div_iff (sub_ne_zero.mpr hne)).mpr (by linarith))
    have h₁ : p 1 = q 1 := by rw [h₀] at H; linarith
    have hh : p=q := by apply PiLp.ext; intro i; fin_cases i <;> assumption
    rw [hh]

theorem transform_hull (e : Plane ≃ₗᵢ[ℝ] Plane) (P : Finset Plane) :
    hullVertices (transform e P) = transform e (hullVertices P) := by
  unfold hullVertices transform
  rw [filter_map]
  congr 1
  apply filter_congr
  intro x hx
  change e x ∈ (convexHull ℝ (P.map e.toEquiv.toEmbedding : Set Plane)).extremePoints ℝ ↔ _
  rw [coe_map]
  change e x ∈ (convexHull ℝ (e '' (P : Set Plane))).extremePoints ℝ ↔ _
  have h₁ : convexHull ℝ (e '' (P : Set Plane)) = e '' convexHull ℝ (P : Set Plane) :=
    (e.toLinearEquiv.toLinearMap.image_convexHull _).symm
  have h₂ : (e '' convexHull ℝ (P : Set Plane)).extremePoints ℝ = e '' (convexHull ℝ (P : Set Plane)).extremePoints ℝ :=
    (image_extremePoints e.toLinearEquiv _).symm
  rw [h₁,h₂]
  exact e.injective.mem_set_image

theorem transform_hull_fraction (e : Plane ≃ₗᵢ[ℝ] Plane) (P : Finset Plane) (m : ℕ) :
    hullFraction (transform e P) m = hullFraction P m := by
  simp only [hullFraction,sampleAverage,transform,powersetCard_map,sum_map,card_map]
  congr 2
  apply sum_congr rfl
  intro S _
  change ((hullVertices (transform e S)).card : ℝ) = _
  rw [transform_hull,card_map]

theorem transform_nofour (e : Plane ≃ₗᵢ[ℝ] Plane) {P : Finset Plane} (h : NoFourCocircular P) :
    NoFourCocircular (transform e P) := by
  rintro q r
  obtain ⟨u,rfl⟩ := e.surjective q
  simpa [transform,filter_map] using h u r

theorem transform_exceptional (e : Plane ≃ₗᵢ[ℝ] Plane) (P : Finset Plane) :
    exceptionalPairs (transform e P) = exceptionalPairs P := by
  have he (x : Plane) : (transform e P).erase (e x) = transform e (P.erase x) :=
    (Finset.map_erase e.toEquiv.toEmbedding P x).symm
  unfold exceptionalPairs
  rw [transform,sum_map]
  apply sum_congr rfl fun x _ => ?_
  change (∑ a ∈ (transform e P).erase (e x),
    if (fiber (transform e P) (e x) (dist (e x) a)).card = 3 then (0:ℝ) else 1) = _
  rw [he]
  unfold fiber
  rw [he]
  simp [transform,filter_map,-Finset.map_erase]

theorem transform_nothree (e : Plane ≃ₗᵢ[ℝ] Plane) (S : Finset Plane) :
    NoThreeCollinear (transform e S) ↔ NoThreeCollinear S := by
  have go (e : Plane ≃ₗᵢ[ℝ] Plane) (S : Finset Plane) (hs : NoThreeCollinear S) :
      NoThreeCollinear (transform e S) := by
    rintro _ ha _ hb _ hc
    obtain ⟨a,haS,rfl⟩ := mem_map.mp ha
    obtain ⟨b,hbS,rfl⟩ := mem_map.mp hb
    obtain ⟨c,hcS,rfl⟩ := mem_map.mp hc
    intro hab hac hbc
    have hand := hs a haS b hbS c hcS (fun h => hab (congrArg _ h)) (fun h => hac (congrArg _ h))
      (fun h => hbc (congrArg _ h))
    have hai := affineIndependent_iff_not_collinear_set.mpr hand
    have he := hai.map' e.toLinearEquiv.toAffineEquiv.toAffineMap e.injective
    apply affineIndependent_iff_not_collinear_set.mp
    convert he using 1 <;> first | rfl | (funext i; fin_cases i <;> rfl)
  constructor
  · intro h
    simpa [transform,map_map] using go e.symm (transform e S) h
  · exact go e S

theorem transform_irregular (e : Plane ≃ₗᵢ[ℝ] Plane) (P : Finset Plane) (m : ℕ) :
    (((transform e P).powersetCard m).filter (fun S => ¬NoThreeCollinear S)).card =
    ((P.powersetCard m).filter (fun S => ¬NoThreeCollinear S)).card := by
  rw [transform,powersetCard_map,filter_map,card_map]
  congr 1
  apply filter_congr
  intro S _
  exact not_congr (transform_nothree e S)

end
end HullSampling
end ErdosPinnedDistances
