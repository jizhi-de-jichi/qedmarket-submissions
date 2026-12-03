import Conjectures.ErdosPinnedDistanceWeakNormalize
import Conjectures.ErdosPinnedDistanceWeakEmpirical
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Push the retained sites and quadruples into the radius-three disk and compare their laws. -/

namespace ErdosPinnedDistances
open Finset MeasureTheory
open scoped ENNReal BoundedContinuousFunction
noncomputable section
open Classical

private abbrev D := ↥(Metric.closedBall (0 : Plane) 3)

private theorem normalized_sum_bound {t N M S W : ℝ} (ht : 0 ≤ 1-t)
    (hN : 0 < N) (hM : 0 < M) (hW : 0 ≤ W)
    (hmass : (1-t)*2*N^2 ≤ M) (hcounts : S ≤ 2*W) :
    (1-t)*(S/M) ≤ W/N^2 := by
  rw [← mul_div_assoc, div_le_div_iff₀ hM (sq_pos_of_pos hN)]
  calc
    (1-t)*S*N^2 ≤ (1-t)*(2*W)*N^2 := by gcongr
    _ = W*((1-t)*2*N^2) := by ring
    _ ≤ W*M := mul_le_mul_of_nonneg_left hmass hW

theorem noThree_disk_laws (hn : ¬NoThreeMeanGap) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    ∃ (s : ProbabilityMeasure D) (q : ProbabilityMeasure (Fin 4 → D)),
      (∀ᵐ z ∂(q : Measure (Fin 4 → D)),
        dist (z 0 : Plane) (z 1) = dist (z 0) (z 2) ∧
        dist (z 0 : Plane) (z 1) = dist (z 0) (z 3)) ∧
      (∀ i j : Fin 4, i ≠ j → ∀ f : (D × D) →ᵇ ℝ, (∀ z, 0 ≤ f z) →
        (1-t)*(∫ z, f (z i,z j) ∂(q : Measure (Fin 4 → D))) ≤
        ∫ z, f z ∂((s : Measure D).prod (s : Measure D))) ∧
      (∀ x : Plane, (s : Measure D) {z | dist (z : Plane) x < 1/2} ≤ (3/4 : ℝ≥0∞)) := by
  obtain ⟨P,A,o,R,hgeo,hR,hsub,hA,hQ,hcover,hsmall,hmass⟩ := crop_of_no_gap hn ht ht'
  let g (x : Plane) := R⁻¹ • (x-o)
  have gd (x y : Plane) : dist (g x) (g y) = R⁻¹ * dist x y := by
    simp [g,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos hR]
  have go : g o = 0 := by simp [g]
  let F (x : Plane) : D := if hx : x ∈ A then ⟨g x, by
    apply Metric.mem_closedBall.mpr
    rw [← go, gd, inv_mul_eq_div, div_le_iff₀ hR]
    exact hcover x hx⟩ else ⟨0, by simp⟩
  have hF {x : Plane} (hx : x ∈ A) : (F x : Plane) = g x := by simp [F,hx]
  let G (q : SamplePoint) (i : Fin 4) := F (sampleCoord q i)
  refine ⟨empirical A hA F, empirical _ hQ G, ?_, ?_, ?_⟩
  · apply empirical_ae
    intro q hq
    have hm := (mem_filter.mp hq).2
    have hgood : GoodTriple P q.1 q.2.1 q.2.2.1 q.2.2.2 := (mem_filter.mp (mem_filter.mp hq).1).2
    obtain ⟨h₁,h₂⟩ := hgood.equal_distances
    dsimp only [G]
    simp only [Subtype.dist_eq]
    rw [hF (hm 0),hF (hm 1),hF (hm 2),hF (hm 3),gd,gd,gd]
    exact ⟨congrArg (R⁻¹ * ·) h₁,congrArg (R⁻¹ * ·) h₂⟩
  · intro i j hij f hf
    rw [empirical_integral, empirical_prod_integral]
    apply normalized_sum_bound (by linarith)
      (by exact_mod_cast card_pos.mpr hA) (by exact_mod_cast card_pos.mpr hQ)
      (sum_nonneg (fun x _ => sum_nonneg (fun y _ => hf (F x,F y)))) hmass
    exact near_projection_le hgeo hsub i j hij (fun x y => f (F x,F y)) (fun x y => hf _)
  · intro x
    let o' := R • x + o
    have hInv : g o' = x := by simp [g,o',smul_smul,hR.ne']
    let B : Set D := {z | dist (z : Plane) x < 1/2}
    have hB : MeasurableSet B := (isOpen_lt (continuous_subtype_val.dist continuous_const)
      continuous_const).measurableSet
    rw [empirical_apply A hA F B hB]
    have hinc : A.filter (fun a => F a ∈ B) ⊆ inDisk A o' (R/2) := by
      intro a ha
      obtain ⟨ha,hax⟩ := mem_filter.mp ha
      change dist (F a : Plane) x < 1/2 at hax
      rw [hF ha,← hInv,gd,inv_mul_eq_div,div_lt_iff₀ hR] at hax
      exact mem_filter.mpr ⟨ha,by linarith⟩
    have hc := hsmall o'
    have hc' := card_le_card hinc
    have hcnt : 4 * (A.filter fun a => F a ∈ B).card ≤ 3 * A.card := by omega
    have hA' : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
    have hA'' : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hA
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp only [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
    rw [div_le_div_iff₀ hA' (by norm_num)]
    exact_mod_cast (show (A.filter fun a => F a ∈ B).card * 4 ≤ 3*A.card by omega)

end
end ErdosPinnedDistances
