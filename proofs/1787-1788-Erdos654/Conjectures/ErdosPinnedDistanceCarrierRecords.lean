import Conjectures.ErdosPinnedDistances
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Support

/-! Density points and dyadic record scales for the localization in Appendix C. -/

namespace ErdosPinnedDistances
open Metric MeasureTheory Set Filter Finset
open scoped Topology ENNReal
noncomputable section
open Classical

/-- Differentiating planar Lebesgue measure with respect to the site law gives a
quadratic lower bound at almost every site. This yields cubic record scores diverging
at least geometrically on dyadic scales. -/
theorem ae_ball_quadratic_lower (μ : Measure Plane) [IsFiniteMeasure μ] :
    ∀ᵐ a ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      c*r^2 ≤ μ.real (closedBall a r) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv volume μ, Measure.rnDeriv_lt_top volume μ,
    μ.support_mem_ae] with a hder hfin ha
  let K := (volume.rnDeriv μ a).toReal + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨Real.pi/K,div_pos Real.pi_pos hK,?_⟩
  have conv := (ENNReal.continuousAt_toReal hfin.ne).tendsto.comp hder
  have above := conv.eventually_le_const (show (volume.rnDeriv μ a).toReal < K by dsimp [K]; linarith)
  filter_upwards [above,self_mem_nhdsWithin] with r hh hr
  have hr' : 0 < r := hr
  have hpos : 0 < μ.real (closedBall a r) := ENNReal.toReal_pos
    ((μ.mem_support_iff_forall a).mp ha _ (closedBall_mem_nhds _ hr')).ne' (measure_ne_top _ _)
  change (volume (closedBall a r) / μ (closedBall a r)).toReal ≤ K at hh
  rw [EuclideanSpace.volume_closedBall_fin_two,ENNReal.toReal_div,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr'.le,ENNReal.toReal_ofReal Real.pi_pos.le] at hh
  have div := (div_le_iff₀ hpos).mp hh
  apply (mul_le_mul_iff_left₀ hK).mp
  calc
    _ = r^2*Real.pi := by field_simp
    _ ≤ _ := by simpa only [mul_comm K] using div

def recordScale (μ : Measure Plane) (a : Plane) (R : ℝ) : Prop :=
  0 < R ∧ ∀ j : ℕ, μ.real (closedBall a ((2:ℝ)^j*R)) ≤
    ((2:ℝ)^j)^3*μ.real (closedBall a R)

/-- Arbitrarily small record radii simultaneously control every larger dyadic ball.
Only finitely many radii enter the choice of any particular record. -/
theorem small_dyadic_record (μ : Measure Plane) [IsFiniteMeasure μ] (a : Plane) {c : ℝ} (hc : 0 < c)
    (lower : ∀ᶠ r in 𝓝[>] (0:ℝ), c*r^2 ≤ μ.real (closedBall a r))
    {ε : ℝ} (hε : 0 < ε) : ∃ R, R < ε ∧ recordScale μ a R := by
  let P := fun n : ℕ => (2:ℝ)^n
  let R := fun n => (P n)⁻¹
  let b := fun n => μ.real (closedBall a (R n))
  let f := fun n => b n*(P n)^3
  have ppos (n) : 0 < P n := by dsimp [P]; positivity
  have rpos (n) : 0 < R n := inv_pos.mpr (ppos n)
  have top : Tendsto P atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have rlim : Tendsto R atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_zero.comp top,Eventually.of_forall rpos⟩
  have flow : ∀ M : ℝ, ∃ n, M < f n := by
    intro M
    obtain ⟨n,h₁,h₂⟩ := ((rlim.eventually lower).and (top.eventually (eventually_gt_atTop (M/c)))).exists
    change c*(P n)⁻¹^2 ≤ b n at h₁
    have hx := mul_le_mul_of_nonneg_right h₁ (pow_nonneg (ppos n).le 3)
    have hs : c*(P n)⁻¹^2*(P n)^3=c*P n := by field_simp
    rw [hs] at hx
    exact ⟨n,((div_lt_iff₀ hc).mp h₂).trans_le (by simpa only [mul_comm c] using hx)⟩
  obtain ⟨n₀,hn₀⟩ := (rlim.mono_right nhdsWithin_le_nhds).eventually_lt_const hε |>.exists
  let M := μ.real Set.univ
  have bm (n) : b n ≤ M := measureReal_mono (subset_univ _)
  obtain ⟨n,hn⟩ := flow (M*(P n₀)^3)
  obtain ⟨k,hk,best⟩ := exists_max_image (range (n+1)) f (by simp)
  have hmax : M*(P n₀)^3 < f k := hn.trans_le (best n (by simp))
  have kbig : n₀ < k := by
    by_contra! h
    have hp : P k ≤ P n₀ := pow_le_pow_right₀ (by norm_num) h
    exact hmax.not_ge (mul_le_mul (bm k) (pow_le_pow_left₀ (ppos k).le hp 3)
      (pow_nonneg (ppos k).le 3) ENNReal.toReal_nonneg)
  have score : M ≤ f k := by
    have hp : 1 ≤ (P n₀)^3 := one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    exact (le_mul_of_one_le_right ENNReal.toReal_nonneg hp).trans hmax.le
  have small : R k ≤ R n₀ := (inv_le_inv₀ (ppos k) (ppos n₀)).mpr (pow_le_pow_right₀ (by norm_num) kbig.le)
  refine ⟨R k,small.trans_lt hn₀,rpos k,?_⟩
  intro j
  by_cases hj : j ≤ k
  · let l := k-j
    have he : l+j=k := Nat.sub_add_cancel hj
    have ph : P k = P l*P j := by change (2:ℝ)^k = 2^l*2^j; rw [← pow_add,he]
    have rad : (2:ℝ)^j*R k = R l := by
      change P j*(P k)⁻¹=(P l)⁻¹; rw [ph]; field_simp [(ppos l).ne',(ppos j).ne']
    have compare := best l (mem_range.mpr (by dsimp [l]; have := mem_range.mp hk; omega))
    rw [rad]
    change b l ≤ (P j)^3*b k
    apply (mul_le_mul_iff_left₀ (pow_pos (ppos l) 3)).mp
    change b l*(P l)^3 ≤ b k*(P k)^3 at compare
    rw [ph] at compare
    nlinarith only [compare]
  · have hp : P k ≤ P j := pow_le_pow_right₀ (by norm_num) (le_of_lt (lt_of_not_ge hj))
    exact (measureReal_mono (subset_univ _) : μ.real _ ≤ M).trans (score.trans (by
      change b k*(P k)^3 ≤ (P j)^3*b k
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ppos k).le hp 3) ENNReal.toReal_nonneg))


/-- Every positive-mass measurable graph piece has a point at which cubic record
scales coexist with arbitrarily good relative density in any fixed larger ball. -/
theorem dense_record_point (μ : Measure Plane) [IsFiniteMeasure μ]
    {H : Set Plane} (hH : MeasurableSet H) (positive : μ H ≠ 0) :
    ∃ a ∈ H, ∀ M ε : ℝ, 0 < M → 0 < ε → ∃ R, recordScale μ a R ∧
      0 < μ.real (closedBall a R) ∧
      μ.real (closedBall a (M*R) \ H) ≤ ε*μ.real (closedBall a (M*R)) := by
  have ae := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ hH.compl
  have suppAE : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
  have many := ((ae_ball_quadratic_lower μ).and (suppAE.and ae)).filter_mono
    (ae_mono (μ.restrict_le_self (s := H)))
  obtain ⟨a,ha,⟨c,hc,hquad⟩,supp,den⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae positive many
  simp [ha] at den
  have ballpos (r) (hr : 0 < r) : 0 < μ.real (closedBall a r) := ENNReal.toReal_pos
    ((μ.mem_support_iff_forall a).mp supp _ (closedBall_mem_nhds _ hr)).ne' (measure_ne_top _ _)
  refine ⟨a,ha,?_⟩
  intro M ε hM hε
  have conv := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp den
  have close := conv.eventually_le_const (by simpa only [ENNReal.toReal_zero] using hε)
  obtain ⟨b,hb,inside⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp close
  obtain ⟨R,hR,rec⟩ := small_dyadic_record μ a hc hquad (div_pos hb hM)
  refine ⟨R,rec,ballpos _ rec.1,?_⟩
  have hr : 0 < M*R := mul_pos hM rec.1
  have hi := inside (show M*R ∈ Ioo 0 b from ⟨hr,by linarith only [(lt_div_iff₀ hM).mp hR]⟩)
  change (μ (Hᶜ ∩ closedBall a (M*R)) / μ (closedBall a (M*R))).toReal ≤ ε at hi
  rw [ENNReal.toReal_div] at hi
  have hs : Hᶜ ∩ closedBall a (M*R) = closedBall a (M*R) \ H := by ext; simp [and_comm]
  rw [hs] at hi
  exact (div_le_iff₀ (ballpos _ hr)).mp hi

end
end ErdosPinnedDistances
