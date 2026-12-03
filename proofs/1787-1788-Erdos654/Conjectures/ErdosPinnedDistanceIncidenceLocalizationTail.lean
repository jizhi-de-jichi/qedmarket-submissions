import Conjectures.ErdosPinnedDistanceIncidenceLocalization

/-! Dyadic shell estimates for the localized pin law. -/

namespace ErdosPinnedDistances
open Metric MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
open Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Plane} {ν : Measure Ω}
variable [IsFiniteMeasure ν]

/-- A bounded positive weight supported inside a cylinder transfers its unweighted
rectangle bound to the original event. -/
theorem CarrierPinLaw.weighted_bound (L : CarrierPinLaw ν μ) (a : Plane) (R : ℝ)
    {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ᵐ ω ∂ν, ω ∈ A → 0 < L.weight a R ω → ω ∈ E ∧ L.weight a R ω ≤ c) :
    (L.weighted a R).real A ≤ c*ν.real E := by
  have h : L.weighted a R A ≤ ENNReal.ofReal c * ν E := by
    rw [CarrierPinLaw.weighted,withDensity_apply _ hA,← setLIntegral_const,
      ← lintegral_indicator hE,← lintegral_indicator hA]
    apply lintegral_mono_ae
    filter_upwards [bound] with ω hω
    by_cases h1 : ω ∈ A
    · rw [indicator_of_mem h1]
      by_cases hw : 0 < L.weight a R ω
      · obtain ⟨h2,h3⟩ := hω h1 hw
        rw [indicator_of_mem h2]
        exact ENNReal.ofReal_le_ofReal h3
      · rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hw)]
        exact zero_le
    · rw [indicator_of_notMem h1]
      exact zero_le
  have u := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h
  simpa [Measure.real,ENNReal.toReal_ofReal hc] using u

private theorem exp_shell (j : ℕ) (m : ℝ) :
    Real.exp (-((2:ℝ)^j))*(((2:ℝ)^(j+2))^3*m)^2 ≤
      20643840*(1/2:ℝ)^j*m^2 := by
  let t := (2:ℝ)^j
  have ht : 0 < t := by dsimp [t]; positivity
  have h := Real.pow_div_factorial_le_exp t ht.le 7
  norm_num at h
  have epos := Real.exp_pos t
  have hh : Real.exp (-t) ≤ 5040/t^7 := by
    rw [Real.exp_neg,← one_div,div_le_div_iff₀ epos (pow_pos ht 7)]
    linarith
  calc
    _ ≤ (5040/t^7)*(((2:ℝ)^(j+2))^3*m)^2 := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    _ = _ := by
      rw [pow_add,one_div,inv_pow]
      change 5040 / t^7 * ((t*2^2)^3*m)^2 = 20643840*t⁻¹*m^2
      field_simp
      ring

/-- Product independence on a single pin–base marginal bounds one dyadic shell.
The cubic record estimate is applied separately to its two coordinates. -/
theorem CarrierPinLaw.dyadic_shell (L : CarrierPinLaw ν μ) (a : Plane) {R : ℝ}
    (record : recordScale μ a R) (j : ℕ) :
    (L.weighted a R).real {ω | (2:ℝ)^j*R ≤ dist (L.pin ω) a ∧
      dist (L.pin ω) a ≤ (2:ℝ)^(j+1)*R} ≤
      20643840*(1/2:ℝ)^j*(μ.real (closedBall a R))^2 := by
  let B := closedBall a ((2:ℝ)^(j+2)*R)
  let A := {ω | (2:ℝ)^j*R ≤ dist (L.pin ω) a ∧ dist (L.pin ω) a ≤ (2:ℝ)^(j+1)*R}
  let E := {ω | L.pin ω ∈ B ∧ L.base 0 ω ∈ B}
  have hA : MeasurableSet A := (measurableSet_le measurable_const (L.pin_meas.dist measurable_const)).inter
    (measurableSet_le (L.pin_meas.dist measurable_const) measurable_const)
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hE : MeasurableSet E := (hB.preimage L.pin_meas).inter (hB.preimage (L.base_meas 0))
  have b := L.weighted_bound a R hA hE (Real.exp_pos (-((2:ℝ)^j))).le (by
    filter_upwards [L.radius_of_positive a record.1] with ω hrad
    intro hω hw
    obtain ⟨hlo,hhi⟩ := hω
    have pg : R ≤ (2:ℝ)^(j+1)*R := le_mul_of_one_le_left record.1.le (one_le_pow₀ (by norm_num))
    have hit : dist (L.pin ω) a + R ≤ (2:ℝ)^(j+2)*R := by
      rw [show j+2=j+1+1 by omega,pow_succ]
      linarith
    refine ⟨⟨?_,?_⟩,(L.weight_le_exp a R ω).trans (Real.exp_le_exp.mpr ?_)⟩
    · exact mem_closedBall.mpr (by linarith [record.1])
    · have tri := dist_triangle (L.base 0 ω) (L.pin ω) a
      rw [dist_comm (L.base 0 ω) (L.pin ω)] at tri
      exact mem_closedBall.mpr (by linarith [hrad hw 0])
    · have := (le_div_iff₀ record.1).mpr hlo
      linarith)
  rw [show ν.real E = _ from L.rectangle 0 B B hB hB] at b
  have growth : μ.real B ≤ ((2:ℝ)^(j+2))^3*μ.real (closedBall a R) := record.2 (j+2)
  calc
    _ ≤ _ := b
    _ ≤ Real.exp (-((2:ℝ)^j))*(((2:ℝ)^(j+2))^3*μ.real (closedBall a R))^2 := by
      rw [← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg growth 2) (Real.exp_pos _).le
    _ ≤ _ := exp_shell j _

/-- The exponential radial factor makes the total mass beyond the kth record shell
uniformly negligible compared to the square of the original ball mass. -/
theorem CarrierPinLaw.dyadic_tail (L : CarrierPinLaw ν μ) (a : Plane) {R : ℝ}
    (record : recordScale μ a R) (k : ℕ) :
    (L.weighted a R).real {ω | (2:ℝ)^k*R < dist (L.pin ω) a} ≤
      41287680*(1/2:ℝ)^k*(μ.real (closedBall a R))^2 := by
  let W := L.weighted a R
  have : IsFiniteMeasure W := isFiniteMeasure_of_le ν (L.weighted_le a record.1)
  let T := fun j : ℕ => {ω | (2:ℝ)^(k+j)*R ≤ dist (L.pin ω) a ∧
    dist (L.pin ω) a ≤ (2:ℝ)^((k+j)+1)*R}
  let C := 20643840*(1/2:ℝ)^k*(μ.real (closedBall a R))^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have cov : {ω | (2:ℝ)^k*R < dist (L.pin ω) a} ⊆ ⋃ j, T j := by
    intro ω hω
    have pos : 0 < (2:ℝ)^k*R := mul_pos (by positivity) record.1
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (show 1 ≤ dist (L.pin ω) a/((2:ℝ)^k*R) by
      rw [le_div_iff₀ pos,one_mul]
      exact le_of_lt hω) (show (1:ℝ)<2 by norm_num)
    refine mem_iUnion.mpr ⟨j,?_,?_⟩
    · calc
        (2:ℝ)^(k+j)*R = 2^j*(2^k*R) := by rw [pow_add]; ring
        _ ≤ _ := (le_div_iff₀ pos).mp hj
    · calc
        _ ≤ (2:ℝ)^(j+1)*(2^k*R) := ((div_lt_iff₀ pos).mp hj').le
        _ = _ := by simp only [pow_add]; ring
  have mass (j : ℕ) : W (T j) ≤ ENNReal.ofReal (C*(1/2:ℝ)^j) := by
    rw [← ofReal_measureReal (μ := W) (s := T j) (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      W.real (T j) ≤ _ := L.dyadic_shell a record (k+j)
      _ = _ := by dsimp [C]; rw [pow_add]; ring
  have series := (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ)<1 by norm_num)).mul_left C
  have main : W {ω | (2:ℝ)^k*R < dist (L.pin ω) a} ≤ ENNReal.ofReal (C*2) := calc
    _ ≤ W (⋃ j, T j) := measure_mono cov
    _ ≤ _ := measure_iUnion_le T
    _ ≤ ∑' j, ENNReal.ofReal (C*(1/2:ℝ)^j) := ENNReal.tsum_le_tsum mass
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hC (by positivity)) series,
        tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
  have realbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top main
  rw [ENNReal.toReal_ofReal (mul_nonneg hC (by norm_num))] at realbound
  exact realbound.trans_eq (by dsimp [C]; ring)

end
end ErdosPinnedDistances
