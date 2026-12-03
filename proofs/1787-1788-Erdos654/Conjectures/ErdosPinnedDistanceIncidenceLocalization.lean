import Conjectures.ErdosPinnedDistanceCarrierWeights
import Conjectures.ErdosPinnedDistanceCarrierRecords
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod

/-! The normalization of the weighted four-site law in Appendix C. -/

namespace ErdosPinnedDistances
open Metric MeasureTheory Set Finset
open scoped ENNReal
noncomputable section
open Classical

/-- The limiting law of a finite pin together with its three finite bases. Its site
measure may be a subprobability when some mass escapes in the normalization. -/
structure CarrierPinLaw {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (μ : Measure Plane) where
  pin : Ω → Plane
  base : Fin 3 → Ω → Plane
  pin_meas : Measurable pin
  base_meas : ∀ i, Measurable (base i)
  rectangle : ∀ (i : Fin 3) (s t : Set Plane), MeasurableSet s → MeasurableSet t →
    ν.real {ω | pin ω ∈ s ∧ base i ω ∈ t} = μ.real s * μ.real t
  radial : ∀ᵐ ω ∂ν, ∀ i, dist (pin ω) (base 0 ω) = dist (pin ω) (base i ω)

/-- A fixed continuous cutoff with the plateau and support in the written proof. -/
def carrierCut (t : ℝ) : ℝ := min 1 (max 0 (2-2*t))

theorem carrierCut_continuous : Continuous carrierCut := by unfold carrierCut; fun_prop

theorem carrierCut_nonneg (t : ℝ) : 0 ≤ carrierCut t :=
  le_min zero_le_one (le_max_left ..)

theorem carrierCut_le_one (t : ℝ) : carrierCut t ≤ 1 := min_le_left ..

theorem carrierCut_plateau {t : ℝ} (h : t ≤ 1/2) : carrierCut t = 1 := by
  unfold carrierCut
  exact min_eq_left ((show (1:ℝ) ≤ 2-2*t by linarith).trans (le_max_right ..))

theorem carrierCut_zero {t : ℝ} (h : 1 ≤ t) : carrierCut t = 0 := by
  unfold carrierCut
  rw [max_eq_left (by linarith),min_eq_right zero_le_one]

/-- At the fixed radius ratio 1/100, one piece of fixed relative mass in a ball
has sufficiently small diameter for the weight to be constant in its cutoff factor. -/
theorem positive_cell_in_ball :
    ∃ d : ℝ, 0 < d ∧ ∀ (μ : Measure Plane) [IsFiniteMeasure μ] (a : Plane) (R : ℝ),
      0 < R → ∃ S : Set Plane, MeasurableSet S ∧ S ⊆ closedBall a R ∧
        (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ R/200) ∧
        d*μ.real (closedBall a R) ≤ μ.real S := by
  obtain ⟨T,_,hT,cover⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0:Plane) 1) (show (0:ℝ) < 1/500 by norm_num)
  let F := hT.toFinset
  have hF : F.Nonempty := by
    obtain ⟨x,hx,_⟩ := mem_iUnion₂.mp (cover (mem_closedBall_self (by norm_num)))
    exact ⟨x,hT.mem_toFinset.mpr hx⟩
  have hcard : (0:ℝ) < F.card := by exact_mod_cast hF.card_pos
  refine ⟨(F.card:ℝ)⁻¹,inv_pos.mpr hcard,?_⟩
  intro μ _ a R hR
  let B := closedBall a R
  let f := fun x : Plane => R⁻¹ • (x-a)
  let S := fun z : Plane => B ∩ f ⁻¹' ball z (1/500)
  have distf (x y : Plane) : dist (f x) (f y) = R⁻¹ * dist x y := by
    dsimp only [f]
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),dist_eq_norm,dist_eq_norm x y]
    congr 2
    abel
  have cov : B ⊆ ⋃ z ∈ F, S z := by
    intro x hx
    have h : f x ∈ closedBall (0:Plane) 1 := by
      have hfa : f a = 0 := by simp [f]
      rw [mem_closedBall,← hfa,distf,← div_eq_inv_mul,div_le_iff₀ hR,one_mul]
      exact hx
    obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp (cover h)
    exact mem_iUnion₂.mpr ⟨z,hT.mem_toFinset.mpr hz,hx,hz'⟩
  have sm : ∑ _z ∈ F, (F.card : ℝ)⁻¹*μ.real B ≤ ∑ z ∈ F, μ.real (S z) := by
    simp only [sum_const,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ hcard.ne',one_mul]
    exact (measureReal_mono cov (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le F S)
  obtain ⟨z,_,hz⟩ := exists_le_of_sum_le hF sm
  refine ⟨S z,isClosed_closedBall.measurableSet.inter ((isOpen_ball.measurableSet).preimage
    (show Continuous f by dsimp [f]; fun_prop).measurable),inter_subset_left,?_,hz⟩
  intro x hx y hy
  have dx : dist (f x) z < 1/500 := hx.2
  have dy : dist (f y) z < 1/500 := hy.2
  have dd := dist_triangle_right (f x) (f y) z
  rw [distf,← div_eq_inv_mul] at dd
  have h : dist x y / R ≤ 1/200 := by linarith
  have := (div_le_iff₀ hR).mp h
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Plane} {ν : Measure Ω}

/-- The scalar weight of a radial four-site sample. -/
def CarrierPinLaw.weight (L : CarrierPinLaw ν μ) (a : Plane) (R : ℝ) (ω : Ω) : ℝ :=
  carrierWeight a R (1/100) carrierCut (L.pin ω) (L.base 0 ω)

theorem CarrierPinLaw.weight_nonneg (L : CarrierPinLaw ν μ) (a : Plane) (R : ℝ) (ω : Ω) :
    0 ≤ L.weight a R ω := mul_nonneg (Real.exp_pos _).le (carrierCut_nonneg _)

theorem CarrierPinLaw.weight_le_exp (L : CarrierPinLaw ν μ) (a : Plane) (R : ℝ) (ω : Ω) :
    L.weight a R ω ≤ Real.exp (-(dist (L.pin ω) a/R)) := by
  simpa [CarrierPinLaw.weight,carrierWeight] using
    mul_le_mul_of_nonneg_left (carrierCut_le_one (dist (L.pin ω) (L.base 0 ω)/((1/100)*R)))
      (Real.exp_pos (-(dist (L.pin ω) a/R))).le

theorem CarrierPinLaw.weight_le_one (L : CarrierPinLaw ν μ) (a : Plane) {R : ℝ} (hR : 0 < R)
    (ω : Ω) : L.weight a R ω ≤ 1 := (L.weight_le_exp a R ω).trans <|
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg dist_nonneg hR.le))

theorem CarrierPinLaw.radius_of_positive (L : CarrierPinLaw ν μ) (a : Plane) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂ν, 0 < L.weight a R ω → ∀ i, dist (L.pin ω) (L.base i ω) ≤ R := by
  filter_upwards [L.radial] with ω hω
  intro hpos i
  rw [← hω i]
  by_contra! h
  have large : 1 ≤ dist (L.pin ω) (L.base 0 ω)/((1/100)*R) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [CarrierPinLaw.weight,carrierWeight,carrierCut_zero large,mul_zero] at hpos
  exact (lt_irrefl 0) hpos

/-- The unnormalized weighted four-site law. -/
def CarrierPinLaw.weighted (L : CarrierPinLaw ν μ) (a : Plane) (R : ℝ) : Measure Ω :=
  ν.withDensity (fun ω => ENNReal.ofReal (L.weight a R ω))

theorem CarrierPinLaw.weighted_le (L : CarrierPinLaw ν μ) (a : Plane) {R : ℝ} (hR : 0 < R) :
    L.weighted a R ≤ ν := by
  calc
    _ ≤ ν.withDensity (fun _ => 1) := withDensity_mono <| ae_of_all _ fun ω =>
      (ENNReal.ofReal_le_ofReal (L.weight_le_one a hR ω)).trans_eq (by simp)
    _ = _ := by simp

/-- Quantitative normalization uniform in the site law and in the center and radius. -/
theorem carrier_normalization_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Plane) [IsFiniteMeasure μ]
      (ν : Measure Ω) [IsFiniteMeasure ν] (L : CarrierPinLaw ν μ) (a : Plane) (R : ℝ),
      0 < R → c*(μ.real (closedBall a R))^2 ≤ (L.weighted a R).real univ := by
  obtain ⟨d,hd,hcell⟩ := positive_cell_in_ball
  refine ⟨Real.exp (-1)*d^2,by positivity,?_⟩
  intro Ω _ μ _ ν _ L a R hR
  obtain ⟨S,hS,hsub,diam,cell⟩ := hcell μ a R hR
  let E : Set Ω := {ω | L.pin ω ∈ S ∧ L.base 0 ω ∈ S}
  have hE : MeasurableSet E := (hS.preimage L.pin_meas).inter (hS.preimage (L.base_meas 0))
  have bound : ENNReal.ofReal (Real.exp (-1)) * ν E ≤ L.weighted a R univ := by
    rw [CarrierPinLaw.weighted,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← setLIntegral_const,← lintegral_indicator hE]
    apply lintegral_mono
    intro ω
    by_cases hx : ω ∈ E
    · rw [indicator_of_mem hx]
      apply ENNReal.ofReal_le_ofReal
      have dp := diam _ hx.1 _ hx.2
      have dt : dist (L.pin ω) (L.base 0 ω)/((1/100)*R) ≤ 1/2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      rw [CarrierPinLaw.weight,carrierWeight,carrierCut_plateau dt,mul_one]
      apply Real.exp_le_exp.mpr
      have := (div_le_one hR).mpr (mem_closedBall.mp (hsub hx.1))
      linarith
    · simp [indicator_of_notMem hx]
  have := isFiniteMeasure_of_le ν (L.weighted_le a hR)
  have realbound := ENNReal.toReal_mono (measure_ne_top _ _) bound
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at realbound
  change Real.exp (-1) * ν.real E ≤ (L.weighted a R).real univ at realbound
  rw [show ν.real E = _ from L.rectangle 0 S S hS hS] at realbound
  have sq := pow_le_pow_left₀ (mul_nonneg hd.le measureReal_nonneg) cell 2
  calc
    _ = Real.exp (-1)*(d*μ.real (closedBall a R))^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left sq (Real.exp_pos _).le).trans (by simpa [pow_two] using realbound)

end
end ErdosPinnedDistances
