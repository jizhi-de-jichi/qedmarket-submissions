import Conjectures.ErdosPinnedDistanceIncidenceLocalizationTail

/-! Simultaneous concentration of all four weighted coordinates on a dense graph piece. -/

namespace ErdosPinnedDistances
open Metric MeasureTheory Set Filter Finset
open scoped ENNReal
noncomputable section
open Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Plane} {ν : Measure Ω}
variable [IsFiniteMeasure ν]

/-- A limiting circle misses the chosen graph piece in at least one of its four labels. -/
def CarrierPinLaw.outside (L : CarrierPinLaw ν μ) (H : Set Plane) : Set Ω :=
  {ω | L.pin ω ∉ H ∨ ∃ i, L.base i ω ∉ H}

theorem CarrierPinLaw.central_error (L : CarrierPinLaw ν μ) (a : Plane) {R : ℝ}
    (record : recordScale μ a R) (k : ℕ) {H : Set Plane} (hH : MeasurableSet H) :
    (L.weighted a R).real (L.outside H) ≤
      41287680*(1/2:ℝ)^k*(μ.real (closedBall a R))^2 +
      4*μ.real (closedBall a ((2:ℝ)^(k+1)*R))*μ.real (closedBall a ((2:ℝ)^(k+1)*R) \ H) := by
  let W := L.weighted a R
  have : IsFiniteMeasure W := isFiniteMeasure_of_le ν (L.weighted_le a record.1)
  let B := closedBall a ((2:ℝ)^(k+1)*R)
  let N := L.pin ⁻¹' closedBall a ((2:ℝ)^k*R)
  let P := N ∩ L.pin ⁻¹' Hᶜ
  let Q := fun i => N ∩ L.base i ⁻¹' Hᶜ
  let T := {ω | (2:ℝ)^k*R < dist (L.pin ω) a}
  have hN : MeasurableSet N := isClosed_closedBall.measurableSet.preimage L.pin_meas
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have loc : ∀ᵐ ω ∂ν, ω ∈ N → 0 < L.weight a R ω → L.pin ω ∈ B ∧ ∀ i, L.base i ω ∈ B := by
    filter_upwards [L.radius_of_positive a record.1] with ω hr
    intro hn hw
    have hn' := mem_closedBall.mp hn
    have rlo : R ≤ (2:ℝ)^k*R := le_mul_of_one_le_left record.1.le (one_le_pow₀ (by norm_num))
    have sz : dist (L.pin ω) a + R ≤ (2:ℝ)^(k+1)*R := by rw [pow_succ]; linarith
    refine ⟨mem_closedBall.mpr (by linarith [record.1]),?_⟩
    intro i
    have tri := dist_triangle (L.base i ω) (L.pin ω) a
    rw [dist_comm (L.base i ω) (L.pin ω)] at tri
    exact mem_closedBall.mpr (by linarith [hr hw i])
  have pinErr : W.real P ≤ μ.real B * μ.real (B \ H) := by
    have b := L.weighted_bound a R (hN.inter (hH.compl.preimage L.pin_meas))
      (((hB.diff hH).preimage L.pin_meas).inter (hB.preimage (L.base_meas 0))) zero_le_one (by
        filter_upwards [loc] with ω hω
        rintro ⟨hn,hout⟩ hw
        obtain ⟨hp,hb⟩ := hω hn hw
        exact ⟨⟨⟨hp,hout⟩,hb 0⟩,L.weight_le_one a record.1 ω⟩)
    rw [show ν.real ((L.pin ⁻¹' (B \ H)) ∩ (L.base 0 ⁻¹' B)) = _ from L.rectangle 0 _ _ (hB.diff hH) hB,
      one_mul,mul_comm] at b
    exact b
  have baseErr (i : Fin 3) : W.real (Q i) ≤ μ.real B * μ.real (B \ H) := by
    have b := L.weighted_bound a R (hN.inter (hH.compl.preimage (L.base_meas i)))
      ((hB.preimage L.pin_meas).inter ((hB.diff hH).preimage (L.base_meas i))) zero_le_one (by
        filter_upwards [loc] with ω hω
        rintro ⟨hn,hout⟩ hw
        obtain ⟨hp,hb⟩ := hω hn hw
        exact ⟨⟨hp,⟨hb i,hout⟩⟩,L.weight_le_one a record.1 ω⟩)
    rw [show ν.real ((L.pin ⁻¹' B) ∩ (L.base i ⁻¹' (B \ H))) = _ from L.rectangle i _ _ hB (hB.diff hH),
      one_mul] at b
    exact b
  have cov : L.outside H ⊆ T ∪ (P ∪ ⋃ i, Q i) := by
    intro ω hω
    by_cases hn : ω ∈ N
    · right
      obtain hp | ⟨i,hi⟩ := hω
      · exact Or.inl ⟨hn,hp⟩
      · exact Or.inr (mem_iUnion.mpr ⟨i,hn,hi⟩)
    · left
      change (2:ℝ)^k*R < dist (L.pin ω) a
      change ¬ dist (L.pin ω) a ≤ (2:ℝ)^k*R at hn
      exact lt_of_not_ge hn
  have baseSum : W.real (⋃ i, Q i) ≤ 3*(μ.real B * μ.real (B \ H)) := calc
    _ ≤ ∑ i, W.real (Q i) := measureReal_iUnion_fintype_le Q
    _ ≤ ∑ _i : Fin 3, μ.real B * μ.real (B \ H) := sum_le_sum fun i _ => baseErr i
    _ = _ := by simp
  have a1 := (measureReal_mono (μ := W) cov (measure_ne_top _ _)).trans (measureReal_union_le T _)
  have a2 := measureReal_union_le (μ := W) P (⋃ i, Q i)
  have a3 : W.real T ≤ _ := L.dyadic_tail a record k
  change W.real (L.outside H) ≤ _ + 4*μ.real B*μ.real (B \ H)
  linarith

variable [IsFiniteMeasure μ]

/-- A positive-mass measurable graph piece captures an arbitrarily large proportion
of the weighted law simultaneously in the pin and all three bases. -/
theorem CarrierPinLaw.localize_on (L : CarrierPinLaw ν μ) {H : Set Plane} (hH : MeasurableSet H)
    (hpos : μ H ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ H, ∃ R, recordScale μ a R ∧ 0 < (L.weighted a R).real univ ∧
      (L.weighted a R).real (L.outside H) ≤ ε*(L.weighted a R).real univ := by
  obtain ⟨c,hc,lower⟩ := carrier_normalization_lower
  obtain ⟨a,ha,dense⟩ := dense_record_point μ hH hpos
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ) < 1 by norm_num)).const_mul (41287680:ℝ)
  rw [mul_zero] at hlim
  obtain ⟨k,hk⟩ := (hlim.eventually_le_const (show 0 < ε*c/2 by positivity)).exists
  let M := (2:ℝ)^(k+1)
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := ε*c/(8*M^6)
  have hδ : 0 < δ := div_pos (mul_pos hε hc) (by positivity)
  obtain ⟨R,record,hm,den⟩ := dense M δ hM hδ
  let B := closedBall a (M*R)
  let m := μ.real (closedBall a R)
  have hmass : μ.real B ≤ M^3*m := record.2 (k+1)
  have norm : c*m^2 ≤ (L.weighted a R).real univ := lower μ ν L a R record.1
  refine ⟨a,ha,R,record,lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos hm)) norm,?_⟩
  have central : 4*μ.real B*μ.real (B \ H) ≤ (ε*c/2)*m^2 := calc
    _ ≤ 4*μ.real B*(δ*μ.real B) := mul_le_mul_of_nonneg_left den (by positivity)
    _ = 4*δ*(μ.real B)^2 := by ring
    _ ≤ 4*δ*(M^3*m)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg hmass 2) (by positivity)
    _ = _ := by dsimp [δ]; field_simp; ring
  have e := L.central_error a record k hH
  change (L.weighted a R).real (L.outside H) ≤ 41287680*(1/2:ℝ)^k*m^2+4*μ.real B*μ.real (B \ H) at e
  calc
    _ ≤ _ := e
    _ ≤ ε*c/2*m^2 + ε*c/2*m^2 := add_le_add (mul_le_mul_of_nonneg_right hk (sq_nonneg _)) central
    _ = ε*(c*m^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left norm hε.le

end
end ErdosPinnedDistances
