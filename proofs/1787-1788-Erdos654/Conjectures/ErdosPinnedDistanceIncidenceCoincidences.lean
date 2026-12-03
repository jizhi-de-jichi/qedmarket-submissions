import Conjectures.ErdosPinnedDistanceIncidenceDyadic

/-! Finite small- and intermediate-carrier estimates for the coincident-base argument
in Appendix C. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

def intermediatePairs (P : Finset Plane) (k t : ℕ) := P.offDiag.filter fun ab =>
  k ≤ lineOccupancy P (baseCarrier ab) ∧ lineOccupancy P (baseCarrier ab) < t

def collisionPairs (P : Finset Plane) (K : ℕ) (R : ℝ) := P.offDiag.filter fun ab =>
  K ≤ lineOccupancy P (baseAxis ab) ∧ (lineOccupancy P (baseCarrier ab):ℝ) < R

private theorem sideCount_mono {P Y : Finset Plane} {D U : Finset (Plane × Plane)} (h : D ⊆ U) :
    sideCount P Y D ≤ sideCount P Y U := sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

/-- Endpoint form for the interval of bands. The inverse cube root of its lower
cutoff and the upper cutoff give the two terms of the estimate. -/
theorem intermediate_carrier_bound {P S : Finset Plane} (hP : NoFourCocircular P) (hSP : S ⊆ P)
    (Y : Finset Plane) (u : ℕ) (hu : 8 ≤ u) (d : ℕ) :
    sideCount P Y (intermediatePairs S (u^3) ((u*2^d)^3)) ≤ 40000000000*
      (bandLowTerm Y.card S.card/u + bandHighTerm Y.card S.card*((u*2^d:ℕ):ℝ)^3) := by
  let A := bandLowTerm Y.card S.card
  let B := bandHighTerm Y.card S.card
  have hA : 0 ≤ A := by dsimp [A,bandLowTerm]; positivity
  have hB : 0 ≤ B := by dsimp [B,bandHighTerm]; positivity
  have aux (i : ℕ) : sideCount P Y (intermediatePairs S (u^3) ((u*2^i)^3)) ≤
      40000000000*(A*(1/(u:ℝ)-1/((u*2^i:ℕ):ℝ))+B*((u*2^i:ℕ):ℝ)^3) := by
    induction i with
    | zero =>
      have he : intermediatePairs S (u^3) (u^3) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro ab h; exact (mem_filter.mp h).2.2.not_ge (mem_filter.mp h).2.1
      simp only [pow_zero,mul_one,he,sideCount,sum_empty,sub_self,mul_zero,zero_add]; positivity
    | succ i ih =>
      let v := u*2^i
      have huv : u ≤ v := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
      have hv := hu.trans huv
      have h₁ : u^3 ≤ v^3 := Nat.pow_le_pow_left huv _
      have e : u*2^(i+1) = 2*v := by dsimp [v]; rw [pow_succ]; ring
      have he : intermediatePairs S (u^3) ((u*2^(i+1))^3) = intermediatePairs S (u^3) (v^3) ∪ carrierBand S (v^3) := by
        rw [e,show (2*v)^3 = 8*v^3 by ring]; ext ab; simp only [intermediatePairs,carrierBand,mem_union,mem_filter]
        by_cases h : ab ∈ S.offDiag <;> simp [h]; omega
      have hd : Disjoint (intermediatePairs S (u^3) (v^3)) (carrierBand S (v^3)) := by
        apply disjoint_left.mpr; intro ab ha hb; exact (mem_filter.mp ha).2.2.not_ge (mem_filter.mp hb).2.1
      have hb := carrier_band_decay_bound hP hSP Y hv
      change sideCount P Y (carrierBand S (v^3)) ≤ 20000000000*(A/v+B*(v:ℝ)^3) at hb
      change sideCount P Y (intermediatePairs S (u^3) (v^3)) ≤ 40000000000*(A*(1/(u:ℝ)-1/(v:ℝ))+B*(v:ℝ)^3) at ih
      rw [he,e]; push_cast; unfold sideCount at ih hb ⊢; rw [sum_union hd]
      rw [show 1/(2*(v:ℝ)) = (1/(v:ℝ))/2 by ring]
      simp only [div_eq_mul_inv] at ih hb ⊢
      nlinarith only [ih,hb,mul_nonneg hB (pow_nonneg (Nat.cast_nonneg v) 3)]
  have h := aux d
  have ha : A*(1/(u:ℝ)-1/((u*2^d:ℕ):ℝ)) ≤ A/u := by
    rw [mul_sub]; calc
      _ ≤ A*(1/(u:ℝ)) := sub_le_self _ (by positivity)
      _ = _ := by ring
  linarith only [h,ha]

/-- The finite collision bound, including the axes of low carrier occupancy, before
choosing the three cutoffs in their prescribed order. -/
theorem collision_carrier_bound (P : Finset Plane) (hP : NoFourCocircular P) {K u : ℕ}
    (hK : 80 ≤ K) (hu : 8 ≤ u) (d : ℕ) {R : ℝ} (hR : R ≤ ((u*2^d:ℕ):ℝ)^3) :
    sideCount P P (collisionPairs P K R) ≤ (u:ℝ)^3*(160^3*((P.card:ℝ)^2/(K:ℝ)^2 + P.card)) +
      40000000000*(bandLowTerm P.card P.card/u + bandHighTerm P.card P.card*((u*2^d:ℕ):ℝ)^3) := by
  let D := collisionPairs P K R
  let D₁ := D.filter fun ab => lineOccupancy P (baseCarrier ab) < u^3
  let D₂ := D.filter fun ab => ¬ lineOccupancy P (baseCarrier ab) < u^3
  have Dsub : D ⊆ P.offDiag := filter_subset ..
  have D₁sub : D₁ ⊆ P.offDiag := (filter_subset ..).trans Dsub
  have HD₁ := small_carrier_incidence_bound hP (Subset.rfl : P ⊆ P) P D₁sub (t := u^3)
    (fun ab h => (mem_filter.mp h).2.le)
  let L := D₁.image baseAxis
  have HR := rich_line_incidence_bound P L (proper_base_axes D₁sub) hK (by
    intro l hl; obtain ⟨ab,ha,rfl⟩ := mem_image.mp hl; exact (mem_filter.mp (mem_filter.mp ha).1).2.1)
  have H₁ : sideCount P P D₁ ≤ (u:ℝ)^3*∑ l ∈ L, (lineOccupancy P l:ℝ) := by unfold sideCount; exact_mod_cast HD₁
  have hs : D₂ ⊆ intermediatePairs P (u^3) ((u*2^d)^3) := by
    intro ab ha; obtain ⟨hD,hn⟩ := mem_filter.mp ha
    have h := (mem_filter.mp hD).2.2.trans_le hR
    exact mem_filter.mpr ⟨Dsub hD,le_of_not_gt hn,by exact_mod_cast h⟩
  have H₂ := (sideCount_mono (P := P) (Y := P) hs).trans (intermediate_carrier_bound hP (Subset.rfl : P ⊆ P) P u hu d)
  have split : sideCount P P D₁ + sideCount P P D₂ = sideCount P P D := sum_filter_add_sum_filter_not _ _ _
  exact split ▸ add_le_add (H₁.trans (mul_le_mul_of_nonneg_left HR (by positivity))) H₂

private theorem upper_cutoff {u : ℕ} (hu : 0 < u) {R : ℝ} (hR : (u:ℝ)^3 ≤ R) :
    ∃ d : ℕ, R ≤ ((u*2^d:ℕ):ℝ)^3 ∧ ((u*2^d:ℕ):ℝ)^3 ≤ 8*R := by
  have hu' : 0 < (u:ℝ)^3 := by positivity
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near ((one_le_div hu').mpr hR) (by norm_num : (1:ℝ)<8)
  have h₁ := (le_div_iff₀ hu').mp hi
  have h₂ := (div_lt_iff₀ hu').mp hi'
  refine ⟨i+1,?_⟩
  have hpow : ((u*2^(i+1):ℕ):ℝ)^3 = (8:ℝ)^(i+1)*(u:ℝ)^3 := by
    push_cast; rw [mul_pow,← pow_mul,Nat.mul_comm (i+1) 3,pow_mul]; norm_num; ring
  rw [hpow]; refine ⟨h₂.le,?_⟩; rw [pow_succ]; linarith only [h₁]

/-- The carrier bound with an arbitrary real upper cutoff. It specializes to
`O(n²(B/K²+B^(-1/3)+c)+nB)` with `B=u³` and `R=c n^(2/3)`. -/
theorem collision_real_cutoff_bound (P : Finset Plane) (hP : NoFourCocircular P) {K u : ℕ}
    (hK : 80 ≤ K) (hu : 8 ≤ u) {R : ℝ} (hR : 0 ≤ R) :
    sideCount P P (collisionPairs P K R) ≤ (u:ℝ)^3*(160^3*((P.card:ℝ)^2/(K:ℝ)^2 + P.card)) +
      40000000000*(bandLowTerm P.card P.card/u + bandHighTerm P.card P.card*(8*R)) := by
  have hB : 0 ≤ bandHighTerm P.card P.card := by unfold bandHighTerm; positivity
  rcases le_total ((u:ℝ)^3) R with hl | hh
  · obtain ⟨d,hlo,hhi⟩ := upper_cutoff (show 0 < u by omega) hl
    apply (collision_carrier_bound P hP hK hu d hlo).trans; gcongr
  · let D := collisionPairs P K R
    have hD : D ⊆ P.offDiag := filter_subset ..
    have hT (ab) (ha : ab ∈ D) : lineOccupancy P (baseCarrier ab) ≤ u^3 := by
      exact_mod_cast ((mem_filter.mp ha).2.2.le.trans hh)
    have h₁ := small_carrier_incidence_bound hP (Subset.rfl : P ⊆ P) P hD hT
    have h₂ := rich_line_incidence_bound P (D.image baseAxis) (proper_base_axes hD) hK
      (by intro l hl; obtain ⟨ab,ha,rfl⟩ := mem_image.mp hl; exact (mem_filter.mp ha).2.1)
    have hh₁ : sideCount P P D ≤ (u:ℝ)^3*∑ l ∈ D.image baseAxis, (lineOccupancy P l:ℝ) := by unfold sideCount; exact_mod_cast h₁
    apply (hh₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans
    exact le_add_of_nonneg_right (by unfold bandLowTerm; positivity)

/-- For any specified error, all sufficiently rich axes on carriers smaller than
`c n^(2/3)` together support at most that fraction of the ordered base-pair mass.
The choices of `K`, `c`, and `N` are independent of the planar point set. -/
theorem small_carrier_rich_axis_sparsity {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 80 ≤ K ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ P : Finset Plane, N ≤ P.card → NoFourCocircular P →
      sideCount P P (collisionPairs P K (c*(P.card:ℝ)^(2/3:ℝ))) ≤ ε*(P.card:ℝ)^2 := by
  let M : ℝ := 40000000000
  let θ := ε/4
  have hM : 0 < M := by norm_num [M]
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨u₀,hu₀⟩ := exists_nat_gt (2*M/θ)
  let u := max 8 u₀
  have hu : 8 ≤ u := le_max_left ..
  have hu₁ : (u₀:ℝ) ≤ u := by exact_mod_cast (le_max_right 8 u₀)
  have hu' : 0 < (u:ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hcoef : 2*M/(u:ℝ) ≤ θ := (div_le_iff₀ hu').mpr <| by
    have h := (div_lt_iff₀ hθ).mp (hu₀.trans_le hu₁); linarith
  let H := 160^3*(u:ℝ)^3
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt (H/θ)
  let K := max 80 k₀
  have hK : 80 ≤ K := le_max_left ..
  have hk' : (k₀:ℝ) ≤ K := by exact_mod_cast (le_max_right 80 k₀)
  have hk₁ : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hkpos : (0:ℝ) < K := lt_of_lt_of_le zero_lt_one hk₁
  have hH : H ≤ θ*K := by
    have hh := (div_lt_iff₀ hθ).mp (hk₀.trans_le hk'); linarith
  let c := θ/(24*M)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨K,hK,c,hc,K,?_⟩
  intro P hN hP
  let n : ℝ := P.card
  have hnK : (K:ℝ) ≤ n := by dsimp [n]; exact_mod_cast hN
  have hn₁ : 1 ≤ n := hk₁.trans hnK
  have hn : 0 ≤ n := zero_le_one.trans hn₁
  have hn₂ : n^(2:ℝ) = n^2 := by norm_num
  have hA : bandLowTerm n n = 2*n^2 := by
    unfold bandLowTerm; rw [← Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num)]; norm_num; ring
  have hB : bandHighTerm n n ≤ 3*n^(4/3:ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1:ℝ) ≤ 4/3)
    rw [Real.rpow_one] at h
    unfold bandHighTerm; rw [← Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num)]
    norm_num; linarith
  have h₁ : (u:ℝ)^3*(160^3*(n^2/(K:ℝ)^2+n)) ≤ 2*θ*n^2 := by
    have Hk : H ≤ θ*(K:ℝ)^2 := hH.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hk₁ (by decide)) hθ.le)
    have Hn : H ≤ θ*n := hH.trans (mul_le_mul_of_nonneg_left hnK hθ.le)
    calc
      _ = H*n^2/(K:ℝ)^2+H*n := by dsimp [H]; ring
      _ ≤ (θ*(K:ℝ)^2)*n^2/(K:ℝ)^2+(θ*n)*n := by gcongr
      _ = _ := by field_simp; ring
  have h₂ : M*(bandLowTerm n n/u) ≤ θ*n^2 := by
    rw [hA,show M*(2*n^2/u)=(2*M/u)*n^2 by ring]
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg n)
  have h₃ : M*(bandHighTerm n n*(8*(c*n^(2/3:ℝ)))) ≤ θ*n^2 := by
    calc
      _ ≤ M*((3*n^(4/3:ℝ))*(8*(c*n^(2/3:ℝ)))) := by gcongr
      _ = (24*M*c)*(n^(4/3:ℝ)*n^(2/3:ℝ)) := by ring
      _ = _ := by
        have hcoef : 24*M*c = θ := by dsimp [c]; field_simp
        rw [hcoef,← Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num),show (4/3:ℝ)+2/3=2 by norm_num,hn₂]
  have hh := collision_real_cutoff_bound P hP hK hu (R := c*n^(2/3:ℝ)) (by positivity)
  change sideCount P P (collisionPairs P K (c*n^(2/3:ℝ))) ≤ (u:ℝ)^3*(160^3*(n^2/(K:ℝ)^2+n)) + M*(bandLowTerm n n/u + bandHighTerm n n*(8*(c*n^(2/3:ℝ)))) at hh
  change _ ≤ ε*n^2
  have he : ε = 4*θ := by dsimp [θ]; ring
  rw [he]; linarith

end
end ErdosPinnedDistances
