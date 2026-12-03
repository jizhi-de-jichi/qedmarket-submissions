import Conjectures.ErdosPinnedDistanceCarrierExceptions
import Conjectures.ErdosPinnedDistanceCarrierObstruction
import Conjectures.ErdosPinnedDistanceNoFourSequence

/-! Choice of all finite carrier cutoffs on a concrete near-extremal sequence. -/

namespace ErdosPinnedDistances
open Finset Filter AffineSubspace
open scoped Topology
noncomputable section
open Classical

theorem lineOccupancy_le_max (P : Finset Plane) (a b : Plane) :
    lineOccupancy P line[ℝ,a,b] ≤ maxLineSites P := by
  let S := P.filter (fun z => z ∈ line[ℝ,a,b])
  have hs : Collinear ℝ (S : Set Plane) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a,b -ᵥ a,?_⟩
    intro p hp
    obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp hp).2
    exact ⟨r,hr.symm⟩
  exact le_sup (s := P.powerset.filter (fun T : Finset Plane => Collinear ℝ (T : Set Plane)))
    (f := card) (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),hs⟩)

theorem NearExtremal.rich_unmarked_sparse {P : ℕ → Finset Plane} (h : NearExtremal P)
    {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) :
    ∃ K : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ((richUnmarked (P n) (c*((P n).card:ℝ)^(2/3:ℝ)) (e*(P n).card) K).card:ℝ) ≤ δ*((P n).card:ℝ)^2 := by
  obtain ⟨K,_,c,hc,N,hN⟩ := small_carrier_rich_axis_sparsity (show 0 < δ/3 by positivity)
  obtain ⟨M,hM⟩ := shared_large_carrier_sparsity hc (show 0 < δ/24 by positivity)
  refine ⟨K,c,hc,?_⟩
  filter_upwards [h.growth.eventually_ge_atTop N,h.growth.eventually_ge_atTop M,
    h.growth.eventually_ge_atTop 1,h.lineFraction.eventually_lt_const (show 0 < e*δ/3 by positivity)] with n hn hm hn' hs
  let S := P n
  let m : ℝ := S.card
  let R := c*m^(2/3:ℝ)
  let L := largeCarriers S R
  let V := heavyDirections S L (e*m)
  have hm' : 0 < m := Nat.cast_pos.mpr hn'
  have s : (maxLineSites S:ℝ) ≤ e*δ/3*m := ((div_lt_iff₀ hm').mp hs).le
  have cost : e*(V.card:ℝ) ≤ 1 := by
    have hh := heavy_direction_cost S L (e*m)
    change (e*m)*V.card ≤ m at hh
    apply (mul_le_mul_iff_left₀ hm').mp
    nlinarith only [hh]
  have small : sideCount S S (collisionPairs S K R) ≤ δ/3*m^2 := hN S hn (h.noFour n)
  have shared : ((sharedCarrierSites S L).card:ℝ) ≤ δ/24*m := hM S hm
  have bound := rich_unmarked_bound (h.noFour n) R (e*m) K (maxLineSites S) (fun a b _ => lineOccupancy_le_max S a b)
  have orient : (V.card:ℝ)*maxLineSites S ≤ δ/3*m := by
    calc
      _ ≤ V.card*(e*δ/3*m) := mul_le_mul_of_nonneg_left s (by positivity)
      _ = (e*V.card)*(δ/3*m) := by ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right cost (show 0 ≤ δ/3*m by positivity)
  change _ ≤ sideCount S S (collisionPairs S K R) + 8*m*(sharedCarrierSites S L).card + m*V.card*maxLineSites S at bound
  change ((richUnmarked S R (e*m) K).card:ℝ) ≤ δ*m^2
  nlinarith only [bound,small,mul_le_mul_of_nonneg_left shared hm'.le,mul_le_mul_of_nonneg_left orient hm'.le]

private theorem NearExtremal.eventual_minimum {P : ℕ → Finset Plane} (h : NearExtremal P)
    {c : ℝ} (hc : 0 < c) (b : ℝ) :
    ∀ᶠ n in atTop, ∀ l ∈ largeCarriers (P n) (c*((P n).card:ℝ)^(2/3:ℝ)),
      b ≤ (exclusiveSites (P n) (largeCarriers (P n) (c*((P n).card:ℝ)^(2/3:ℝ))) l).card := by
  let C := 160^3*(1/c^3+1/c)
  have hC : 0 < C := by dsimp [C]; positivity
  let r (n : ℕ) := ((P n).card:ℝ)^(1/3:ℝ)
  have grow : Tendsto r atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
    (tendsto_natCast_atTop_atTop.comp h.growth)
  filter_upwards [grow.eventually_ge_atTop 1,grow.eventually_ge_atTop (80/c),
    grow.eventually_ge_atTop ((C+|b|)/c),h.growth.eventually_ge_atTop 1] with n h₁ h₂ h₃ hn l hl
  let m : ℝ := (P n).card
  let L := largeCarriers (P n) (c*m^(2/3:ℝ))
  have hn' : 1 ≤ m := by dsimp [m]; exact_mod_cast hn
  have eq : (r n)^2 = m^(2/3:ℝ) := by
    dsimp [r,m]; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have hc₂ := (div_le_iff₀ hc).mp h₂
  have hc₃ := (div_le_iff₀ hc).mp h₃
  have h80 : 80 ≤ c*m^(2/3:ℝ) := by
    rw [← eq]; nlinarith only [hc₂,mul_le_mul_of_nonneg_left (le_self_pow₀ h₁ (by decide : 2≠0)) hc.le]
  have HL : (L.card:ℝ) ≤ C*r n := large_carrier_count (P n) hc hn' h80
  have loss := exclusive_population_loss (P := P n) (proper_largeCarriers (P n) _) hl
  have rich := (mem_filter.mp hl).2
  change c*m^(2/3:ℝ) ≤ (lineOccupancy (P n) l:ℝ) at rich
  have loss' : (lineOccupancy (P n) l:ℝ) ≤ (exclusiveSites (P n) L l).card + (L.card:ℝ) := by exact_mod_cast loss
  rw [← eq] at rich
  change b ≤ ((exclusiveSites (P n) L l).card:ℝ)
  nlinarith only [rich,loss',HL,mul_le_mul_of_nonneg_right hc₃ (zero_le_one.trans h₁),
    mul_le_mul_of_nonneg_left h₁ (abs_nonneg b),le_abs_self b]

private theorem choose_terminal_cutoffs {z : ℝ} (hz : 0 < z) :
    ∃ (L d : ℕ) (u k e α : ℝ), 1 ≤ L ∧ L ≤ 2^d ∧ 80 ≤ z*L ∧ 0<u ∧ 1≤k ∧ 0<e ∧ 0<α ∧
      8*(2*(d:ℝ)+1)*u ≤ z/40 ∧ ((2:ℝ)^(d+1))^2 ≤ k*(z/40*u^2/2) ∧
      8*(overlapFactor (2*k))^2*e ≤ u ∧ 80*α ≤ z ∧ (targetFamilyCap k+2*k)*α ≤ u := by
  obtain ⟨L,hL⟩ := exists_nat_gt (80/z)
  have lpos : 0 < L := by exact_mod_cast (show 0 < (L:ℝ) from (show 0 < 80/z by positivity).trans hL)
  let u := (z/40)/(8*(2*(L:ℝ)+1))
  have hu : 0 < u := by dsimp [u]; positivity
  let k := max 1 (((2:ℝ)^(L+1))^2 / (z/40*u^2/2))
  have hk : 1 ≤ k := le_max_left ..
  have hk' : 0 < k := zero_lt_one.trans_le hk
  let D := 8*(overlapFactor (2*k))^2
  have hD : 0 < D := by dsimp [D,overlapFactor]; positivity
  let A := targetFamilyCap k+2*k
  have hA : 0 < A := by dsimp [A,targetFamilyCap,overlapFactor]; positivity
  let α := min (z/80) (u/A)
  have hal : 0 < α := lt_min (by positivity) (by positivity)
  have pow (n : ℕ) : n ≤ 2^n := by induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; have := pow_pos (by decide : 0 < (2:ℕ)) n; omega
  refine ⟨L,L,u,k,u/D,α,lpos,pow L,?_,hu,hk,by positivity,hal,?_,?_,?_,?_,?_⟩
  · have hh := (div_lt_iff₀ hz).mp hL; linarith only [hh]
  · dsimp [u]; rw [mul_div_cancel₀ _ (by positivity : (8*(2*(L:ℝ)+1))≠0)]
  · exact (div_le_iff₀ (by positivity)).mp (le_max_right ..)
  · change D*(u/D) ≤ u; rw [mul_div_cancel₀ _ hD.ne']
  · have hh : α ≤ z/80 := min_le_left ..; linarith
  · have hh := (le_div_iff₀ hA).mp (show α ≤ u/A from min_le_right ..); linarith only [hh]

/-- A near-extremal sequence with a fixed positive good weight eventually violates
the one-percent unmarked inequality for the concrete retained carriers. -/
theorem NearExtremal.retained_obstruction {P : ℕ → Finset Plane} (h : NearExtremal P)
    {z : ℝ} (hz : 0 < z) : ∃ e : ℝ, 0 < e ∧ ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop,
    let S := P n
    let m : ℝ := S.card
    let lines := largeCarriers S (c*m^(2/3:ℝ))
    let assign := siteAssignment S lines (retainedCarriers S lines (e*m))
    ∀ (v : Plane → ℝ → ℝ), (∀ x r, 0 ≤ v x r) → (∀ x r, v x r ≤ 1) →
      (∀ x ∈ S, ∀ y ∈ S, v x (dist x y) ≤ (51/50:ℝ)*v y (dist y x)) →
      z*m^2 ≤ pairWeightSum S (selectedBaseWeight S v id) →
      pairWeightSum S (selectedBaseWeight S v id) <
        100*pairWeightSum S (selectedBaseWeight S v (unmarkedFiber assign)) := by
  obtain ⟨L,d,u,k,e,α,hL,hLd,h80,hu,hk,he,hα,hcut,hfac,hsmall,hα₁,hα₂⟩ := choose_terminal_cutoffs hz
  refine ⟨e,he,?_⟩; intro c hc
  have grow : Tendsto (fun n => ((P n).card:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.growth
  filter_upwards [h.eventual_minimum hc (16*(overlapFactor (2*k))^2),
    h.lineFraction.eventually_lt_const hα,h.exceptional.eventually_lt_const (show 0 < z/200 by positivity),
    grow.eventually_ge_atTop (200/z),h.growth.eventually_ge_atTop 1] with n hmin hfrac hex hg hpos
  dsimp only
  let S := P n
  let m : ℝ := S.card
  let lines := largeCarriers S (c*m^(2/3:ℝ))
  let I := retainedCarriers S lines (e*m)
  let A := carrierAbscissae S lines
  let s : ℝ := maxLineSites S
  have mpos : 0 < m := Nat.cast_pos.mpr hpos
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have ssmall : s < α*m := (div_lt_iff₀ mpos).mp hfrac
  have mlarge : 200 ≤ m*z := (div_le_iff₀ hz).mp hg
  have herr : exceptionalPairs S < z/200*m^2 := (div_lt_iff₀ (sq_pos_of_pos mpos)).mp hex
  have proper := proper_largeCarriers S (c*m^(2/3:ℝ))
  have sub : I ⊆ lines := filter_subset ..
  have targets : Set.InjOn (fun i => (CarrierFrame.chart i).line) (I : Set PlanarLine) := by
    intro i hi j hj eq
    dsimp only at eq
    rwa [CarrierFrame.chart_line proper (sub hi),CarrierFrame.chart_line proper (sub hj)] at eq
  have eqCard (i) (hi : i ∈ I) : (A i).card = (exclusiveSites S lines i).card := carrierAbscissae_card proper (sub hi)
  have mass : ∑ i ∈ I, ((A i).card:ℝ) ≤ m := by
    have hm := exclusive_population_bound S lines sub
    have e' : ∑ i ∈ I, (A i).card = ∑ i ∈ I, (exclusiveSites S lines i).card := sum_congr rfl eqCard
    dsimp only [m]
    exact_mod_cast e' ▸ hm
  have maximum (i) (hi : i ∈ I) : ((A i).card:ℝ) ≤ s := by
    obtain ⟨a,b,_,eq⟩ := proper i (sub hi)
    rw [eqCard i hi]
    have hle : (exclusiveSites S lines i).card ≤ lineOccupancy S i := card_le_card sdiff_subset
    dsimp only [s]
    exact_mod_cast hle.trans (eq ▸ lineOccupancy_le_max S a b)
  have minimum (i) (hi : i ∈ I) : 16*(overlapFactor (2*k))^2 ≤ ((A i).card:ℝ) := by rw [eqCard i hi]; exact hmin i (sub hi)
  have hscale : 0 < targetFamilyCap k + 2*k := by
    have hk' : 0 < k := zero_lt_one.trans_le hk
    dsimp [targetFamilyCap,overlapFactor]; positivity
  have escape : (targetFamilyCap k+2*k)*s < u*m :=
    (mul_lt_mul_of_pos_left ssmall hscale).trans_le (by nlinarith only [mul_le_mul_of_nonneg_right hα₂ mpos.le])
  intro v hv hcap hswap hgood
  by_contra! hbad
  have hclip : 100*(m+exceptionalPairs S) ≤ pairWeightSum S (selectedBaseWeight S v id) := by
    apply le_trans _ hgood
    nlinarith only [herr,mul_le_mul_of_nonneg_right mlarge mpos.le]
  exact marked_carrier_obstruction (h.noFour n) I CarrierFrame.chart A _ targets
    (fun i hi _ hb => carrierAbscissae_sites proper (sub hi) hb)
    (fun _ _ _ ha => assignment_representation proper sub ha)
    v hv hcap hswap hbad hclip hpos hz hu hs hk hgood hL hLd h80
    (by nlinarith only [ssmall,mul_le_mul_of_nonneg_right hα₁ mpos.le])
    hcut hfac mass maximum minimum hsmall (fun _ hi => retained_orientation_bound proper (e*m) hi) escape

end
end ErdosPinnedDistances
