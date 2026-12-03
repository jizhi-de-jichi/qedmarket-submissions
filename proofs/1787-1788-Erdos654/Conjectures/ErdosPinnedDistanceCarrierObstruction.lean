import Conjectures.ErdosPinnedDistanceCarrierComparable
import Conjectures.ErdosPinnedDistanceCarrierGroupGeometry

/-! The finite marked-carrier contradiction underlying Appendix C. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

def targetFamilyCap (k : ℝ) :=
  8*(overlapFactor (2*k))^2*(1+(reflectedDoublingFactor (2*k))^2)*(16*(overlapFactor (2*k))^2)^3

/-- Dense comparable reflected carrier pairs contradict sparse source orientations.
The population cap, minimum carrier size, and orientation cutoff are precisely the
conditions that become eventual at the end of Appendix C. -/
theorem no_dense_comparable_partners {ι : Type*} {P : Finset Plane} (hP : NoFourCocircular P)
    (I : Finset ι) (D : ι → CarrierFrame) (A : ι → Finset ℝ)
    (targets : Set.InjOn (fun i => (D i).line) (I : Set ι))
    (sites : ∀ i ∈ I, ∀ b ∈ A i, (D i).site b ∈ P)
    {N δ u e s k : ℝ} (hN : 0 < N) (hδ : 0 < δ) (hu : 0 < u) (hs : 0 ≤ s) (hk : 1 ≤ k)
    {L d : ℕ} (hL : L ≤ 2^d) (cutoff : 8*(2*(d : ℝ)+1)*u ≤ δ)
    (densityFactor : ((2:ℝ)^(d+1))^2 ≤ k*(δ*u^2/2))
    (mass : ∑ i ∈ I, ((A i).card : ℝ) ≤ N) (maximum : ∀ i ∈ I, ((A i).card : ℝ) ≤ s)
    (minimum : ∀ i ∈ I, 16*(overlapFactor (2*k))^2 ≤ ((A i).card : ℝ))
    (small : 8*(overlapFactor (2*k))^2*e ≤ u)
    (orient : ∀ i ∈ I, (∑ j ∈ I.filter (fun j => (D i).parallel (D j)), ((A j).card : ℝ)) ≤ e*N)
    (escape : (targetFamilyCap k + 2*k)*s < u*N) :
    (assignedPartnerCount I D A (fun i j => (A j).card ≤ L*(A i).card ∧ (A i).card ≤ L*(A j).card) : ℝ)
      < δ*N^2 := by
  let size := fun i => (A i).card
  let rel := fun i j => size j ≤ L*size i ∧ size i ≤ L*size j
  let C := fun i j => ∑ t ∈ A i, ((reflectedBases (A j) ((D j).projection ((D i).site t))).card : ℝ)
  let w := fun i j => if rel i j then C i j else 0
  have hK : 0 < overlapFactor (2*k) := by dsimp [overlapFactor]; positivity
  have hpos (i) (hi : i ∈ I) : 0 < size i := by
    have h := minimum i hi
    exact_mod_cast (show (0:ℝ) < (A i).card from (show 0 < 16*(overlapFactor (2*k))^2 by positivity).trans_le h)
  have Cpos i j : 0 ≤ C i j := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have Ccap i j : C i j ≤ (size i : ℝ)*size j := by
    have pt (t) (_ : t ∈ A i) : ((reflectedBases (A j) ((D j).projection ((D i).site t))).card : ℝ) ≤ (A j).card :=
      Nat.cast_le.mpr (card_le_card (filter_subset ..))
    simpa only [C,size,sum_const,nsmul_eq_mul] using sum_le_sum pt
  have cap i (_ : i ∈ I) j (_ : j ∈ I) : w i j ≤ (size i : ℝ)*size j := by
    dsimp only [w]
    split
    · exact Ccap i j
    · positivity
  have supp i (_ : i ∈ I) j (_ : j ∈ I) (hn : ¬(size i ≤ L*size j ∧ size j ≤ L*size i)) : w i j=0 := by
    have hr : ¬rel i j := fun h => hn ⟨h.2,h.1⟩
    simp only [w,hr,ite_false]
  by_contra! dense
  have raw : δ*N^2 ≤ ∑ i ∈ I, ∑ j ∈ I, w i j := by
    apply dense.trans_eq
    rw [assignedPartnerCount_sum]
  obtain ⟨g,h,gh,hg,mg,mh,weight⟩ := dense_comparable_block I size w hN hδ hu hL cutoff mass cap supp raw
  let G := carrierGroup I size g
  let H := carrierGroup I size h
  let T := (2:ℝ)^(max g h+1)
  have hGN : G.Nonempty := by
    by_contra! empty
    change u*N ≤ ∑ i ∈ G, (size i : ℝ) at mg
    rw [empty,sum_empty] at mg
    exact (mul_pos hu hN).not_ge mg
  have hHN : H.Nonempty := by
    by_contra! empty
    change u*N ≤ ∑ i ∈ H, (size i : ℝ) at mh
    rw [empty,sum_empty] at mh
    exact (mul_pos hu hN).not_ge mh
  have gSize (i) (hi : i ∈ G) : ((A i).card : ℝ) ≤ T := by
    have hh := (dyadic_group_range hi (hpos _ (mem_filter.mp hi).1)).2.le
    exact (show ((A i).card : ℝ) ≤ (2:ℝ)^(g+1) by exact_mod_cast hh).trans
      (pow_le_pow_right₀ (by norm_num) (by omega : g+1 ≤ max g h+1))
  have hSize (i) (hi : i ∈ H) : ((A i).card : ℝ) ≤ T := by
    have hh := (dyadic_group_range hi (hpos _ (mem_filter.mp hi).1)).2.le
    exact (show ((A i).card : ℝ) ≤ (2:ℝ)^(h+1) by exact_mod_cast hh).trans
      (pow_le_pow_right₀ (by norm_num) (by omega : h+1 ≤ max g h+1))
  have hT : 16*(overlapFactor (2*k))^2 ≤ T := by
    obtain ⟨i,hi⟩ := hGN
    exact (minimum i (mem_filter.mp hi).1).trans (gSize _ hi)
  have countCap : u*N ≤ (H.card : ℝ)*s := by
    apply mh.trans
    simpa using sum_le_sum (s := H) (fun i hi => maximum i (mem_filter.mp hi).1)
  have capPos : 0 ≤ targetFamilyCap k := by
    dsimp only [targetFamilyCap]
    positivity
  have big : targetFamilyCap k < H.card ∧ 2*k ≤ H.card := by
    constructor
    · by_contra! hn
      nlinarith only [countCap,escape,mul_le_mul_of_nonneg_right hn hs,
        mul_nonneg (show 0 ≤ 2*k by linarith) hs]
    · by_contra! hn
      nlinarith only [countCap,escape,mul_le_mul_of_nonneg_right hn.le hs,mul_nonneg capPos hs]
  have popG : (G.card : ℝ)*T ≤ (2:ℝ)^(d+1)*N := comparable_group_population I size hg mass hpos
  have popH : (H.card : ℝ)*T ≤ (2:ℝ)^(d+1)*N := by
    simpa only [T,max_comm h g] using comparable_group_population I size gh mass hpos
  have sum_le : (∑ i ∈ G, ∑ j ∈ H, w i j) ≤ reflectedPartnerCount G H D D A A := by
    apply sum_le_sum
    intro i _
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro j _
    dsimp only [w]
    split <;> first | exact le_rfl | exact Cpos i j
  have groupDense : T^2*G.card*H.card ≤ k*reflectedPartnerCount G H D D A A := by
    have hab := mul_le_mul popG popH (mul_nonneg (Nat.cast_nonneg _) (by dsimp [T]; positivity))
      (show 0 ≤ (2:ℝ)^(d+1)*N by positivity)
    nlinarith only [hab,mul_le_mul_of_nonneg_right densityFactor (sq_nonneg N),
      mul_le_mul_of_nonneg_left (weight.trans sum_le) (show 0 ≤ k by linarith)]
  have f := few_parallel_in_heavy_group I D size g hK small hN.le hpos orient mg
  exact big.1.not_ge (euclidean_carrier_family_bound hP G H hGN hHN D D A A
    (targets.mono (filter_subset ..)) (fun i hi => sites i (mem_filter.mp hi).1)
    hk hT big.2 gSize hSize (fun i hi => card_pos.mp (hpos i (mem_filter.mp hi).1)) f groupDense)


private theorem balance_contradiction {N s M z L G one cmp : ℝ}
    (hN : 0 < N) (hM : 0 ≤ M) (hm : M ≤ N) (hs : 0 ≤ s) (hL : 0 < L)
    (hz : z*N^2 ≤ G) (h80 : 80 ≤ z*L) (h80s : 80*s ≤ z*N)
    (hmark : G ≤ 20*one) (hloss : L*one ≤ L*cmp + M^2 + L*M*s)
    (hd : cmp < z/40*N^2) : False := by
  have hh := mul_le_mul_of_nonneg_left (hz.trans hmark) hL.le
  have hM2 := pow_le_pow_left₀ hM hm 2
  have hMs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hs) hL.le
  have h₁ := mul_le_mul_of_nonneg_right h80 (sq_nonneg N)
  have h₂ := mul_le_mul_of_nonneg_right h80s (mul_nonneg hL.le hN.le)
  have h₃ := mul_lt_mul_of_pos_left hd hL
  nlinarith only [hh,hM2,hMs,h₁,h₂,h₃,hloss]

/-- Finite analytic input to Appendix C. If a good circle has a marked side except
for one percent of its localized mass, the represented carriers cannot simultaneously
satisfy the large-size, small maximum population, and diffuse-orientation bounds. -/
theorem marked_carrier_obstruction {ι : Type*} {P : Finset Plane} (hP : NoFourCocircular P)
    (I : Finset ι) (D : ι → CarrierFrame) (A : ι → Finset ℝ) (assign : Plane → Option ι)
    (targets : Set.InjOn (fun i => (D i).line) (I : Set ι))
    (sites : ∀ i ∈ I, ∀ b ∈ A i, (D i).site b ∈ P)
    (repr : ∀ x ∈ P, ∀ i, assign x = some i → i ∈ I ∧ ∃ t ∈ A i, (D i).site t = x)
    (v : Plane → ℝ → ℝ) (hv : ∀ x r, 0 ≤ v x r) (hcap : ∀ x r, v x r ≤ 1)
    (hswap : ∀ x ∈ P, ∀ y ∈ P, v x (dist x y) ≤ (51/50 : ℝ)*v y (dist y x))
    (hbad : 100*pairWeightSum P (selectedBaseWeight P v (unmarkedFiber assign)) ≤
      pairWeightSum P (selectedBaseWeight P v id))
    (hclip : 100*(P.card+exceptionalPairs P) ≤ pairWeightSum P (selectedBaseWeight P v id))
    {z u e s k : ℝ} (hN : 0 < P.card) (hz : 0 < z) (hu : 0 < u) (hs : 0 ≤ s) (hk : 1 ≤ k)
    (hgood : z*(P.card : ℝ)^2 ≤ pairWeightSum P (selectedBaseWeight P v id))
    {L d : ℕ} (hL : 1 ≤ L) (hLd : L ≤ 2^d) (h80 : 80 ≤ z*L) (h80s : 80*s ≤ z*P.card)
    (cutoff : 8*(2*(d : ℝ)+1)*u ≤ z/40) (factor : ((2:ℝ)^(d+1))^2 ≤ k*(z/40*u^2/2))
    (mass : ∑ i ∈ I, ((A i).card : ℝ) ≤ P.card) (maximum : ∀ i ∈ I, ((A i).card : ℝ) ≤ s)
    (minimum : ∀ i ∈ I, 16*(overlapFactor (2*k))^2 ≤ ((A i).card : ℝ))
    (small : 8*(overlapFactor (2*k))^2*e ≤ u)
    (orient : ∀ i ∈ I, (∑ j ∈ I.filter (fun j => (D i).parallel (D j)), ((A j).card : ℝ)) ≤ e*P.card)
    (escape : (targetFamilyCap k + 2*k)*s < u*P.card) : False := by
  have marked := marked_mass_forces_carrier_partners P I D A assign repr L hL v hv hcap hswap hbad hclip
  have loss := imbalance_loss_bound hP I D A targets sites L hs maximum
  have noDense := no_dense_comparable_partners hP I D A targets sites (by exact_mod_cast hN)
    (show 0 < z/40 by positivity) hu hs hk hLd cutoff factor mass maximum minimum small orient escape
  exact balance_contradiction (by exact_mod_cast hN)
    (sum_nonneg fun i (_ : i ∈ I) => Nat.cast_nonneg (A i).card) mass hs
    (by exact_mod_cast (show 0 < L by omega)) hgood h80 h80s marked loss noDense

end
end ErdosPinnedDistances
