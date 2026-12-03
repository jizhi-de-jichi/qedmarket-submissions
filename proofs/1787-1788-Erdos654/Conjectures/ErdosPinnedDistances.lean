import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

/-! Finite counting and stability for Erdős's one-third pinned-distance problem. -/

namespace ErdosPinnedDistances

open Finset AffineSubspace
open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable section
open Classical

def radii (P : Finset Plane) (x : Plane) := (P.erase x).image (dist x)

def pinnedCount (P : Finset Plane) (x : Plane) := (radii P x).card

def fiber (P : Finset Plane) (x : Plane) (r : ℝ) :=
  (P.erase x).filter (fun y => dist x y = r)

def NoThreeCollinear (P : Finset Plane) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear ℝ ({a, b, c} : Set Plane)

def NoFourCocircular (P : Finset Plane) : Prop :=
  ∀ (c : Plane) (r : ℝ), (P.filter (fun p => dist c p = r)).card ≤ 3

/-- A fixed ordered pair of distinct bases has at most two equidistant pins. -/
theorem bisector_card_le_two {P : Finset Plane} (h : NoThreeCollinear P)
    {a b : Plane} (hab : a ≠ b) :
    (P.filter (fun x => dist x a = dist x b)).card ≤ 2 := by
  let L := perpBisector a b
  have hL : L.direction ≠ ⊤ := by
    rw [Ne, AffineSubspace.direction_eq_top_iff_of_nonempty perpBisector_nonempty]
    exact mt perpBisector_eq_top.mp hab
  have hd := Submodule.finrank_lt hL
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rw [hdim] at hd
  have hc : Collinear ℝ (L : Set Plane) := by
    rw [collinear_iff_finrank_le_one, ← L.direction_eq_vectorSpan]
    omega
  by_contra! H
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := Finset.two_lt_card_iff.mp H
  simp only [mem_filter] at hu hv hw
  apply h u hu.1 v hv.1 w hw.1 huv huw hvw
  apply hc.subset
  exact Set.insert_subset (mem_perpBisector_iff_dist_eq.mpr hu.2)
    (Set.insert_subset (mem_perpBisector_iff_dist_eq.mpr hv.2)
      (Set.singleton_subset_iff.mpr (mem_perpBisector_iff_dist_eq.mpr hw.2)))

theorem sum_fiber_card (P : Finset Plane) (x : Plane) :
    ∑ r ∈ radii P x, (fiber P x r).card = (P.erase x).card :=
  (card_eq_sum_card_image (dist x) (P.erase x)).symm

/-- Sum a statistic once per base by first grouping bases by their distance. -/
private theorem group_by_radius (P : Finset Plane) (x : Plane) (f : ℝ → ℝ) :
    ∑ r ∈ radii P x, ((fiber P x r).card : ℝ) * f r =
      ∑ a ∈ P.erase x, f (dist x a) := by
  calc
    _ = ∑ r ∈ radii P x, ∑ a ∈ fiber P x r, f (dist x a) := by
      apply sum_congr rfl
      intro r _
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl (fun a ha => congrArg f (mem_filter.mp ha).2.symm)
    _ = _ := sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem (dist x) ha) _

/-- Centered ordered isosceles triangles, counted first by pin and then by base pair. -/
theorem isosceles_double_count (P : Finset Plane) :
    ∑ x ∈ P, ∑ r ∈ radii P x, ((fiber P x r).card : ℝ) * ((fiber P x r).card - 1 : ℝ) =
      ∑ a ∈ P, ∑ b ∈ P.erase a, ((P.filter (fun x => dist x a = dist x b)).card : ℝ) := by
  let I (x a b : Plane) : ℝ := if b ≠ a ∧ dist x b = dist x a then 1 else 0
  have atBase (x a : Plane) (ha : a ∈ P.erase x) :
      ((fiber P x (dist x a)).card : ℝ) - 1 = ∑ b ∈ P, I x a b := by
    have hm : a ∈ fiber P x (dist x a) := mem_filter.mpr ⟨ha, rfl⟩
    have he : (fiber P x (dist x a)).erase a =
        P.filter (fun b => b ≠ a ∧ dist x b = dist x a) := by
      ext b
      simp only [fiber, mem_erase, mem_filter]
      by_cases hb : b = x
      · subst b
        simp
      · tauto
    have H := congrArg (fun s : Finset Plane => (s.card : ℝ)) he
    rw [card_erase_of_mem hm, Nat.cast_sub (card_pos.mpr ⟨a, hm⟩), Nat.cast_one] at H
    simpa [I, Finset.sum_boole] using H
  have atPin (x : Plane) :
      ∑ r ∈ radii P x, ((fiber P x r).card : ℝ) * ((fiber P x r).card - 1 : ℝ) =
        ∑ a ∈ P, ∑ b ∈ P, I x a b := by
    rw [group_by_radius P x (fun r => ((fiber P x r).card : ℝ) - 1)]
    rw [sum_congr rfl (fun a ha => atBase x a ha)]
    apply sum_erase
    simp [I, ne_comm]
  simp_rw [atPin]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  have hz : ∑ x ∈ P, I x a a = 0 := by simp [I]
  rw [← sum_erase P hz]
  apply sum_congr rfl
  intro b hb
  have hne : b ≠ a := (mem_erase.mp hb).1
  simp only [I, Finset.sum_boole]
  congr 2
  ext x
  simp only [mem_filter]
  tauto

def totalCount (P : Finset Plane) : ℝ := ∑ x ∈ P, (pinnedCount P x : ℝ)

def pairMass (P : Finset Plane) : ℝ := (P.card : ℝ) * (P.card - 1 : ℝ)

/-- Ordered pin–base pairs whose radius class does not have exactly three sites. -/
def exceptionalPairs (P : Finset Plane) : ℝ :=
  ∑ x ∈ P, ∑ a ∈ P.erase x, if (fiber P x (dist x a)).card = 3 then 0 else 1

private theorem erase_card_real {P : Finset Plane} {x : Plane} (hx : x ∈ P) :
    ((P.erase x).card : ℝ) = (P.card : ℝ) - 1 := by
  rw [card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨x, hx⟩), Nat.cast_one]

theorem fiber_mass (P : Finset Plane) :
    ∑ x ∈ P, ∑ r ∈ radii P x, ((fiber P x r).card : ℝ) = pairMass P := by
  calc
    _ = ∑ x ∈ P, ((P.card : ℝ) - 1) := by
      apply sum_congr rfl
      intro x hx
      rw [← Nat.cast_sum, sum_fiber_card, erase_card_real hx]
    _ = _ := by simp [pairMass]; ring

theorem isosceles_le {P : Finset Plane} (h : NoThreeCollinear P) :
    ∑ x ∈ P, ∑ r ∈ radii P x, ((fiber P x r).card : ℝ) * ((fiber P x r).card - 1 : ℝ) ≤
      2 * pairMass P := by
  rw [isosceles_double_count]
  calc
    _ ≤ ∑ a ∈ P, ∑ _b ∈ P.erase a, (2 : ℝ) := by
      gcongr with a ha b hb
      exact_mod_cast bisector_card_le_two h (mem_erase.mp hb).1.symm
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul]
      rw [sum_congr rfl (fun a ha => congrArg (· * (2 : ℝ)) (erase_card_real ha))]
      simp [pairMass]
      ring

/-- The quadratic stability inequality in the no-three-collinear proof. -/
theorem squared_defect_le {P : Finset Plane} (h : NoThreeCollinear P) :
    ∑ x ∈ P, ∑ r ∈ radii P x, ((fiber P x r).card - 3 : ℝ)^2 ≤
      9 * totalCount P - 3 * pairMass P := by
  have hpoly (t : ℝ) : (t-3)^2 = t*(t-1) - 5*t + 9 := by ring
  simp_rw [hpoly, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp only [sum_const, nsmul_eq_mul]
  rw [fiber_mass]
  have hc : ∑ x ∈ P, ((radii P x).card : ℝ) * 9 = totalCount P * 9 := by
    rw [← sum_mul]; rfl
  rw [hc]
  linarith [isosceles_le h]

private theorem bad_weight_sq (t : ℕ) :
    (t : ℝ) * (if t = 3 then 0 else 1) ≤ 4 * ((t : ℝ)-3)^2 := by
  rcases le_or_gt t 3 with h | h
  · interval_cases t <;> norm_num
  · have ht : (4 : ℝ) ≤ t := by exact_mod_cast h
    simp [Nat.ne_of_gt h]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show (0 : ℝ) ≤ 4 * t - 9 by linarith)]

theorem exceptionalPairs_le_of_noThree {P : Finset Plane} (h : NoThreeCollinear P) :
    exceptionalPairs P ≤ 12 * (3 * totalCount P - pairMass P) := by
  unfold exceptionalPairs
  calc
    _ = ∑ x ∈ P, ∑ r ∈ radii P x, ((fiber P x r).card : ℝ) *
        (if (fiber P x r).card = 3 then 0 else 1) := by
      apply sum_congr rfl
      intro x _
      exact (group_by_radius P x (fun r => if (fiber P x r).card = 3 then 0 else 1)).symm
    _ ≤ ∑ x ∈ P, ∑ r ∈ radii P x, 4 * ((fiber P x r).card - 3 : ℝ)^2 := by
      apply sum_le_sum fun x _ => sum_le_sum fun r _ => ?_
      exact bad_weight_sq _
    _ ≤ _ := by
      simp_rw [← mul_sum]
      linarith [squared_defect_le h]

theorem fiber_card_le_three {P : Finset Plane} (h : NoFourCocircular P) (x : Plane) (r : ℝ) :
    (fiber P x r).card ≤ 3 := by
  exact (card_le_card (filter_subset_filter _ (erase_subset x P))).trans (h x r)

theorem exceptionalPairs_le_of_noFour {P : Finset Plane} (h : NoFourCocircular P) :
    exceptionalPairs P ≤ 2 * (3 * totalCount P - pairMass P) := by
  unfold exceptionalPairs
  calc
    _ = ∑ x ∈ P, ∑ r ∈ radii P x, ((fiber P x r).card : ℝ) *
        (if (fiber P x r).card = 3 then 0 else 1) := by
      apply sum_congr rfl
      intro x _
      exact (group_by_radius P x (fun r => if (fiber P x r).card = 3 then 0 else 1)).symm
    _ ≤ ∑ x ∈ P, ∑ r ∈ radii P x, (6 - 2 * ((fiber P x r).card : ℝ)) := by
      gcongr with x hx r hr
      generalize ht : (fiber P x r).card = t
      have hle := ht ▸ fiber_card_le_three h x r
      interval_cases t <;> norm_num
    _ = _ := by
      simp_rw [sum_sub_distrib, ← mul_sum]
      simp only [sum_const, nsmul_eq_mul]
      rw [fiber_mass, ← sum_mul]
      change totalCount P * 6 - 2 * pairMass P = _
      ring

theorem finite_one_third {P : Finset Plane} (h : NoThreeCollinear P ∨ NoFourCocircular P) :
    pairMass P ≤ 3 * totalCount P := by
  have h0 : 0 ≤ exceptionalPairs P := by
    unfold exceptionalPairs
    exact sum_nonneg fun x _ => sum_nonneg fun a _ => by split <;> norm_num
  rcases h with h | h
  · linarith [exceptionalPairs_le_of_noThree h]
  · linarith [exceptionalPairs_le_of_noFour h]

/-- Number of pin–radius classes of a specified size. -/
def classCount (P : Finset Plane) (j : ℕ) : ℝ :=
  ∑ x ∈ P, ∑ r ∈ radii P x, if (fiber P x r).card = j then 1 else 0

/-- The exact slack identity in the arbitrary-collinearity proof. -/
theorem noFour_slack_identity {P : Finset Plane} (h : NoFourCocircular P) :
    3 * totalCount P - pairMass P = 2 * classCount P 1 + classCount P 2 := by
  have oneSum : totalCount P = ∑ x ∈ P, ∑ _r ∈ radii P x, (1 : ℝ) := by
    simp [totalCount, pinnedCount]
  rw [oneSum, ← fiber_mass]
  unfold classCount
  simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro r hr
  have hp : 0 < (fiber P x r).card := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have hc := fiber_card_le_three h x r
  generalize (fiber P x r).card = t at *
  interval_cases t <;> norm_num

/-- Under either geometric hypothesis, a single estimate controls exceptional pairs. -/
theorem exceptionalPairs_le {P : Finset Plane} (h : NoThreeCollinear P ∨ NoFourCocircular P) :
    exceptionalPairs P ≤ 12 * (3 * totalCount P - pairMass P) := by
  have hslack := finite_one_third h
  rcases h with h | h
  · exact exceptionalPairs_le_of_noThree h
  · linarith [exceptionalPairs_le_of_noFour h]

/-- The converse estimate uses only the partition of the other sites into radii. -/
theorem slack_le_exceptionalPairs (P : Finset Plane) :
    3 * totalCount P - pairMass P ≤ 2 * exceptionalPairs P := by
  have hmass := fiber_mass P
  have oneSum : totalCount P = ∑ x ∈ P, ∑ _r ∈ radii P x, (1 : ℝ) := by
    simp [totalCount, pinnedCount]
  rw [oneSum, ← hmass]
  unfold exceptionalPairs
  conv_rhs =>
    enter [2, 2, x]
    rw [← group_by_radius P x (fun r => if (fiber P x r).card = 3 then 0 else 1)]
  simp_rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum fun x _ => sum_le_sum fun r hr => ?_
  have hp : 0 < (fiber P x r).card := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  split
  · rename_i he
    norm_num [he]
  · have : (1 : ℝ) ≤ (fiber P x r).card := by exact_mod_cast hp
    linarith

/-- The headline theorem with its original absolute constants and disjunctive hypothesis. -/
def MeanGap : Prop :=
  ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ P : Finset Plane, N ≤ P.card →
    (NoThreeCollinear P ∨ NoFourCocircular P) →
      (1 / 3 + η) * (P.card : ℝ)^2 < totalCount P

/-- The geometric obstruction needed by both proofs, expressed as a fraction of all ordered pairs. -/
def ExceptionalDensityGap : Prop :=
  ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ ∀ P : Finset Plane, N ≤ P.card →
    (NoThreeCollinear P ∨ NoFourCocircular P) →
      δ * (P.card : ℝ)^2 ≤ exceptionalPairs P

theorem meanGap_iff_exceptionalDensityGap : MeanGap ↔ ExceptionalDensityGap := by
  constructor
  · rintro ⟨η, N, hη, h⟩
    refine ⟨η, N, hη, fun P hN hg => ?_⟩
    have hd := h P hN hg
    have he := slack_le_exceptionalPairs P
    unfold pairMass at he
    nlinarith [mul_nonneg hη.le (sq_nonneg (P.card : ℝ))]
  · rintro ⟨δ, N, hδ, h⟩
    obtain ⟨M : ℕ, hM⟩ := exists_nat_gt (24 / δ)
    refine ⟨δ/72, max N M, by positivity, fun P hN hg => ?_⟩
    have hd := h P (le_trans (le_max_left _ _) hN) hg
    have he := exceptionalPairs_le hg
    have hm : M ≤ P.card := le_trans (le_max_right _ _) hN
    have hn : 24 / δ < (P.card : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hm)
    have hpos : (0 : ℝ) < P.card := lt_trans (by positivity : 0 < 24 / δ) hn
    have hlarge := mul_pos (sub_pos.mpr ((div_lt_iff₀ hδ).mp hn)) hpos
    unfold pairMass at he
    nlinarith

/-- Passing from the average to Erdős's single-pin conclusion preserves the same constant. -/
theorem large_pin_of_mean {P : Finset Plane} {c : ℝ}
    (h : c * (P.card : ℝ)^2 < totalCount P) :
    ∃ x ∈ P, c * P.card < pinnedCount P x := by
  by_contra! hf
  have hle := sum_le_sum hf
  simp only [sum_const, nsmul_eq_mul] at hle
  unfold totalCount at h
  nlinarith

end
end ErdosPinnedDistances
