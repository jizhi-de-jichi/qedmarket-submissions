import Conjectures.ErdosPinnedDistance
import Conjectures.ErdosPinnedDistanceIncidencePlane

/-! Near-extremal sequences and uniform vanishing of the maximum line fraction. -/

namespace ErdosPinnedDistances
open Finset Filter
open scoped Topology
noncomputable section
open Classical

structure NearExtremal (P : ℕ → Finset Plane) : Prop where
  noFour : ∀ n, NoFourCocircular (P n)
  growth : Tendsto (fun n => (P n).card) atTop atTop
  exceptional : Tendsto (fun n => exceptionalPairs (P n)/((P n).card:ℝ)^2) atTop (𝓝 0)

theorem nearExtremal_of_noFour_failure (h : ¬NoFourMeanGap) :
    ∃ P : ℕ → Finset Plane, (∀ n, n+1 ≤ (P n).card) ∧ NearExtremal P := by
  unfold NoFourMeanGap at h
  push Not at h
  let t (k : ℕ) := 1/((k:ℝ)+1)
  have ht (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  choose P hN hP hD using fun k => h (t k) (k+1) (ht k)
  refine ⟨P,hN,hP,tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hN k)) tendsto_id,?_⟩
  have tlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply squeeze_zero (g := fun k => 8*t k) _ _ (by simpa using tlim.const_mul 8)
  · intro k; apply div_nonneg _ (sq_nonneg _)
    unfold exceptionalPairs
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  · intro k
    let n : ℝ := (P k).card
    have hn : (k:ℝ)+1 ≤ n := by dsimp [n]; exact_mod_cast hN k
    have hp : 0 < n := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 1 ≤ t k*n := by
      dsimp [t]; rw [one_div_mul_eq_div]; exact (one_le_div (by positivity)).mpr hn
    have H := exceptionalPairs_le_of_noFour (hP k)
    change exceptionalPairs (P k) ≤ 2*(3*totalCount (P k)-n*(n-1)) at H
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    have hD' : totalCount (P k) ≤ (1/3+t k)*n^2 := hD k
    nlinarith only [H,hD',mul_le_mul_of_nonneg_right h1 hp.le]

/-- A maximum over all collinear subsets, including empty and singleton sets. -/
def maxLineSites (P : Finset Plane) := (P.powerset.filter (fun T : Finset Plane => Collinear ℝ (T : Set Plane))).sup card

theorem NearExtremal.lineFraction {P : ℕ → Finset Plane} (h : NearExtremal P) :
    Tendsto (fun n => (maxLineSites (P n):ℝ)/(P n).card) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,N,H⟩ := collinear_sparsity_of_near_extremal he
  have herr := h.exceptional.eventually_lt_const (by linarith : 0 < δ)
  filter_upwards [h.growth.eventually_ge_atTop (max 1 N),herr] with n hn he'
  let S := P n
  have hn' : 0 < (S.card:ℝ) := Nat.cast_pos.mpr ((le_max_left 1 N).trans hn)
  have bad : exceptionalPairs S < δ*(S.card:ℝ)^2 := (div_lt_iff₀ (sq_pos_of_pos hn')).mp he'
  have slack := slack_le_exceptionalPairs S
  unfold pairMass at slack
  have hd : totalCount S ≤ (1/3+δ)*(S.card:ℝ)^2 := by nlinarith [mul_pos hδ (sq_pos_of_pos hn')]
  let F := S.powerset.filter (fun T : Finset Plane => Collinear ℝ (T : Set Plane))
  have hF : F.Nonempty := ⟨∅,by simp [F,collinear_empty]⟩
  obtain ⟨T,hT,hm⟩ := exists_mem_eq_sup' hF card
  have hm' : T.card = maxLineSites S := hm.symm.trans (sup'_eq_sup hF card)
  have hlt := H S ((le_max_right 1 N).trans hn) (h.noFour n) hd T
    (mem_powerset.mp (mem_filter.mp hT).1) (mem_filter.mp hT).2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hn').mpr
  rwa [← hm']

end
end ErdosPinnedDistances
