import Conjectures.ErdosPinnedDistanceNormalizeNode
import Conjectures.ErdosPinnedDistanceAtomChildren
import Conjectures.ErdosPinnedDistanceAtomMass
import Conjectures.ErdosPinnedDistanceCarrierPinLimit
import Conjectures.ErdosPinnedDistanceHullRootRanks

/-! Shrinking children of an atom inherit the no-four near-extremal estimates. -/

namespace ErdosPinnedDistances
open Finset Filter Set MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
open Classical

/-- The child consists of raw sites whose normalized position lies in the chosen closed disk. -/
def zoomSites (P : Finset Plane) (o : Plane) (d : ℝ) (z : Plane) (r : ℝ) :=
  P.filter (fun x => dist (normalizeSite o d x) z ≤ r)

theorem zoomSites_raw (P : Finset Plane) (o : Plane) {d : ℝ} (hd : 0 < d) (z : Plane) (r : ℝ) :
    zoomSites P o d z r = P.filter (fun x => dist x (d • z + o) ≤ r*d) := by
  ext x
  simp only [zoomSites,mem_filter,dist_normalizeSite o hd,div_le_iff₀ hd]

/-- At fixed scale the only loss of internal good pairs comes from the threefold shell. -/
theorem zoomSites_exceptional (P : Finset Plane) (hP : NoFourCocircular P) (o : Plane)
    {d : ℝ} (hd : 0 < d) (z : Plane) {r : ℝ} (hr : 0 ≤ r) :
    let Q := zoomSites P o d z r
    let B := zoomSites P o d z (3*r)
    exceptionalPairs Q ≤ exceptionalPairs P + 3*Q.card*((B.card:ℝ)-Q.card) := by
  dsimp only
  rw [zoomSites_raw P o hd z r,zoomSites_raw P o hd z (3*r)]
  let c := d • z + o
  let t := r*d
  let Q := P.filter (fun x => dist x c ≤ t)
  let B := P.filter (fun x => dist x c ≤ 3*t)
  let H := P.filter (fun x => t < dist x c ∧ dist x c ≤ 3*t)
  have sub : Q ⊆ B := by
    intro x hx
    obtain ⟨hP,hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hP,hx.trans (by dsimp [t]; linarith [mul_nonneg hr hd.le])⟩
  have eq : H = B \ Q := by
    ext x
    simp only [H,B,Q,mem_filter,Finset.mem_sdiff]
    grind
  have card : (H.card:ℝ) = B.card - Q.card := by
    have h : (H.card : ℝ) + Q.card = B.card := by rw [eq]; exact_mod_cast card_sdiff_add_card_eq_card sub
    linarith
  have cost : exceptionalPairs Q ≤ exceptionalPairs P+3*Q.card*H.card := disk_child_exceptionalPairs P hP c t
  rw [card] at cost
  simpa only [Q,B,c,t,mul_assoc] using cost

/-- Positive relative child mass and a vanishing relative shell suffice to retain
near-extremality, with cardinality and exceptional pairs normalized by the child. -/
theorem nearExtremal_zoomSites {P : ℕ → Finset Plane} (near : NearExtremal P)
    (hp : ∀ n, (P n).Nonempty) (o : ℕ → Plane) (d r : ℕ → ℝ) (hd : ∀ n, 0 < d n)
    (hr : ∀ n, 0 < r n) (z : Plane) {m : ℝ} (hm : 0 < m)
    (inside : Tendsto (fun n => ((zoomSites (P n) (o n) (d n) z (r n)).card:ℝ)/(P n).card) atTop (𝓝 m))
    (outer : Tendsto (fun n => ((zoomSites (P n) (o n) (d n) z (3*r n)).card:ℝ)/(P n).card) atTop (𝓝 m)) :
    NearExtremal (fun n => zoomSites (P n) (o n) (d n) z (r n)) := by
  let Q n := zoomSites (P n) (o n) (d n) z (r n)
  let B n := zoomSites (P n) (o n) (d n) z (3*r n)
  let p n : ℝ := (P n).card
  let q n : ℝ := (Q n).card
  let b n : ℝ := (B n).card
  have pp n : 0 < p n := Nat.cast_pos.mpr (hp n).card_pos
  have iq : Tendsto (fun n => q n/p n) atTop (𝓝 m) := inside
  have ib : Tendsto (fun n => b n/p n) atTop (𝓝 m) := outer
  have pg : Tendsto p atTop atTop := tendsto_natCast_atTop_atTop.comp near.growth
  have qg : Tendsto q atTop atTop := (iq.pos_mul_atTop hm pg).congr fun n => div_mul_cancel₀ _ (pp n).ne'
  have zero : Tendsto (fun n => (exceptionalPairs (P n)/(p n)^2 +
        3*(q n/p n)*(b n/p n-q n/p n))/(q n/p n)^2) atTop (𝓝 0) := by
    have H := (near.exceptional.add ((iq.const_mul 3).mul (ib.sub iq))).div (iq.pow 2) (pow_ne_zero _ hm.ne')
    rw [sub_self,mul_zero,add_zero,zero_div] at H
    exact H.congr fun _ => rfl
  refine ⟨fun n x t => (Finset.card_le_card (filter_subset_filter _ (filter_subset ..))).trans (near.noFour n x t),
    (tendsto_natCast_atTop_iff (R := ℝ)).mp qg,?_⟩
  apply squeeze_zero' _ _ zero
  · exact Eventually.of_forall fun n => by
      apply div_nonneg _ (sq_nonneg _)
      unfold exceptionalPairs
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  · filter_upwards [iq.eventually_const_lt hm] with n positive
    have hq : 0 < q n := (div_pos_iff_of_pos_right (pp n)).mp positive
    have cost := zoomSites_exceptional (P n) (near.noFour n) (o n) (hd n) z (hr n).le
    change exceptionalPairs (Q n) ≤ exceptionalPairs (P n)+3*q n*(b n-q n) at cost
    calc
      _ ≤ (exceptionalPairs (P n)+3*q n*(b n-q n))/(q n)^2 :=
        div_le_div_of_nonneg_right cost (sq_nonneg _)
      _ = _ := by field_simp [(pp n).ne',hq.ne']

theorem zoomSites_fraction (P : Finset Plane) (hp : P.Nonempty) (o : Plane) (d : ℝ) (z : Plane) (r : ℝ) :
    (empirical P hp (normalizeSite o d) : Measure Plane).real (closedBall z r) =
      ((zoomSites P o d z r).card:ℝ)/P.card := by
  rw [Measure.real,empirical_apply _ _ _ _ isClosed_closedBall.measurableSet,ENNReal.toReal_div]
  rfl

end
end ErdosPinnedDistances
