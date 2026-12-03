import Conjectures.ErdosPinnedDistanceTail
import Conjectures.ErdosPinnedDistanceNoFourSequence
import Conjectures.ErdosPinnedDistanceDisks
import Conjectures.ErdosPinnedDistanceWeakEmpirical
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! A tight normalization of arbitrary no-four-cocircular near-extremal nodes. -/

namespace ErdosPinnedDistances
open Finset Filter MeasureTheory Set
open scoped Topology ENNReal NNReal
noncomputable section
open Classical

def nodeDenom : ℕ := 10^48
def nodeCap : ℝ := 1 - (1/(10:ℝ)^16)^3

theorem nodeCap_mem : 0 < nodeCap ∧ nodeCap < 1 := by norm_num [nodeCap]

def normalizeSite (o : Plane) (d : ℝ) (x : Plane) := d⁻¹ • (x-o)

theorem normalizeSite_dist (o : Plane) {d : ℝ} (hd : 0 < d) (x y : Plane) :
    dist (normalizeSite o d x) (normalizeSite o d y) = dist x y/d := by
  simp [normalizeSite,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos hd,div_eq_inv_mul]

theorem dist_normalizeSite (o : Plane) {d : ℝ} (hd : 0 < d) (x y : Plane) :
    dist (normalizeSite o d x) y = dist x (d • y + o)/d := by
  have h : normalizeSite o d (d • y + o) = y := by simp [normalizeSite,smul_smul,hd.ne']
  simpa only [h] using normalizeSite_dist o hd x (d • y + o)

/-- Every set of at least two sites has a positive scale at which the unit disk
omits at most the fixed tail fraction and every radius-half disk has mass below the atom cap. -/
theorem choose_node_scale (P : Finset Plane) (hn : 2 ≤ P.card) :
    ∃ (o : Plane) (d : ℝ), 0 < d ∧
      ((P.filter (fun x => d < dist x o)).card:ℝ)/P.card ≤ (1/(10:ℝ)^16)^3 ∧
      ∀ z : Plane, ((P.filter (fun x => dist (normalizeSite o d x) z < 1/2)).card:ℝ)/P.card ≤ nodeCap := by
  let n := P.card
  let k := n - n/nodeDenom
  have hk0 : 2 ≤ k := by dsimp [k,n,nodeDenom]; omega
  have hkn : k ≤ P.card := Nat.sub_le ..
  obtain ⟨o,d,hd,hk,hmin⟩ := smallest_covering_disk P k hk0 hkn
  have hn0 : 0 < (P.card:ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : n/nodeDenom * nodeDenom ≤ n := Nat.div_mul_le_self ..
  have hrem : n < (n/nodeDenom+1)*nodeDenom := by simpa only [Nat.mul_comm nodeDenom] using Nat.lt_mul_div_succ n (show 0 < nodeDenom by norm_num [nodeDenom])
  refine ⟨o,d,hd,?_,?_⟩
  · have hsum : (inDisk P o d).card + (P.filter (fun x => d < dist x o)).card = n := by
      simpa [inDisk,not_le,n] using P.card_filter_add_card_filter_not (fun x => dist x o ≤ d)
    have hb : (P.filter (fun x => d < dist x o)).card * nodeDenom ≤ P.card := by
      apply le_trans _ hdiv; apply Nat.mul_le_mul_right; dsimp [k] at hk; omega
    apply (div_le_iff₀ hn0).mpr
    have hreal : (((P.filter (fun x => d < dist x o)).card):ℝ)*(nodeDenom:ℝ) ≤ P.card := by exact_mod_cast hb
    norm_num [nodeDenom] at hreal ⊢
    linarith
  · intro z
    let Q := P.filter (fun x => dist (normalizeSite o d x) z < 1/2)
    have hs : Q ⊆ inDisk P (d • z + o) (d/2) := by
      intro x hx
      obtain ⟨hxP,hxD⟩ := mem_filter.mp hx
      rw [dist_normalizeSite o hd,div_lt_iff₀ hd] at hxD
      exact mem_filter.mpr ⟨hxP,by linarith⟩
    have hq : Q.card < k := by
      by_contra! hu
      linarith [hmin _ _ (hu.trans (Finset.card_le_card hs))]
    have hupper : Q.card * nodeDenom + n ≤ n * nodeDenom := by
      have h' : Q.card + (n/nodeDenom+1) ≤ n := by dsimp [k] at hq; omega
      have h'' := Nat.mul_le_mul_right nodeDenom h'
      rw [Nat.add_mul] at h''
      omega
    apply (div_le_iff₀ hn0).mpr
    have hreal : (Q.card:ℝ)*(nodeDenom:ℝ)+P.card ≤ (P.card:ℝ)*(nodeDenom:ℝ) := by exact_mod_cast hupper
    change (Q.card:ℝ) ≤ nodeCap * P.card
    norm_num [nodeDenom,nodeCap] at hreal ⊢
    linarith

end
end ErdosPinnedDistances
