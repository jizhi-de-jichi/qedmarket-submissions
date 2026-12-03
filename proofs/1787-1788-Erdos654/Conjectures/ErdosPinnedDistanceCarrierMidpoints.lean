import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic

/-! Finite popular-midpoint reduction for reflected source–target pairs. -/

namespace ErdosPinnedDistances
open Finset
open scoped Pointwise
noncomputable section
open Classical

/-- Ordered first bases of distinct pairs reflected about a specified midpoint. -/
def reflectedBases (B : Finset ℝ) (u : ℝ) := B.filter (fun b => 2*u-b ∈ B ∧ 2*u-b ≠ b)

def popularMidpoints (B : Finset ℝ) (N k : ℝ) : Finset ℝ :=
  ((B+B).image (· / 2)).filter (fun u => N ≤ 2*k*(reflectedBases B u).card)

def popularAbscissae (A B : Finset ℝ) (a o N k : ℝ) : Finset ℝ :=
  A.filter (fun x => a ≠ 0 ∧ o+a*x ∈ popularMidpoints B N k)

/-- Total reflected representations on a family of midpoints are at most |B|². -/
theorem reflected_midpoint_sum_le (B M : Finset ℝ) :
    ∑ u ∈ M, (reflectedBases B u).card ≤ B.card^2 := by
  let f : (Σ _ : ℝ, ℝ) → ℝ × ℝ := fun q => (q.2,2*q.1-q.2)
  have map : Set.MapsTo f (M.sigma (reflectedBases B)) ((B ×ˢ B : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    intro q hq
    obtain ⟨_,h⟩ := mem_sigma.mp hq
    obtain ⟨hb,hb',_⟩ := mem_filter.mp h
    exact mk_mem_product hb hb'
  have inj : Function.Injective f := by
    rintro ⟨u,b⟩ ⟨v,c⟩ h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    have e : u=v := by linarith
    subst v; rfl
  simpa only [card_sigma,card_product,sq] using card_le_card_of_injOn f map inj.injOn

theorem popular_midpoints_card {N k : ℝ} (hN : 0 < N) (hk : 0 ≤ k) (B : Finset ℝ)
    (hs : (B.card : ℝ) ≤ N) : ((popularMidpoints B N k).card : ℝ) ≤ 2*k*N := by
  let M := popularMidpoints B N k
  have low (u) (hu : u ∈ M) : N ≤ 2*k*(reflectedBases B u).card := (mem_filter.mp hu).2
  have high : (∑ u ∈ M, ((reflectedBases B u).card : ℝ)) ≤ (B.card : ℝ)^2 := by
    exact_mod_cast reflected_midpoint_sum_le B M
  have h := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  apply (mul_le_mul_iff_left₀ hN).mp
  calc
    _ ≤ 2*k*∑ u ∈ M, ((reflectedBases B u).card : ℝ) := h
    _ ≤ 2*k*(B.card : ℝ)^2 := by gcongr
    _ ≤ 2*k*N^2 := by gcongr
    _ = 2*k*N*N := by ring

theorem mem_popular_of_rich {B : Finset ℝ} {u N k : ℝ} (hN : 0 < N)
    (h : N ≤ 2*k*(reflectedBases B u).card) : u ∈ popularMidpoints B N k := by
  have pos : 0 < (reflectedBases B u).card := by
    by_contra! hz
    have he : (reflectedBases B u).card = 0 := by omega
    simp [he] at h
    linarith
  obtain ⟨b,hb⟩ := card_pos.mp pos
  obtain ⟨hb,hb',_⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨mem_image.mpr ⟨_,add_mem_add hb hb',by ring⟩,h⟩

/-- Counts reflected partners on target lines not perpendicular to their source. -/
def nonperpPartnerCount {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (A : ι → Finset ℝ) (B : κ → Finset ℝ) (a o : ι → κ → ℝ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, ∑ x ∈ A i,
    if a i j ≠ 0 then ((reflectedBases (B j) (o i j+a i j*x)).card : ℝ) else 0

/-- A positive density of reflected pairs forces positive mean occupancy of the popular
targets. All cardinality upper bounds use the same scale N. -/
theorem popular_abscissae_density {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (A : ι → Finset ℝ) (B : κ → Finset ℝ) (a o : ι → κ → ℝ) {N k : ℝ}
    (hN : 0 < N) (hk : 0 < k) (hA : ∀ i ∈ I, ((A i).card : ℝ) ≤ N)
    (hB : ∀ j ∈ J, ((B j).card : ℝ) ≤ N)
    (hraw : N^2*I.card*J.card ≤ k*nonperpPartnerCount I J A B a o) :
    N*I.card*J.card ≤ 2*k*∑ i ∈ I, ∑ j ∈ J,
      ((popularAbscissae (A i) (B j) (a i j) (o i j) N k).card : ℝ) := by
  let E := fun i j => popularAbscissae (A i) (B j) (a i j) (o i j) N k
  let c := fun i j x => ((reflectedBases (B j) (o i j+a i j*x)).card : ℝ)
  let cnt := fun i j x => if a i j ≠ 0 then c i j x else 0
  have point (i) (_ : i ∈ I) (j) (hj : j ∈ J) (x) (hx : x ∈ A i) :
      2*k*cnt i j x ≤ N + (if x ∈ E i j then 2*k*N else 0) := by
    have cap : c i j x ≤ N := (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans (hB j hj)
    by_cases ha : a i j = 0
    · simp only [cnt,ha,ne_eq,not_true_eq_false,ite_false,mul_zero]
      split <;> positivity
    by_cases hr : N ≤ 2*k*c i j x
    · have he : x ∈ E i j := mem_filter.mpr ⟨hx,ha,mem_popular_of_rich hN hr⟩
      rw [show cnt i j x = c i j x from ite_eq_left ha,ite_eq_left he]
      linarith [mul_le_mul_of_nonneg_left cap (show 0 ≤ 2*k by positivity)]
    · have he : x ∉ E i j := fun h => hr (mem_filter.mp (mem_filter.mp h).2.2).2
      rw [show cnt i j x = c i j x from ite_eq_left ha,ite_eq_right he,add_zero]
      exact le_of_lt (lt_of_not_ge hr)
  have per (i) (hi : i ∈ I) (j) (hj : j ∈ J) :
      2*k*(∑ x ∈ A i, cnt i j x) ≤ N^2 + 2*k*N*(E i j).card := by
    have h := sum_le_sum (point i hi j hj)
    have hc : (A i).filter (fun x => x ∈ E i j) = E i j := by ext x; simp [E,popularAbscissae]
    rw [← mul_sum,sum_add_distrib] at h
    conv_rhs at h => rw [← sum_filter,hc]
    simp only [sum_const,nsmul_eq_mul] at h
    nlinarith only [h,mul_le_mul_of_nonneg_right (hA i hi) hN.le]
  have h := sum_le_sum (fun i hi => sum_le_sum (per i hi))
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  change N^2*I.card*J.card ≤ k*(∑ i ∈ I, ∑ j ∈ J, ∑ x ∈ A i, cnt i j x) at hraw
  apply (mul_le_mul_iff_left₀ hN).mp
  change (N*I.card*J.card)*N ≤ (2*k*∑ i ∈ I, ∑ j ∈ J, ((E i j).card : ℝ))*N
  nlinarith only [h,hraw]

end
end ErdosPinnedDistances
