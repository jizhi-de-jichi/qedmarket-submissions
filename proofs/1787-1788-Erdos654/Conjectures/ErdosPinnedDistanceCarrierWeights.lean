import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Finite weighted swapping in Appendix C of the arbitrary-collinearity proof. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

/-- The weight used to localize a pin and a base near a point on a limiting chain. -/
def carrierWeight {E : Type*} [PseudoMetricSpace E] (a : E) (R τ : ℝ) (ψ : ℝ → ℝ)
    (x y : E) : ℝ :=
  Real.exp (-(dist x a / R)) * ψ (dist x y / (τ * R))

theorem carrierWeight_swap {E : Type*} [PseudoMetricSpace E] {a x y : E}
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) {ψ : ℝ → ℝ} (hψ : ∀ t, 0 ≤ ψ t)
    (hsupp : ∀ t, 1 ≤ t → ψ t = 0) :
    carrierWeight a R τ ψ x y ≤ Real.exp τ * carrierWeight a R τ ψ y x := by
  unfold carrierWeight
  rw [dist_comm y x]
  by_cases hdist : dist x y < τ * R
  · have hsub : dist y a / R - dist x a / R ≤ τ := by
      rw [← sub_div,div_le_iff₀ hR]
      linarith [dist_triangle_left y a x]
    rw [← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (hψ _)
  · rw [hsupp _ (by rw [le_div_iff₀ (mul_pos hτ hR)]; simpa using le_of_not_gt hdist)]
    simp

/-- A weight depending on a base only through its distance preserves label exchangeability. -/
theorem carrierWeight_radial {E : Type*} [PseudoMetricSpace E] {a x y z : E}
    {R τ : ℝ} {ψ : ℝ → ℝ} (h : dist x y = dist x z) :
    carrierWeight a R τ ψ x y = carrierWeight a R τ ψ x z := by simp [carrierWeight,h]

section
variable {ι : Type*} (P : Finset ι)

/-- Sum over the ordered site pairs, including pairs with identical coordinates. -/
def pairWeightSum (f : ι → ι → ℝ) : ℝ := ∑ x ∈ P, ∑ y ∈ P, f x y

/-- Restrict a finite pin–base weight to an event. -/
def onPairEvent (e : ι → ι → Prop) (f : ι → ι → ℝ) (x y : ι) : ℝ :=
  if e x y then f x y else 0

private theorem pair_mono {f g : ι → ι → ℝ} (h : ∀ x ∈ P, ∀ y ∈ P, f x y ≤ g x y) :
    pairWeightSum P f ≤ pairWeightSum P g :=
  sum_le_sum fun x hx => sum_le_sum fun y hy => h x hx y hy

private theorem pair_add (f g : ι → ι → ℝ) :
    pairWeightSum P (fun x y => f x y + g x y) = pairWeightSum P f + pairWeightSum P g := by
  simp [pairWeightSum,sum_add_distrib]

private theorem pair_mul (c : ℝ) (f : ι → ι → ℝ) :
    pairWeightSum P (fun x y => c * f x y) = c * pairWeightSum P f := by
  simp [pairWeightSum,mul_sum]

private theorem pair_swap (f : ι → ι → ℝ) :
    pairWeightSum P (fun x y => f y x) = pairWeightSum P f := sum_comm

private theorem event_swap {w : ι → ι → ℝ} {L : ℝ} (hw : ∀ x ∈ P, ∀ y ∈ P, w x y ≤ L*w y x)
    (e : ι → ι → Prop) :
    pairWeightSum P (onPairEvent e w) ≤ L*pairWeightSum P (onPairEvent (fun x y => e y x) w) := by
  rw [← pair_swap P (onPairEvent (fun x y => e y x) w), ← pair_mul]
  exact pair_mono P fun x hx y hy => by
    by_cases h : e x y <;> simp [onPairEvent,h,hw x hx y hy]

private theorem event_restore {w g : ι → ι → ℝ} (hgw : ∀ x ∈ P, ∀ y ∈ P, g x y ≤ w x y)
    (e : ι → ι → Prop) :
    pairWeightSum P (onPairEvent e w) ≤
      pairWeightSum P (onPairEvent e g) + pairWeightSum P (fun x y => w x y - g x y) := by
  rw [← pair_add]
  exact pair_mono P fun x hx y hy => by
    by_cases h : e x y <;> simp [onPairEvent,h,hgw x hx y hy]

/-- With a one-percent error in both the marked-label estimate and the independent-pair
approximation, at least one twentieth of the total weight has a marked target no larger
than A times its source. The two marking hypotheses are the exchangeability bounds for
three labels when at least two labels are marked off the exceptional event. -/
theorem comparable_marked_weight {w g m : ι → ι → ℝ} {e : ℝ} {J : Set ι}
    (size : ι → ℕ) (A : ℕ) (hA : 1 ≤ A)
    (hm : ∀ x ∈ P, ∀ y ∈ P, 0 ≤ m x y)
    (hmg : ∀ x ∈ P, ∀ y ∈ P, m x y ≤ g x y)
    (hgw : ∀ x ∈ P, ∀ y ∈ P, g x y ≤ w x y)
    (hsupp : ∀ x ∈ P, ∀ y ∈ P, y ∉ J → m x y = 0)
    (hswap : ∀ x ∈ P, ∀ y ∈ P, w x y ≤ (51/50 : ℝ)*w y x)
    (herr : 100*e ≤ pairWeightSum P g)
    (hmissing : 100*pairWeightSum P (fun x y => w x y - g x y) ≤ pairWeightSum P g)
    (hmark : 2*(pairWeightSum P g - e) ≤ 3*pairWeightSum P m)
    (hpinmark : 2*(pairWeightSum P (onPairEvent (fun x _ => x ∈ J) g) - e) ≤
      3*pairWeightSum P (onPairEvent (fun x _ => x ∈ J) m)) :
    pairWeightSum P g ≤ 20*pairWeightSum P
      (onPairEvent (fun x y => x ∈ J ∧ size y ≤ A*size x) m) := by
  let large := fun x y => x ∈ J ∧ y ∈ J ∧ A*size x < size y
  let rev := fun x y => large y x
  have hmw x hx y hy : m x y ≤ w x y := (hmg x hx y hy).trans (hgw x hx y hy)
  have hw x hx y hy : 0 ≤ w x y := (hm x hx y hy).trans (hmw x hx y hy)
  have hr := event_restore P hgw (fun x _ => x ∈ J)
  have htarget := event_swap P hswap (fun _ y => y ∈ J)
  have htm : pairWeightSum P m ≤ pairWeightSum P (onPairEvent (fun _ y => y ∈ J) w) := by
    apply pair_mono
    intro x hx y hy
    by_cases h : y ∈ J
    · simpa [onPairEvent,h] using hmw x hx y hy
    · simp [onPairEvent,h,hsupp x hx y hy h]
  have hrev : pairWeightSum P (onPairEvent large w) ≤ (51/50 : ℝ)*pairWeightSum P (onPairEvent rev w) :=
    event_swap P hswap large
  have hsplit : pairWeightSum P (onPairEvent large w) + pairWeightSum P (onPairEvent rev w) ≤
      pairWeightSum P (onPairEvent (fun x _ => x ∈ J) w) := by
    rw [← pair_add]
    apply pair_mono
    intro x hx y hy
    have hax : size x ≤ A * size x := Nat.le_mul_of_pos_left _ hA
    have hay : size y ≤ A * size y := Nat.le_mul_of_pos_left _ hA
    by_cases hl : large x y
    · have hjx : x ∈ J := hl.1
      have hxy := hl.2.2
      have hn : ¬rev x y := fun h => by
        have hyx := h.2.2
        omega
      simp [onPairEvent,hl,hn,hjx]
    · by_cases ht : rev x y
      · have hjx : x ∈ J := ht.2.1
        simp [onPairEvent,hl,ht,hjx]
      · by_cases hjx : x ∈ J <;> simp [onPairEvent,hl,ht,hjx,hw x hx y hy]
  have hsmall : pairWeightSum P (onPairEvent (fun x _ => x ∈ J) m) ≤
      pairWeightSum P (onPairEvent (fun x y => x ∈ J ∧ size y ≤ A*size x) m) +
      pairWeightSum P (onPairEvent large w) := by
    rw [← pair_add]
    apply pair_mono
    intro x hx y hy
    by_cases hjx : x ∈ J
    · by_cases hle : size y ≤ A*size x
      · simp [large,onPairEvent,hjx,hle,not_lt_of_ge hle]
      · by_cases hjy : y ∈ J
        · simpa [large,onPairEvent,hjx,hle,hjy,lt_of_not_ge hle] using hmw x hx y hy
        · simp [large,onPairEvent,hjx,hle,hjy,hsupp x hx y hy hjy]
    · simp [large,onPairEvent,hjx]
  have hg : 0 ≤ pairWeightSum P g :=
    sum_nonneg fun x hx => sum_nonneg fun y hy => (hm x hx y hy).trans (hmg x hx y hy)
  linarith only [hg,hr,htarget,htm,hrev,hsplit,hsmall,herr,hmissing,hmark,hpinmark]

end
end
end ErdosPinnedDistances
