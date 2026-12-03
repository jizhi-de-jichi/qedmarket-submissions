/-
Statement definitions adapted from FormalConjectures/Wikipedia/Kakeya.lean.
Copyright 2025 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
Connects the centered-segment statement in OpenAI's Kakeya development with the
affine-segment statement in Qedmarket problem 1904. The dimension-one case is
proved here. In higher dimensions, the last theorem takes the upstream result
as an explicit argument.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Kakeya

def IsKakeya {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ v, ‖v‖ = 1 → ∃ a, affineSegment ℝ a (a + v) ⊆ S

def KakeyaSetConjectureDim (n : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin n)), IsKakeya S → dimH S = n

end Kakeya

namespace KakeyaPort

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def ContainsCenteredSegments {n : ℕ} (S : Set (Space n)) : Prop :=
  ∀ v : Space n, ‖v‖ = 1 → ∃ x : Space n,
    {y | ∃ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), y = x + t • v} ⊆ S

theorem centered_of_affine {n : ℕ} {S : Set (Space n)}
    (h : Kakeya.IsKakeya S) : ContainsCenteredSegments S := by
  intro v hv
  obtain ⟨a, ha⟩ := h v hv
  refine ⟨a + (1 / 2 : ℝ) • v, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  apply ha
  have ht' : (1 / 2 : ℝ) + t ∈ Icc 0 1 :=
    ⟨neg_le_iff_add_nonneg'.mp ht.1, by
      calc
        1 / 2 + t ≤ 1 / 2 + 1 / 2 := add_le_add le_rfl ht.2
        _ = 1 := add_halves 1⟩
  refine ⟨1 / 2 + t, ht', ?_⟩
  rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, add_smul]
  ac_rfl

theorem dimension_one {S : Set (Space 1)} (h : Kakeya.IsKakeya S) :
    dimH S = 1 := by
  let v : Space 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  obtain ⟨a, ha⟩ := h v hv
  have hv_ne : v ≠ 0 := fun hv0 => zero_ne_one (by simpa only [hv0, norm_zero] using hv)
  have ha_ne : a ≠ a + v := fun he => hv_ne (add_left_cancel (by simpa only [add_zero] using he.symm))
  rw [affineSegment_eq_segment] at ha
  refine le_antisymm ?_ ((Real.dimH_segment ha_ne).ge.trans (dimH_mono ha))
  calc
    dimH S ≤ dimH (univ : Set (Space 1)) := dimH_mono (subset_univ S)
    _ = 1 := by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin, Nat.cast_one]

theorem dimension_from_centered
    (upstream : ∀ n : ℕ, 2 ≤ n → ∀ S : Set (Space n),
      ContainsCenteredSegments S → dimH S = n)
    (n : ℕ) (hn : 0 < n) : Kakeya.KakeyaSetConjectureDim n := by
  intro S h
  rcases le_or_gt 2 n with h₂ | h₂
  · exact upstream n h₂ S (centered_of_affine h)
  · have hn₁ : n = 1 := Nat.le_antisymm (Nat.le_of_lt_succ h₂) hn
    subst n
    exact (dimension_one h).trans Nat.cast_one.symm

end KakeyaPort
