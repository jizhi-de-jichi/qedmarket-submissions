/-
Copyright (c) 2026 Yohann Bearzi. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.

Adapted to use the pinned theorem and predicate namespace. See NOTICE.
-/
module

public import Kourovka135c.ProOrderable

/-!
# Checks of the definition

The definition of `ProOrderable` is not trivially satisfied: no nontrivial finite group is
pro-orderable. In particular the statement cannot be witnessed by a cyclic group of prime order.
The group `K135c.G` is not commutative.
-/

public section

namespace Kourovka.Kourovka1_35c

/-- A nontrivial finite group is never pro-orderable. -/
theorem not_proOrderable_of_finite (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ¬ ProOrderable G := by
  intro h
  obtain ⟨s, hs, ⟨hl, _⟩, -⟩ := h (fun x y => x = y)
    { refl := fun _ => rfl, trans := fun _ _ _ => Eq.trans, antisymm := fun _ _ h _ => h }
    ⟨fun _ _ _ h => by rw [h], fun _ _ _ h => by rw [h]⟩
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have key : ∀ y : G, s 1 y → y = 1 := by
    intro y hy
    have up : ∀ n : ℕ, s y (y ^ (n + 1)) := by
      intro n
      induction n with
      | zero => simpa using hs.refl y
      | succ n ih =>
        have := hl y _ _ (hs.trans _ _ _ hy ih)
        simpa [pow_succ'] using this
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite y)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have := up m
    rw [← Nat.succ_eq_add_one, e] at this
    exact hs.antisymm _ _ this hy
  rcases hs.total 1 x with h1 | h1
  · exact hx (key x h1)
  · have := hl x⁻¹ _ _ h1
    simp at this
    exact hx (by simpa using key _ this)

/-- The group `K135c.G` is not commutative. -/
theorem exists_mul_ne_mul : ∃ x y : K135c.G, x * y ≠ y * x := by
  by_contra h
  push Not at h
  obtain ⟨x, hx, hx1⟩ := K135c.G_nontrivial
  -- a simple abelian group has prime order, hence torsion; a bi-ordered group is torsion free
  have hcomm : ∀ a b : K135c.G, a * b = b * a := h
  let i : CommGroup K135c.G := { (inferInstance : Group K135c.G) with mul_comm := hcomm }
  have hp : (Nat.card K135c.G).Prime := IsSimpleGroup.prime_card (α := K135c.G)
  have hpow : (⟨x, hx⟩ : K135c.G) ^ Nat.card K135c.G = 1 := pow_card_eq_one'
  have hxp : x ^ Nat.card K135c.G = 1 := congrArg Subtype.val hpow
  have hL : ∀ y : K135c.E, K135c.posL y → ∀ n : ℕ, K135c.posL (y ^ (n + 1)) := by
    intro y hy n
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      rw [pow_succ]
      exact ih.mul hy
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have not1 : ¬ K135c.posL (1 : K135c.E) := fun h1 => h1.not_inv (by simpa using h1)
  rcases K135c.posL_or (K135c.G_le hx) hx1 with h1 | h1
  · have := hL x h1 n
    rw [← Nat.succ_eq_add_one, ← hn, hxp] at this
    exact not1 this
  · have := hL _ h1 n
    rw [← Nat.succ_eq_add_one, ← hn, inv_pow, hxp, inv_one] at this
    exact not1 this

end Kourovka.Kourovka1_35c
