/-
Copyright (c) 2026 Yohann Bearzi. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.

Adapted to use the pinned theorem and predicate namespace. See NOTICE.
-/
module

public import Mathlib

/-!
# Definitions

The definitions `IsBiInvariant` and `ProOrderable` are copied from
`FormalConjectures/Kourovka/1_35c.lean` in `google-deepmind/formal-conjectures`
(Copyright 2026 The Formal Conjectures Authors, Apache License 2.0).
-/

@[expose] public section

namespace Kourovka.Kourovka1_35c

/-- A relation on a group is bi-invariant if it is preserved by both left and
right multiplication. -/
def IsBiInvariant (G : Type*) [Group G] (r : G → G → Prop) : Prop :=
  (∀ g a b, r a b → r (g * a) (g * b)) ∧
  (∀ g a b, r a b → r (a * g) (b * g))

/--
`ProOrderable G` means every bi-invariant partial order extends to a
bi-invariant linear order.
-/
def ProOrderable (G : Type*) [Group G] : Prop :=
  ∀ r : G → G → Prop,
    IsPartialOrder G r →
    IsBiInvariant G r →
    ∃ s : G → G → Prop,
      IsLinearOrder G s ∧ IsBiInvariant G s ∧ ∀ x y, r x y → s x y

end Kourovka.Kourovka1_35c
