/-
Copyright (c) 2026 Yohann Bearzi. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.

Adapted to use the pinned theorem and predicate namespace. See NOTICE.
-/
module

public import Kourovka135c

/-!
# Solution

The definitions `Kourovka.Kourovka1_35c.IsBiInvariant` and `Kourovka.Kourovka1_35c.ProOrderable` are in
`Kourovka135c/Defs.lean`. The group is `K135c.G`, defined in `Kourovka135c/Localize.lean`.
-/

public section

namespace Kourovka.Kourovka1_35c

/-- There is a simple pro-orderable group. -/
theorem kourovka_1_35c :
    ∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧ ProOrderable G :=
  ⟨K135c.G, inferInstance, inferInstance, K135c.G_proOrderable⟩

end Kourovka.Kourovka1_35c
