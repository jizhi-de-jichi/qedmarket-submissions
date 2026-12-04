/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Adapted 2026-12-04 as a scoped pinned comparison wrapper. See NOTICE. -/
module

import WisemanVCDim
public import FormalConjecturesForMathlib.Combinatorics.Additive.VCDim
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace VCDimConvex

lemma exists_exponential_bound_hasAddVCNDimAtMost_n_of_convex_rn_add_one :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ (n : ℕ) (hn : 1 ≤ n),
      ∀ C : Set (Fin (n + 1) → ℝ), Convex ℝ C → HasAddVCNDimAtMost C n (c ^ n) :=
  VCDimConvexLib.exists_exponential_bound_vcn_convex

lemma hasAddVCNDimAtMost_n_two_of_convex_rn_add_one :
    ∀ ⦃n : ℕ⦄, n ≠ 0 → ∀ ⦃C : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
      Convex ℝ C → HasAddVCNDimAtMost C n 3 :=
  fun _ hn _ hC => VCDimConvexLib.hasAddVCNDimAtMost_three_of_convex_euclidean hn hC

end VCDimConvex
