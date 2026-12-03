/-
Copyright 2026 The Formal Conjectures Authors.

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
module

public import FormalConjecturesForMathlib.Combinatorics.StableMarriage

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

@[expose] public section

/-!
# Stable marriage

A minimal finite model of the stable marriage problem with complete strict preferences.
-/

open scoped ENNReal

namespace PMF

/-- Uniform probability on a nonempty finite type using the pinned constructor. -/
noncomputable abbrev fintypeUniform (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  uniformOfFintype α

@[simp]
theorem fintypeUniform_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    fintypeUniform α a = (Fintype.card α : ℝ≥0∞)⁻¹ :=
  uniformOfFintype_apply a

end PMF
