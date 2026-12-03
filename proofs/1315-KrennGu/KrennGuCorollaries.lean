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

/- These corollaries use the pinned all-orders proof in KrennGuProof.lean. -/
module

public import KrennGuProof
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace MonochromaticQuantumGraph

theorem eqSystem8_no_solution_d3 :
    ¬ ∃ W : WeightsN 8 3 ℂ, EqSystemN 8 3 W :=
  eqSystem_no_solution_ge6_ge3 8 3 (by norm_num) (by decide) (by norm_num)

theorem eqSystem10_no_solution_d3 :
    ¬ ∃ W : WeightsN 10 3 ℂ, EqSystemN 10 3 W :=
  eqSystem_no_solution_ge6_ge3 10 3 (by norm_num) (by decide) (by norm_num)

theorem eqSystem10_no_solution_d4 :
    ¬ ∃ W : WeightsN 10 4 ℂ, EqSystemN 10 4 W :=
  eqSystem_no_solution_ge6_ge3 10 4 (by norm_num) (by decide) (by norm_num)

theorem eqSystem10_no_solution_d5 :
    ¬ ∃ W : WeightsN 10 5 ℂ, EqSystemN 10 5 W :=
  eqSystem_no_solution_ge6_ge3 10 5 (by norm_num) (by decide) (by norm_num)

theorem eqSystem10_no_solution_d6 :
    ¬ ∃ W : WeightsN 10 6 ℂ, EqSystemN 10 6 W :=
  eqSystem_no_solution_ge6_ge3 10 6 (by norm_num) (by decide) (by norm_num)

theorem eqSystem10_no_solution_d7 :
    ¬ ∃ W : WeightsN 10 7 ℂ, EqSystemN 10 7 W :=
  eqSystem_no_solution_ge6_ge3 10 7 (by norm_num) (by decide) (by norm_num)

theorem eqSystem12_no_solution_d3 :
    ¬ ∃ W : WeightsN 12 3 ℂ, EqSystemN 12 3 W :=
  eqSystem_no_solution_ge6_ge3 12 3 (by norm_num) (by decide) (by norm_num)

theorem eqSystem14_no_solution_d3 :
    ¬ ∃ W : WeightsN 14 3 ℂ, EqSystemN 14 3 W :=
  eqSystem_no_solution_ge6_ge3 14 3 (by norm_num) (by decide) (by norm_num)

theorem eqSystem16_no_solution_d3 :
    ¬ ∃ W : WeightsN 16 3 ℂ, EqSystemN 16 3 W :=
  eqSystem_no_solution_ge6_ge3 16 3 (by norm_num) (by decide) (by norm_num)

theorem eqSystem8_no_solution_d3_real :
    ¬ ∃ W : WeightsN 8 3 ℝ, EqSystemN 8 3 W := by
  rintro ⟨W, hW⟩
  exact eqSystem8_no_solution_d3 ⟨_, hW.map Complex.ofRealHom Function.injective_id⟩

theorem eqSystem10_no_solution_d3_real :
    ¬ ∃ W : WeightsN 10 3 ℝ, EqSystemN 10 3 W := by
  rintro ⟨W, hW⟩
  exact eqSystem10_no_solution_d3 ⟨_, hW.map Complex.ofRealHom Function.injective_id⟩

theorem eqSystem_no_solution_ge6_ge3_real :
    ∀ N D : Nat, N ≥ 6 → Even N → D ≥ 3 →
      ¬ ∃ W : WeightsN N D ℝ, EqSystemN N D W := by
  rintro N D hN heven hD ⟨W, hW⟩
  exact eqSystem_no_solution_ge6_ge3 N D hN heven hD
    ⟨_, hW.map Complex.ofRealHom Function.injective_id⟩

end MonochromaticQuantumGraph
