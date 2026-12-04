/-
Copyright (c) 2023 María Inés de Frutos-Fernández. All rights reserved.
Copyright (c) 2024 Salvatore Mercuri, María Inés de Frutos-Fernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing

/-! Idèle definitions backported from Mathlib v4.34.1 without redeclaring the adele rings. -/

@[expose] public section

noncomputable section

namespace IsDedekindDomain.FiniteAdeleRing

open IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K]

lemma cofinite_mem_adicCompletionIntegers (a : FiniteAdeleRing R K) : ∀ᶠ v in Filter.cofinite,
    a v ∈ v.adicCompletionIntegers K := a.2

theorem finite_valued_one_lt (a : FiniteAdeleRing R K) : {v | 1 < Valued.v (a v)}.Finite := by
  simpa [mem_adicCompletionIntegers] using a.cofinite_mem_adicCompletionIntegers

theorem hasFiniteMulSupport_valued (a : (FiniteAdeleRing R K)ˣ) :
    (fun v ↦ Valued.v (a.1 v)).HasFiniteMulSupport := by
  simp only [Function.HasFiniteMulSupport, Function.mulSupport, ne_eq]
  exact FiniteAdeleRing.unitsEquiv_finite_valued_eq_one _

variable (K) in
/-- The embedding of the completion at a finite place into the finite adele ring. -/
@[simps!]
def ofAdicCompletion (v : HeightOneSpectrum R) : v.adicCompletion K →* FiniteAdeleRing R K :=
  letI := Classical.decEq (HeightOneSpectrum R)
  { toFun := RestrictedProduct.mulSingle (fun w => w.adicCompletionIntegers K) v
    map_one' := RestrictedProduct.mulSingle_one ..
    map_mul' := RestrictedProduct.mulSingle_mul _ v }

end IsDedekindDomain.FiniteAdeleRing

namespace NumberField

open IsDedekindDomain

namespace InfiniteAdeleRing

open InfinitePlace

variable {K : Type*} [Field K]

/-- The embedding of the completion `Kᵥ` at an infinite place `v` into the infinite adele ring. -/
@[simps!]
def ofCompletion (v : InfinitePlace K) : v.Completion →* InfiniteAdeleRing K :=
  letI := Classical.decEq (InfinitePlace K)
  MonoidHom.mulSingle Completion v

end InfiniteAdeleRing

namespace AdeleRing

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- The embedding of the completion `Kᵥ` at an infinite place `v` into the adele ring. -/
@[simps!]
def ofCompletion (v : InfinitePlace K) : v.Completion →* 𝔸[R, K] :=
  .prod (InfiniteAdeleRing.ofCompletion v) 1

/-- The embedding of the completion `Kᵥ` at a finite place `v` into the adele ring. -/
@[simps!]
def ofAdicCompletion (v : HeightOneSpectrum R) : v.adicCompletion K →* 𝔸[R, K] :=
  .prod 1 (FiniteAdeleRing.ofAdicCompletion K v)

end AdeleRing

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

open scoped AdeleRing

/-- The idele group is the group of units of the adele ring. -/
abbrev IdeleGroup := 𝔸[R, K]ˣ

namespace IdeleGroup

/-- The map from `Kˣ` to the idele group of `K`. The image is the subgroup of principal ideles. -/
@[simps!]
def unitEmbedding : Kˣ →* IdeleGroup R K :=
  Units.map (algebraMap K 𝔸[R, K]).toMonoidHom

/-- The map from the completion `Kᵥ` at an infinite place `v` to the idele group. -/
@[simps!]
def ofCompletion (v : InfinitePlace K) : v.Completionˣ →* IdeleGroup R K :=
  Units.map (AdeleRing.ofCompletion R K v)

/-- The map from the completion `Kᵥ` at a finite place `v` to the idele group. -/
@[simps!]
def ofAdicCompletion (v : HeightOneSpectrum R) : (v.adicCompletion K)ˣ →* IdeleGroup R K :=
  Units.map (AdeleRing.ofAdicCompletion R K v)

/-- The subgroup of principal ideles `(x)ᵥ` where `x ∈ Kˣ`. -/
abbrev principalSubgroup : Subgroup (IdeleGroup R K) :=
  (IdeleGroup.unitEmbedding R K).range

end IdeleGroup

/-- The idele class group is the quotient of the idele group by the subgroup of principal ideles. -/
abbrev IdeleClassGroup := IdeleGroup R K ⧸ IdeleGroup.principalSubgroup R K

namespace IdeleClassGroup

/-- The map from the completion `Kᵥ` at an infinite place `v` to the idele class group. -/
@[simps!]
def ofCompletion (v : InfinitePlace K) : v.Completionˣ →* IdeleClassGroup R K :=
  (QuotientGroup.mk' (IdeleGroup.principalSubgroup R K)).comp (IdeleGroup.ofCompletion R K v)

/-- The map from the completion `Kᵥ` at a finite place `v` to the idele class group. -/
@[simps!]
def ofAdicCompletion (v : HeightOneSpectrum R) : (v.adicCompletion K)ˣ →* IdeleClassGroup R K :=
  (QuotientGroup.mk' (IdeleGroup.principalSubgroup R K)).comp (IdeleGroup.ofAdicCompletion R K v)

end IdeleClassGroup

end NumberField
