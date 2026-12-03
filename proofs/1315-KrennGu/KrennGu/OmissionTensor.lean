/-
Copyright 2026 Rishi Rajasekaran.
Released under Apache 2.0 license.
Adapted to Lean v4.34.0-rc2 and its pinned Mathlib API. See NOTICE.
-/

module

public import KrennGu.RetainedBinary
public import KrennGu.OmissionCancellation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharZero.Infinite

/-! # The actual binary omission tensor of a ternary source -/

@[expose] public section

section OmissionDegree

/-! # Extracting and polarizing the quadratic omitted coefficient -/

namespace KrennAllOrders.OmissionDegree

open scoped BigOperators
open MatchingModel SiteAlgebra EvenResponse

variable {K : Type} [Field K] [CharZero K]

/-- A finite even series which is constant at every scalar has zero quadratic
coefficient. There is no limit or convergence argument. -/
theorem quadratic_coefficient_zero_of_constant_even_series
    (k : ℕ) (c : ℕ → K)
    (hconstant : ∀ t : K, (∑ r ∈ Finset.range (k + 2), c r * t ^ (2 * r)) = c 0) :
    c 1 = 0 := by
  classical
  let P : Polynomial K := ∑ r ∈ Finset.range (k + 2),
    Polynomial.C (c r) * Polynomial.X ^ (2 * r)
  have hP : P = Polynomial.C (c 0) := by
    apply Polynomial.funext
    intro t
    simpa only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using hconstant t
  have hc := congrArg (fun p : Polynomial K => p.coeff 2) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C] at hc
  rw [Finset.sum_eq_single 1] at hc
  · simpa using hc
  · intro r _ hr
    simp [hr]
  · simp

omit [CharZero K] in
/-- Scaling a physical row scales its divided powers with the exact degree. -/
theorem dividedPower_C_mul {σ : Type} (P : MvPolynomial σ K) (a : K) (n : ℕ) :
    dividedPower (K := K) (MvPolynomial.C a * P) n =
      MvPolynomial.C (a ^ n) * dividedPower (K := K) P n := by
  simp only [dividedPower, Algebra.algebraMap_self, RingHom.id_apply,
    mul_pow, map_pow]
  ring

/-- Constancy of the actual finite even response along every scaled row forces
the literal squared-row omission coefficient to vanish. -/
theorem squared_row_coefficient_zero {σ : Type}
    (k : ℕ) (Q L : MvPolynomial σ K) (m : σ →₀ ℕ)
    (hconstant : ∀ t : K,
      MvPolynomial.coeff m (evenResponse (K := K) (k + 1) Q (MvPolynomial.C t * L)) =
        MvPolynomial.coeff m (dividedPower (K := K) Q (k + 1))) :
    MvPolynomial.coeff m (L ^ 2 * dividedPower (K := K) Q k) = 0 := by
  classical
  let c : ℕ → K := fun r => MvPolynomial.coeff m (dividedPower (K := K) L (2 * r) * dividedPower (K := K) Q (k + 1 - r))
  have hc : c 1 = 0 := by
    apply quadratic_coefficient_zero_of_constant_even_series k c
    intro t
    have ht := hconstant t
    simp only [evenResponse, MvPolynomial.coeff_sum, dividedPower_C_mul,
      mul_assoc, MvPolynomial.coeff_C_mul] at ht
    simp only [c, Nat.mul_zero, dividedPower_zero, Nat.sub_zero, one_mul]
    simpa only [Nat.add_assoc, show (1 + 1 : ℕ) = 2 from rfl, mul_comm] using ht
  have hfac : ((2 : ℕ).factorial : K)⁻¹ ≠ 0 := inv_ne_zero (by norm_num)
  apply (mul_eq_zero.mp (show ((2 : ℕ).factorial : K)⁻¹ *
    MvPolynomial.coeff m (L ^ 2 * dividedPower (K := K) Q k) = 0 from ?_)).resolve_left hfac
  simpa only [c, Nat.mul_one, Nat.add_sub_cancel, dividedPower, Algebra.algebraMap_self,
    RingHom.id_apply, mul_assoc, MvPolynomial.coeff_C_mul] using hc

/-- Constancy on a whole linear row family gives the two independent rows
required by the cofactor matrix product. -/
theorem two_row_coefficient_zero {σ E : Type} [AddCommGroup E] [Module K E]
    (k : ℕ) (Q : MvPolynomial σ K) (L : E →ₗ[K] MvPolynomial σ K)
    (m : σ →₀ ℕ)
    (hconstant : ∀ v, MvPolynomial.coeff m (evenResponse (K := K) (k + 1) Q (L v)) =
      MvPolynomial.coeff m (dividedPower (K := K) Q (k + 1))) (v w : E) :
    MvPolynomial.coeff m (L v * L w * dividedPower (K := K) Q k) = 0 := by
  apply OmissionCancellation.polarized_quadratic_coefficient_eq_zero
    (MvPolynomial.lcoeff K m) L (dividedPower (K := K) Q k) _ v w
  intro u
  apply squared_row_coefficient_zero k Q (L u) m
  intro t
  have ht := hconstant (t • u)
  simpa only [map_smul, MvPolynomial.smul_eq_C_mul] using ht

/-- The original incident-row family restricted to the twice-deleted core,
as a linear map in the original root-colour parameters. -/
noncomputable def omittedRowLinear {N D : ℕ} (W : WeightsN N D K)
    (p q : V N) : (Fin D → K) →ₗ[K] MatchingPolynomial N D K where
  toFun a := RootResponse.eraseSite q (OddResponseVanishing.rowAt W p a)
  map_add' := by
    intro a b
    simp [OddResponseVanishing.rowAt, RootResponse.rootFamilyRow,
      add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro t a
    simp [OddResponseVanishing.rowAt, RootResponse.rootFamilyRow,
      MvPolynomial.smul_eq_C_mul, mul_assoc, Finset.mul_sum]

omit [CharZero K] in
@[simp]
theorem omittedRowLinear_single {N D : ℕ} (W : WeightsN N D K)
    (p q : V N) (i : Fin D) :
    omittedRowLinear W p q (Pi.single i 1) =
      RootResponse.eraseSite q (rowPolynomial (edgeMatrix W) (p, i)) := by
  classical
  simp [omittedRowLinear, OddResponseVanishing.rowAt, RootResponse.rootFamilyRow,
    Pi.single_apply]

/-- Pure even-response constancy on the actual row family gives exactly the
omitted two-row coefficients in the global diagonal-reduction theorem. -/
theorem omitted_two_row_zero_of_pure_even_constancy {N D : ℕ}
    (k : ℕ) (W : WeightsN N D K) (p q : V N) (i h : Fin D)
    (hconstant : ∀ a : Fin D → K,
      MvPolynomial.coeff (wordExponent (fun _ => h) (CofactorResponse.retainedVertices p q)) (evenResponse (K := K) (k + 1)
          (RootResponse.eraseSite q (RootResponse.deletedQuadratic W p))
          (omittedRowLinear W p q a)) =
      MvPolynomial.coeff (wordExponent (fun _ => h) (CofactorResponse.retainedVertices p q)) (dividedPower (K := K)
          (RootResponse.eraseSite q (RootResponse.deletedQuadratic W p)) (k + 1))) :
    MvPolynomial.coeff (wordExponent (fun _ => h) (CofactorResponse.retainedVertices p q)) (CofactorResponse.omittedTwoRowPolynomial W p q i h k) = 0 := by
  have hz := two_row_coefficient_zero k _ (omittedRowLinear W p q) _ hconstant
    (Pi.single i 1) (Pi.single h 1)
  simpa only [omittedRowLinear_single, CofactorResponse.omittedTwoRowPolynomial,
    dividedPower, Algebra.algebraMap_self, RingHom.id_apply] using hz

end KrennAllOrders.OmissionDegree

end OmissionDegree

section PairingDerivative

/-! # Differentiating the finite signed-complement contraction -/

namespace KrennAllOrders.PairingDerivative

open scoped BigOperators
open BinaryPairing

variable {ι R S σ : Type} [Fintype ι] [CommRing R] [CommRing S]

/-- The alternating sign is preserved under scalar ring maps. -/
theorem map_sign (f : R →+* S) (w : ι → Bool) :
    f (sign w) = sign w := by
  simp only [sign, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> simp

/-- Evaluation and scalar extension commute with the actual finite pairing. -/
theorem map_pairing (f : R →+* S) (E F : Tensor ι R) :
    f (pairing E F) = pairing (fun w => f (E w)) (fun w => f (F w)) := by
  simp only [pairing, map_sum, map_mul, map_sign]

/-- The formal derivative of the signed finite contraction is its exact
bilinear product rule. -/
theorem pderiv_pairing (z : σ) (E F : Tensor ι (MvPolynomial σ R)) :
    MvPolynomial.pderiv z (pairing E F) =
      pairing (fun w => MvPolynomial.pderiv z (E w)) F +
      pairing E (fun w => MvPolynomial.pderiv z (F w)) := by
  classical
  have hsign (w : ι → Bool) : (sign w : MvPolynomial σ R) = MvPolynomial.C (sign w : R) :=
    (map_sign MvPolynomial.C w).symm
  simp only [pairing, hsign, map_sum, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_C, zero_mul, zero_add, Finset.sum_add_distrib]

/-- On an even number of physical sites the two differentiated terms agree. -/
theorem pderiv_pairing_self_even (heven : Even (Fintype.card ι))
    (z : σ) (E : Tensor ι (MvPolynomial σ R)) :
    MvPolynomial.pderiv z (pairing E E) =
      2 * pairing E (fun w => MvPolynomial.pderiv z (E w)) := by
  rw [pderiv_pairing, pairing_symmetric_of_even heven
    (fun w => MvPolynomial.pderiv z (E w)) E]
  ring

/-- Differentiating the actual norm-two rotation identity gives the normalized
identity used to cancel the direct omitted-root term. -/
theorem differentiated_norm_two_rotation {K : Type} [Field K] [CharZero K]
    (heven : Even (Fintype.card ι)) (z : σ) (s : K) (hsq : s * s = 2)
    (E F Es V Vs : Tensor ι (MvPolynomial σ K))
    (hE : ∀ w, MvPolynomial.pderiv z (E w) = V w)
    (hF : ∀ w, MvPolynomial.pderiv z (F w) = 0)
    (hEs : ∀ w, MvPolynomial.pderiv z (Es w) = MvPolynomial.C s * Vs w)
    (hrotation : pairing E E = pairing F Es) :
    MvPolynomial.C s * pairing E V = pairing F Vs := by
  have h := congrArg (MvPolynomial.pderiv z) hrotation
  rw [pderiv_pairing_self_even heven, pderiv_pairing] at h
  have he : (fun w => MvPolynomial.pderiv z (E w)) = V := funext hE
  have hf : (fun w => MvPolynomial.pderiv z (F w)) = 0 := funext hF
  have hes : (fun w => MvPolynomial.pderiv z (Es w)) = (MvPolynomial.C s : MvPolynomial σ K) • Vs := by
    funext w
    simpa only [Pi.smul_apply, smul_eq_mul] using hEs w
  rw [he, hf, hes, pairing_smul_right] at h
  have hz : pairing (0 : Tensor ι (MvPolynomial σ K)) Es = 0 := by simp [pairing]
  rw [hz, zero_add] at h
  have hs : s ≠ 0 := by
    intro hs
    simp [hs] at hsq
  have hCs : (MvPolynomial.C s : MvPolynomial σ K) ≠ 0 := MvPolynomial.C_ne_zero.mpr hs
  apply mul_left_cancel₀ hCs
  calc
    MvPolynomial.C s * (MvPolynomial.C s * pairing E V) = 2 * pairing E V := by
      rw [← mul_assoc, ← map_mul, hsq, map_ofNat]
    _ = _ := h

end KrennAllOrders.PairingDerivative

end PairingDerivative

namespace KrennAllOrders.OmissionTensor

open scoped BigOperators
open MvPolynomial MatchingModel SiteAlgebra RootResponse CofactorResponse PhysicalEndpoint RetainedBinary

variable {K : Type} [Field K] [CharZero K] {N : ℕ}

/-- Three original root rows and the other root's selected directional row. -/
noncomputable def omissionRows (W : WeightsN N 3 K) (p q : V N) (h : Fin 3) :
    Fin 4 → PhysicalPolynomial N 3 K :=
  ![retainedRow W p q 0, retainedRow W p q 1, retainedRow W p q 2, retainedRow W q p h]

/-- The actual mean polynomial for each binary receiving word. -/
noncomputable def responseTensor (m : ℕ) (W : WeightsN N 3 K) (p q : V N) (b h : Fin 3) :
    BinaryPairing.Tensor (RetainedSites p q) (ReplicaKernel.MeanPolynomial K) :=
  fun w => receivingPolynomial (wordExponent (receivingWord p q b h w) (retainedVertices p q))
    (physicalEvenResponse m (retainedQuadratic W p q) (omissionRows W p q h))

/-- Set the auxiliary directional mean to zero while retaining all root rows. -/
noncomputable def directionZero : ReplicaKernel.MeanPolynomial K →+*
    ReplicaKernel.MeanPolynomial K := eval₂Hom C (fun j => if j = 3 then 0 else X j)

omit [CharZero K] in
@[simp] theorem directionZero_C (a : K) : directionZero (C a) = C a := by
  simp [directionZero]

omit [CharZero K] in
@[simp] theorem directionZero_X (j : Fin 4) :
    directionZero (X j : ReplicaKernel.MeanPolynomial K) = if j = 3 then 0 else X j := by
  simp [directionZero]

omit [CharZero K] in
theorem eval_directionZero (P : ReplicaKernel.MeanPolynomial K) (a : Fin 4 → K) :
    eval a (directionZero P) = eval (fun j => if j = 3 then 0 else a j) P := by
  change eval₂ (RingHom.id K) a (eval₂ C (fun j => if j = 3 then 0 else X j) P) = _
  rw [← eval₂_assoc]
  congr 1
  funext j
  by_cases hj : j = 3 <;> simp [hj]

omit [CharZero K] in
theorem omissionRows_castSucc (W : WeightsN N 3 K) (p q : V N) (h i : Fin 3) :
    omissionRows W p q h i.castSucc = retainedRow W p q i := by
  fin_cases i <;> rfl

omit [CharZero K] in
theorem omissionRows_three (W : WeightsN N 3 K) (p q : V N) (h : Fin 3) :
    omissionRows W p q h 3 = retainedRow W q p h := rfl

omit [CharZero K] in
/-- At zero directional parameter the mean is the literal original root row. -/
theorem mean_omissionRows_directionZero (W : WeightsN N 3 K)
    (p q : V N) (h : Fin 3) (a : Fin 4 → K) :
    (∑ j : Fin 4, C (if j = 3 then 0 else a j) * omissionRows W p q h j) =
      eraseSite q (OddResponseVanishing.rowAt W p (fun i => a i.castSucc)) := by
  simp [Fin.sum_univ_succ, omissionRows, OddResponseVanishing.rowAt,
    rootFamilyRow, retainedRow]

omit [CharZero K] in

/-- Evaluation of the omitted tensor is exactly the finite even response of
all three original root rows. -/
theorem eval_directionZero_responseTensor (m : ℕ) (W : WeightsN N 3 K)
    (p q : V N) (b h : Fin 3) (w : RetainedSites p q → Bool) (a : Fin 4 → K) :
    eval a (directionZero (responseTensor m W p q b h w)) =
      MvPolynomial.coeff (wordExponent (receivingWord p q b h w) (retainedVertices p q)) (EvenResponse.evenResponse (K := K) m (retainedQuadratic W p q)
          (eraseSite q (OddResponseVanishing.rowAt W p (fun i => a i.castSucc)))) := by
  rw [eval_directionZero, responseTensor, eval_receivingPolynomial,
    eval_physicalEvenResponse, mean_omissionRows_directionZero]

/-- The directional derivative is exactly insertion of the other root row. -/
theorem eval_directionZero_pderiv_responseTensor (m : ℕ) (W : WeightsN N 3 K)
    (p q : V N) (b h : Fin 3) (w : RetainedSites p q → Bool) (a : Fin 4 → K) :
    eval a (directionZero (pderiv 3 (responseTensor m W p q b h w))) =
      MvPolynomial.coeff (wordExponent (receivingWord p q b h w) (retainedVertices p q)) (retainedRow W q p h *
          EvenResponse.lowerOddResponse (K := K) m (retainedQuadratic W p q)
            (eraseSite q (OddResponseVanishing.rowAt W p (fun i => a i.castSucc)))) := by
  rw [eval_directionZero, responseTensor, ← receivingPolynomial_pderiv,
    pderiv_physicalEvenResponse, eval_receivingPolynomial]
  simp only [map_mul, eval_C, omissionRows_three]
  rw [EvenResponse.map_lowerOddResponse (eval
    (fun j => C (if j = 3 then 0 else a j))) (fun _ => by simp)]
  simp only [eval_C, meanRow, map_sum, map_mul, eval_X]
  rw [mean_omissionRows_directionZero]

/-- The direct omitted-root edge is the literal linear polynomial in all
three original root-colour parameters. -/
noncomputable def directPolynomial (W : WeightsN N 3 K) (p q : V N) (h : Fin 3) :
    ReplicaKernel.MeanPolynomial K :=
  ∑ i : Fin 3, X i.castSucc * C (edgeMatrix W (p, i) (q, h))

omit [CharZero K] in
theorem eval_directPolynomial (W : WeightsN N 3 K) (p q : V N) (h : Fin 3)
    (a : Fin 4 → K) :
    eval a (directPolynomial W p q h) =
      ∑ i : Fin 3, a i.castSucc * edgeMatrix W (p, i) (q, h) := by
  simp [directPolynomial]

omit [CharZero K] in
theorem rootExtract_rowAt (W : WeightsN N 3 K) (p q : V N) (h : Fin 3)
    (a : Fin 3 → K) :
    rootExtract q h (OddResponseVanishing.rowAt W p a) =
      C (∑ i : Fin 3, a i * edgeMatrix W (p, i) (q, h)) := by
  simp only [OddResponseVanishing.rowAt, rootFamilyRow, rootExtract,
    map_sum, pderiv_C_mul, EvenResponse.pderiv_rowPolynomial,
    map_mul, eraseSite_C]

/-- The original finite odd tower supplies the actual omitted tensor's source
identity. No reflection, covariance, or endpoint identity is assumed here. -/
theorem omitted_source_polynomial (m : ℕ) (W : WeightsN (2 * (m + 1)) 3 K)
    (hW : EqSystemN (2 * (m + 1)) 3 W)
    (p q : V (2 * (m + 1))) (hpq : p ≠ q) (b h : Fin 3) (hbh : b ≠ h)
    (w : RetainedSites p q → Bool)
    (hzero : ∀ r, 0 < r → r ≤ m →
      OddResponseVanishing.oddResponsePolynomial W p m r (receivingWord p q b h w) = 0) :
    directionZero (pderiv 3 (responseTensor m W p q b h w)) =
      X h.castSucc * C (BinaryPairing.pure true w : K) -
        directPolynomial W p q h * directionZero (responseTensor m W p q b h w) := by
  classical
  apply MvPolynomial.funext
  intro a
  rw [eval_directionZero_pderiv_responseTensor]
  simp only [map_sub, map_mul, eval_X, eval_C, eval_directPolynomial,
    eval_directionZero_responseTensor]
  have hs := OmittedResponse.coeff_omitted_source m W hW p q hpq
    (receivingWord p q b h w) (fun i => a i.castSucc) hzero
  rw [receivingWord_at_q, rootExtract_rowAt,
    extractedQuadratic_eq_retainedRow W p q h hpq, MvPolynomial.coeff_add, coeff_C_mul] at hs
  have hrhs : (∑ i : Fin 3, a i.castSucc *
      MvPolynomial.coeff (wordExponent (receivingWord p q b h w) ((vertices (2 * (m + 1))).erase p)) (pureRootWord p i)) = a h.castSucc * (BinaryPairing.pure true w : K) := by
    rw [Finset.sum_eq_single h]
    · rw [coeff_pureRootWord_eq_retained p q hpq _ h (receivingWord_at_q p q b h w),
        coeff_pureRetainedWord p q b h hbh w]
    · intro i _ hi
      rw [coeff_pureRootWord_wrong_color p q hpq _ i
        (by simpa only [receivingWord_at_q] using hi), mul_zero]
    · simp
  rw [hrhs] at hs
  exact eq_sub_of_add_eq' hs

end KrennAllOrders.OmissionTensor
