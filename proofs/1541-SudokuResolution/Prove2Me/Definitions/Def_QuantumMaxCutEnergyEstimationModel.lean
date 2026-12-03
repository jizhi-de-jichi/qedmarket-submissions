-- Adapted for this Lean port. See the project documentation for source credits.
-- Source https://prove2.me/definitions/9667c96f-5c01-484f-b845-cd688f3836f9
import Mathlib.Data.Complex.Basic
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Computability.TuringMachine.Computable

/-!
Classical numerical approximation of the Quantum Max-Cut optimum.

An algorithm receives the encoded weighted graph and a polynomial-length
uniform random bit string, and returns a nonnegative rational number.
Every output is a valid lower estimate of the optimum; the approximation
ratio is guaranteed in expectation over the random bits.

Convention: h_ij = I - SWAP_ij = (I - XX - YY - ZZ) / 2.
-/

noncomputable section
open scoped BigOperators
namespace QuantumMaxCutEnergy

abbrev Basis (n : ℕ) := Fin n → Bool
abbrev Wave (n : ℕ) := Basis n → ℂ
abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Weights (n : ℕ) := Edge n → ℚ≥0

structure Input where
  n : ℕ
  weights : Weights n

def squaredNorm {n : ℕ} (ψ : Wave n) : ℝ :=
  ∑ x, Complex.normSq (ψ x)

/-- The expectation of the QMC Hamiltonian on a graph-state amplitude vector. -/
def energy {n : ℕ} (w : Weights n) (ψ : Wave n) : ℝ :=
  ∑ e, (w e : ℝ) / 2 * ∑ x,
    Complex.normSq (ψ x - ψ (x ∘ Equiv.swap e.val.1 e.val.2))

/-- The maximum QMC energy, expressed as a supremum over normalized states. -/
def optimum (G : Input) : ℝ :=
  sSup {v : ℝ | ∃ ψ : Wave G.n, squaredNorm ψ = 1 ∧ v = energy G.weights ψ}

/-- A binary natural prefixed by the unary length of its binary representation. -/
def encodeNumber (k : ℕ) : List Bool :=
  let bits := Computability.encodeNat k
  List.replicate bits.length true ++ [false] ++ bits

/-- Unary graph order followed by binary rational weights in endpoint order. -/
def encodeInput (G : Input) : List Bool :=
  List.replicate G.n true ++ [false] ++
    (List.finRange G.n).flatMap (fun i =>
      (List.finRange G.n).flatMap (fun j =>
        if hij : i < j then
          let q := G.weights ⟨(i, j), hij⟩
          encodeNumber q.num ++ encodeNumber q.den
        else []))

/-- The graph encoding is self-delimiting; the remaining bits are the random tape. -/
def encodeRequest (request : Input × List Bool) : List Bool :=
  encodeInput request.1 ++ request.2

def encodeValue (v : ℚ≥0) : List Bool :=
  encodeNumber v.num ++ encodeNumber v.den

/-- One classical numerical algorithm, with a fixed polynomial random-bit budget. -/
structure Algorithm where
  randomFactor : ℕ
  randomDegree : ℕ
  run : Input → List Bool → ℚ≥0

def randomBits (A : Algorithm) (G : Input) : ℕ :=
  A.randomFactor * ((encodeInput G).length + 1) ^ A.randomDegree

/-- A genuine classical polynomial-time certificate for numerical output. -/
def PolynomialTime (A : Algorithm) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime encodeRequest encodeValue
    (fun request : Input × List Bool => A.run request.1 request.2))

/-- Each random outcome is a lower estimate of OPT; its uniform average has ratio α. -/
def ApproximationRatio (A : Algorithm) (α : ℝ) : Prop :=
  ∀ G : Input,
    (∀ r : Fin (randomBits A G) → Bool,
      (A.run G (List.ofFn r) : ℝ) ≤ optimum G) ∧
    α * optimum G ≤
      (∑ r : Fin (randomBits A G) → Bool, (A.run G (List.ofFn r) : ℝ)) /
        (Fintype.card (Fin (randomBits A G) → Bool) : ℝ)

end QuantumMaxCutEnergy
