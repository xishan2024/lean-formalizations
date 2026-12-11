module
public import QuantumFormalizations.HammingBound.HammingTheorem
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace PalomarHamming

open Matrix
open scoped Matrix BigOperators

universe u v
variable {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The matrix entry of the identity on one local subsystem. -/
def localDelta (i j : ι) : ℂ := if i = j then 1 else 0

/-- Operators supported on S act as the identity on its complement. -/
def supportedCodeOperator (n : ℕ) (S : Finset (Fin n))
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Prop :=
  ∃ M : Matrix (S → ι) (S → ι) ℂ, ∀ a b : Fin n → ι,
    E a b = M (fun j => a j) (fun j => b j) *
      ∏ j ∈ Sᶜ, localDelta (a j) (b j)

/-- A code has distance at least d if every operator on fewer than d subsystems
compresses to a scalar on the code. The columns of U are its orthonormal basis. -/
def quantumCodeDistanceAtLeast (n d : ℕ) (U : Matrix (Fin n → ι) κ ℂ) : Prop :=
  ∀ S : Finset (Fin n), S.card < d → ∀ E : Matrix (Fin n → ι) (Fin n → ι) ℂ,
    supportedCodeOperator n S E → ∃ c : ℂ, (U * Uᴴ) * E * (U * Uᴴ) = c • (U * Uᴴ)

/-- The volume of a radius-t Hamming ball over an alphabet of size b+1. -/
def binomialVolume (b n t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (t + 1), n.choose i * b ^ i

/-- The quantum Hamming bound for exact subspace codes of arbitrary local
dimension q ≥ 2 and code dimension K ≥ 2, with no purity or additivity hypothesis. -/
theorem physicalCode_hamming {n d t : ℕ}
    (U : Matrix (Fin n → ι) κ ℂ) (hq : 2 ≤ Fintype.card ι) (hU : Uᴴ * U = 1)
    (hd : quantumCodeDistanceAtLeast n d U) (hk : 2 ≤ Fintype.card κ) (ht : 2 * t < d) :
    (Fintype.card κ : ℝ) *
      (binomialVolume ((Fintype.card ι) ^ 2 - 1) n t : ℝ) ≤ (Fintype.card ι : ℝ) ^ n := by
  exact QuantumFormalizations.HammingBound.physicalCode_hamming U hq hU hd hk ht

end PalomarHamming

#print axioms PalomarHamming.physicalCode_hamming
