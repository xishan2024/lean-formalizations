module

public import QuantumFormalizations.HammingBound.BinaryCodeBound
public import QuantumFormalizations.HammingBound.BinaryShellBounds
public import QuantumFormalizations.HammingBound.RainsPhysicalLength

@[expose] public section

namespace QuantumFormalizations.HammingBound

open Matrix
open scoped Matrix

universe u v

variable {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The quantum Hamming bound for exact subspace codes with local dimension
and code dimension at least two. -/
theorem physicalCode_hamming {n d t : ℕ}
    (U : Matrix (Fin n → ι) κ ℂ) (hq : 2≤Fintype.card ι) (hU : Uᴴ*U=1)
    (hd : quantumCodeDistanceAtLeast n d U) (hk : 2≤Fintype.card κ) (ht : 2*t<d) :
    (Fintype.card κ:ℝ) *
      (binomialVolume ((Fintype.card ι)^2-1) n t:ℝ) ≤ (Fintype.card ι:ℝ)^n := by
  refine physicalCode_hamming_of_binary_charges U hq hU hd hk ht ?_ (binary_nodeEdge t)
  intro q2
  exact rains_binary_length U q2 hU hd hk ht

#print axioms physicalCode_hamming
end QuantumFormalizations.HammingBound
