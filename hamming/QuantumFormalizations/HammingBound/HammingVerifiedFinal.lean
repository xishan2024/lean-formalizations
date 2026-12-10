import QuantumFormalizations.HammingBound.BinaryPhysicalWork
import QuantumFormalizations.HammingBound.BinaryVerifiedFinal
import QuantumFormalizations.HammingBound.RainsPhysicalLength

namespace QuantumFormalizations.HammingBound

open Matrix
open scoped Matrix

universe u v

variable {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The quantum Hamming bound for exact nontrivial subspace codes of every
local dimension at least two. The binary length consequence of the shadow
enumerator is established in this project. -/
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
