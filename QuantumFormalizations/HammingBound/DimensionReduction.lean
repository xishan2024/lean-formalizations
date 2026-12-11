module

public import QuantumFormalizations.HammingBound.NonbinaryCodeBound

@[expose] public section

namespace QuantumFormalizations.HammingBound
open Matrix
open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The binary bound and the nonbinary bound imply the bound for all local dimensions. -/
theorem physicalCode_hamming_of_binary {n d t : ℕ}
    (U : Matrix (Fin n → ι) κ ℂ) (hq : 2 ≤ Fintype.card ι) (hU : Uᴴ*U=1)
    (hd : quantumCodeDistanceAtLeast n d U) (hk : 2≤Fintype.card κ) (ht : 2*t<d)
    (binary : Fintype.card ι = 2 →
      (Fintype.card κ:ℝ)*(binomialVolume 3 n t:ℝ)≤(2:ℝ)^n) :
    (Fintype.card κ:ℝ)*
      (binomialVolume ((Fintype.card ι)^2-1) n t:ℝ)≤(Fintype.card ι:ℝ)^n := by
  by_cases h : Fintype.card ι = 2
  · simpa [h] using binary h
  · exact physicalCode_hamming_nonbinary U (by omega) hU hd hk ht

#print axioms physicalCode_hamming_of_binary
end QuantumFormalizations.HammingBound
