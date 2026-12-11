module

public import QuantumFormalizations.HammingBound.BinaryCritical
public import QuantumFormalizations.HammingBound.DimensionReduction

@[expose] public section

namespace QuantumFormalizations.HammingBound

open Matrix
open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The binary length bound and node–edge inequalities give the binary case
of the quantum Hamming bound. -/
theorem physicalCode_hamming_of_binary_charges {n d t : ℕ}
    (U : Matrix (Fin n → ι) κ ℂ) (hq : 2 ≤ Fintype.card ι) (hU : Uᴴ*U=1)
    (hd : quantumCodeDistanceAtLeast n d U) (hk : 2≤Fintype.card κ) (ht : 2*t<d)
    (shadow : Fintype.card ι=2 → 6*t-1≤n)
    (charge : ∀ s : ℕ, 2 ≤ s → s < 2*t → BinaryNodeEdge t s) :
    (Fintype.card κ:ℝ)*
      (binomialVolume ((Fintype.card ι)^2-1) n t:ℝ)≤(Fintype.card ι:ℝ)^n := by
  apply physicalCode_hamming_of_binary U hq hU hd hk ht
  intro hq₂
  by_cases hz : t=0
  · subst t
    simpa [binomialVolume_zero] using physicalCode_hamming_binary_zero U hq₂ hU hd hk (by omega)
  by_cases h₁ : t=1
  · subst t
    exact physicalCode_hamming_binary_one U hq₂ hU hd hk (by omega)
  apply physicalCode_hamming_binary_of_shells U hq₂ hU hd hk ht
  intro s hs hst
  exact binary_shells_of_nodeEdge n t s (by omega) (shadow hq₂) hs hst charge

#print axioms physicalCode_hamming_of_binary_charges
end QuantumFormalizations.HammingBound
