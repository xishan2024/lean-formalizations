module

public import QuantumFormalizations.HammingBound.QutritCoreBridgeDefect
public import QuantumFormalizations.HammingBound.QutritPhysicalAssembly

@[expose] public section

namespace QuantumFormalizations.HammingBound
open Matrix
open scoped Matrix BigOperators
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The nonbinary Hamming theorem with exactly the finite numerical checks
left as hypotheses, and no geometric or analytic hypothesis. -/
theorem physicalCode_hamming_nonbinary_of_checks {n d t : ℕ}
    (U : Matrix (Fin n → ι) κ ℂ) (hq : 3≤Fintype.card ι) (hU : Uᴴ*U=1)
    (hd : quantumCodeDistanceAtLeast n d U) (hk : 2≤Fintype.card κ) (ht : 2*t<d)
    (checks : QutritMultiplierControls)
    (finiteChecks : ∀ a : ℕ, 2≤a → a≤224 → finiteQutritCheckRadius a=true) :
    (Fintype.card κ:ℝ)*
      (binomialVolume ((Fintype.card ι)^2-1) n t:ℝ)≤(Fintype.card ι:ℝ)^n := by
  apply physicalCode_hamming_nonbinary_of_bridge U hq hU hd hk ht
  intro h3 ht2 hlo hhi s hs hst
  have hhi' : (84:ℝ)*n<84+373*(t:ℝ) := by linarith
  have hn : bridgeValid t n := ⟨hlo,by exact_mod_cast hhi'⟩
  exact qutrit_full_bridge_of_checks n t s ht2 hn hs hst checks finiteChecks

#print axioms physicalCode_hamming_nonbinary_of_checks
end QuantumFormalizations.HammingBound
