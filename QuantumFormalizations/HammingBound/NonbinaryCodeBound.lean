module

public import QuantumFormalizations.HammingBound.QutritAnalyticAssembly
public import QuantumFormalizations.HammingBound.QutritFiniteChecksAll
public import QuantumFormalizations.HammingBound.QutritMultiplierCheckLateC0
public import QuantumFormalizations.HammingBound.QutritMultiplierCheckLateInterior
public import QuantumFormalizations.HammingBound.QutritMultiplierCheckEarlyC0
public import QuantumFormalizations.HammingBound.QutritMultiplierCheckEarlyInterior

@[expose] public section

namespace QuantumFormalizations.HammingBound
open Matrix
open scoped Matrix BigOperators

theorem qutritMultiplierControls_nonneg : QutritMultiplierControls :=
  ⟨multLateC0_controls_nonneg, multLateInterior_controls_nonneg,
    multEarlyC0_controls_nonneg, multEarlyInterior_controls_nonneg⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The exact nonbinary quantum Hamming bound in the physical code formulation. -/
theorem physicalCode_hamming_nonbinary {n d t : ℕ}
    (U : Matrix (Fin n → ι) κ ℂ) (hq : 3≤Fintype.card ι) (hU : Uᴴ*U=1)
    (hd : quantumCodeDistanceAtLeast n d U) (hk : 2≤Fintype.card κ) (ht : 2*t<d) :
    (Fintype.card κ:ℝ) *
      (binomialVolume ((Fintype.card ι)^2-1) n t:ℝ) ≤ (Fintype.card ι:ℝ)^n :=
  physicalCode_hamming_nonbinary_of_checks U hq hU hd hk ht
    qutritMultiplierControls_nonneg qutritFiniteChecks_all

#print axioms physicalCode_hamming_nonbinary
end QuantumFormalizations.HammingBound
