import QuantumFormalizations.HammingBound.QutritAnalyticAssembly
import QuantumFormalizations.HammingBound.QutritFiniteChecksAll
import QuantumFormalizations.HammingBound.QutritMultiplierCheckLateC0
import QuantumFormalizations.HammingBound.QutritMultiplierCheckLateInterior
import QuantumFormalizations.HammingBound.QutritMultiplierCheckEarlyC0
import QuantumFormalizations.HammingBound.QutritMultiplierCheckEarlyInterior

namespace QuantumFormalizations.HammingBound
open Matrix
open scoped Matrix BigOperators

theorem qutritMultiplierControls_verified : QutritMultiplierControls :=
  ⟨multLateC0ControlOK_verified, multLateInteriorControlOK_verified,
    multEarlyC0ControlOK_verified, multEarlyInteriorControlOK_verified⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The exact nonbinary quantum Hamming bound in the physical code formulation. -/
theorem physicalCode_hamming_nonbinary {n d t : ℕ}
    (U : Matrix (Fin n → ι) κ ℂ) (hq : 3≤Fintype.card ι) (hU : Uᴴ*U=1)
    (hd : quantumCodeDistanceAtLeast n d U) (hk : 2≤Fintype.card κ) (ht : 2*t<d) :
    (Fintype.card κ:ℝ) *
      (binomialVolume ((Fintype.card ι)^2-1) n t:ℝ) ≤ (Fintype.card ι:ℝ)^n :=
  physicalCode_hamming_nonbinary_of_checks U hq hU hd hk ht
    qutritMultiplierControls_verified qutritFiniteChecks_all

#print axioms physicalCode_hamming_nonbinary
end QuantumFormalizations.HammingBound
