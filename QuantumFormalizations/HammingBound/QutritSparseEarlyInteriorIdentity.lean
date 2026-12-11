module

import QuantumFormalizations.HammingBound.QutritEarlyGridW0L0Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW0L1Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW0L2Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW0L3Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW0L4Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW0L5Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW0L6Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW1L0Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW1L1Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW1L2Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW1L3Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW1L4Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW1L5Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW1L6Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW2L0Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW2L1Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW2L2Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW2L3Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW2L4Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW2L5Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW2L6Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW3L0Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW3L1Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW3L2Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW3L3Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW3L4Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW3L5Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW3L6Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW4L0Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW4L1Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW4L2Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW4L3Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW4L4Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW4L5Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW4L6Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW5L0Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW5L1Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW5L2Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW5L3Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW5L4Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW5L5Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW5L6Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW6L0Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW6L1Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW6L2Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW6L3Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW6L4Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW6L5Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW6L6Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW7L0Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW7L1Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW7L2Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW7L3Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW7L4Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW7L5Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW7L6Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW8L0Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW8L1Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW8L2Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW8L3Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW8L4Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW8L5Value
import QuantumFormalizations.HammingBound.QutritEarlyGridW8L6Value
public import QuantumFormalizations.HammingBound.QutritMultiplierInteriorGridForms

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000

noncomputable def multEarlyInteriorExpr (r : Fin 4 → ℝ) : ℝ :=
  let sig : ℝ := r 0
  let q : ℝ := (r 1)/2
  let x : ℝ := q*sig
  let u : ℝ := 2-sig
  let w : ℝ := sig*(q+(r 2)*(1-q))
  let lam : ℝ := 72/17+(r 3)*(373/84+x-72/17)
  coreMultiplierNumerator x u w lam


theorem multEarlyInteriorExact (r : Fin 4 → ℝ) :
    (1628060251717513248768:ℝ)*multEarlyInteriorExpr r =
      (r 0)^5*(∑ i ∈ boxIndices 4 multEarlyInteriorDegree, (multEarlyInteriorCoeff i:ℝ)*∏ j,(r j)^(i j)) := by
  apply multEarlyInterior_identity_of_values
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW0L0 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW0L1 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW0L2 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW0L3 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW0L4 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW0L5 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW0L6 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW1L0 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW1L1 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW1L2 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW1L3 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW1L4 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW1L5 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW1L6 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW2L0 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW2L1 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW2L2 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW2L3 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW2L4 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW2L5 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW2L6 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW3L0 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW3L1 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW3L2 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW3L3 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW3L4 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW3L5 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW3L6 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW4L0 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW4L1 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW4L2 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW4L3 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW4L4 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW4L5 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW4L6 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW5L0 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW5L1 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW5L2 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW5L3 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW5L4 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW5L5 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW5L6 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW6L0 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW6L1 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW6L2 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW6L3 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW6L4 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW6L5 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW6L6 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW7L0 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW7L1 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW7L2 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW7L3 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW7L4 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW7L5 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW7L6 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW8L0 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW8L1 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW8L2 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW8L3 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW8L4 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW8L5 (r 0) (r 1)
  · simpa [earlyInteriorGridExpr] using multiplierEarlyGridW8L6 (r 0) (r 1)

#print axioms multEarlyInteriorExact
end QuantumFormalizations.HammingBound
