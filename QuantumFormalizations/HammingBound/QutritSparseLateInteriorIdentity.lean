module

import QuantumFormalizations.HammingBound.QutritLateGridW0L0Value
import QuantumFormalizations.HammingBound.QutritLateGridW0L1Value
import QuantumFormalizations.HammingBound.QutritLateGridW0L2Value
import QuantumFormalizations.HammingBound.QutritLateGridW0L3Value
import QuantumFormalizations.HammingBound.QutritLateGridW0L4Value
import QuantumFormalizations.HammingBound.QutritLateGridW0L5Value
import QuantumFormalizations.HammingBound.QutritLateGridW0L6Value
import QuantumFormalizations.HammingBound.QutritLateGridW1L0Value
import QuantumFormalizations.HammingBound.QutritLateGridW1L1Value
import QuantumFormalizations.HammingBound.QutritLateGridW1L2Value
import QuantumFormalizations.HammingBound.QutritLateGridW1L3Value
import QuantumFormalizations.HammingBound.QutritLateGridW1L4Value
import QuantumFormalizations.HammingBound.QutritLateGridW1L5Value
import QuantumFormalizations.HammingBound.QutritLateGridW1L6Value
import QuantumFormalizations.HammingBound.QutritLateGridW2L0Value
import QuantumFormalizations.HammingBound.QutritLateGridW2L1Value
import QuantumFormalizations.HammingBound.QutritLateGridW2L2Value
import QuantumFormalizations.HammingBound.QutritLateGridW2L3Value
import QuantumFormalizations.HammingBound.QutritLateGridW2L4Value
import QuantumFormalizations.HammingBound.QutritLateGridW2L5Value
import QuantumFormalizations.HammingBound.QutritLateGridW2L6Value
import QuantumFormalizations.HammingBound.QutritLateGridW3L0Value
import QuantumFormalizations.HammingBound.QutritLateGridW3L1Value
import QuantumFormalizations.HammingBound.QutritLateGridW3L2Value
import QuantumFormalizations.HammingBound.QutritLateGridW3L3Value
import QuantumFormalizations.HammingBound.QutritLateGridW3L4Value
import QuantumFormalizations.HammingBound.QutritLateGridW3L5Value
import QuantumFormalizations.HammingBound.QutritLateGridW3L6Value
import QuantumFormalizations.HammingBound.QutritLateGridW4L0Value
import QuantumFormalizations.HammingBound.QutritLateGridW4L1Value
import QuantumFormalizations.HammingBound.QutritLateGridW4L2Value
import QuantumFormalizations.HammingBound.QutritLateGridW4L3Value
import QuantumFormalizations.HammingBound.QutritLateGridW4L4Value
import QuantumFormalizations.HammingBound.QutritLateGridW4L5Value
import QuantumFormalizations.HammingBound.QutritLateGridW4L6Value
import QuantumFormalizations.HammingBound.QutritLateGridW5L0Value
import QuantumFormalizations.HammingBound.QutritLateGridW5L1Value
import QuantumFormalizations.HammingBound.QutritLateGridW5L2Value
import QuantumFormalizations.HammingBound.QutritLateGridW5L3Value
import QuantumFormalizations.HammingBound.QutritLateGridW5L4Value
import QuantumFormalizations.HammingBound.QutritLateGridW5L5Value
import QuantumFormalizations.HammingBound.QutritLateGridW5L6Value
import QuantumFormalizations.HammingBound.QutritLateGridW6L0Value
import QuantumFormalizations.HammingBound.QutritLateGridW6L1Value
import QuantumFormalizations.HammingBound.QutritLateGridW6L2Value
import QuantumFormalizations.HammingBound.QutritLateGridW6L3Value
import QuantumFormalizations.HammingBound.QutritLateGridW6L4Value
import QuantumFormalizations.HammingBound.QutritLateGridW6L5Value
import QuantumFormalizations.HammingBound.QutritLateGridW6L6Value
import QuantumFormalizations.HammingBound.QutritLateGridW7L0Value
import QuantumFormalizations.HammingBound.QutritLateGridW7L1Value
import QuantumFormalizations.HammingBound.QutritLateGridW7L2Value
import QuantumFormalizations.HammingBound.QutritLateGridW7L3Value
import QuantumFormalizations.HammingBound.QutritLateGridW7L4Value
import QuantumFormalizations.HammingBound.QutritLateGridW7L5Value
import QuantumFormalizations.HammingBound.QutritLateGridW7L6Value
import QuantumFormalizations.HammingBound.QutritLateGridW8L0Value
import QuantumFormalizations.HammingBound.QutritLateGridW8L1Value
import QuantumFormalizations.HammingBound.QutritLateGridW8L2Value
import QuantumFormalizations.HammingBound.QutritLateGridW8L3Value
import QuantumFormalizations.HammingBound.QutritLateGridW8L4Value
import QuantumFormalizations.HammingBound.QutritLateGridW8L5Value
import QuantumFormalizations.HammingBound.QutritLateGridW8L6Value
public import QuantumFormalizations.HammingBound.QutritMultiplierInteriorGridForms

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000

noncomputable def multLateInteriorExpr (r : Fin 4 → ℝ) : ℝ :=
  let x : ℝ := (r 0)/100
  let u : ℝ := 29/200+(171/200)*(r 1)
  let w : ℝ := x+(r 2)*(u-x)
  let lam : ℝ := 72/17+(r 3)*(373/84+x-72/17)
  coreMultiplierNumerator x u w lam


theorem multLateInteriorExact (r : Fin 4 → ℝ) :
    (203507531464689156096000000000000000000000000:ℝ)*multLateInteriorExpr r =
      (∑ i ∈ boxIndices 4 multLateInteriorDegree, (multLateInteriorCoeff i:ℝ)*∏ j,(r j)^(i j)) := by
  apply multLateInterior_identity_of_values
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [lateInteriorGridExpr] using multiplierLateGridW0L0 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW0L1 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW0L2 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW0L3 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW0L4 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW0L5 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW0L6 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW1L0 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW1L1 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW1L2 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW1L3 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW1L4 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW1L5 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW1L6 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW2L0 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW2L1 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW2L2 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW2L3 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW2L4 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW2L5 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW2L6 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW3L0 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW3L1 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW3L2 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW3L3 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW3L4 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW3L5 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW3L6 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW4L0 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW4L1 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW4L2 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW4L3 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW4L4 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW4L5 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW4L6 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW5L0 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW5L1 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW5L2 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW5L3 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW5L4 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW5L5 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW5L6 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW6L0 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW6L1 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW6L2 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW6L3 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW6L4 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW6L5 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW6L6 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW7L0 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW7L1 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW7L2 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW7L3 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW7L4 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW7L5 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW7L6 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW8L0 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW8L1 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW8L2 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW8L3 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW8L4 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW8L5 (r 0) (r 1)
  · simpa [lateInteriorGridExpr] using multiplierLateGridW8L6 (r 0) (r 1)

#print axioms multLateInteriorExact
end QuantumFormalizations.HammingBound
