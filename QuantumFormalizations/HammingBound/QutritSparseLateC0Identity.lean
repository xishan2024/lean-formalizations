module

import QuantumFormalizations.HammingBound.QutritLateC0Value0
import QuantumFormalizations.HammingBound.QutritLateC0Value1
import QuantumFormalizations.HammingBound.QutritLateC0Value2
import QuantumFormalizations.HammingBound.QutritLateC0Value3
import QuantumFormalizations.HammingBound.QutritLateC0Value4
import QuantumFormalizations.HammingBound.QutritLateC0Value5
import QuantumFormalizations.HammingBound.QutritLateC0Value6
public import QuantumFormalizations.HammingBound.QutritSparseLateC0Data

public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000

noncomputable def multLateC0Expr (r : Fin 3 → ℝ) : ℝ :=
  let x : ℝ := (r 0)/100
  let u : ℝ := 29/200+(171/200)*(r 1)
  let w : ℝ := 0
  let lam : ℝ := 72/17+(r 2)*(373/84+x-72/17)
  coreMultiplierNumerator x u w lam


theorem multLateC0Exact (r : Fin 3 → ℝ) :
    (11633655260086272000000000000000000000000:ℝ)*multLateC0Expr r = (∑ i ∈ boxIndices 3 multLateC0Degree, (multLateC0Coeff i:ℝ)*∏ j,(r j)^(i j)) := by
  have h := multiplierC0_tensor_identity_of_values multLateC0Degree multLateC0Coeff r (by decide)
    11633655260086272000000000000000000000000 (1) ((r 0)/100) (29/200+(171/200)*(r 1)) (72/17) (373/84+((r 0)/100)-72/17) (by
    intro j
    fin_cases j
    · simpa [multLateC0Degree,mul_comm, mul_left_comm, mul_assoc] using multiplierLateC0Value0 (r 0) (r 1)
    · simpa [multLateC0Degree,mul_comm, mul_left_comm, mul_assoc] using multiplierLateC0Value1 (r 0) (r 1)
    · simpa [multLateC0Degree,mul_comm, mul_left_comm, mul_assoc] using multiplierLateC0Value2 (r 0) (r 1)
    · simpa [multLateC0Degree,mul_comm, mul_left_comm, mul_assoc] using multiplierLateC0Value3 (r 0) (r 1)
    · simpa [multLateC0Degree,mul_comm, mul_left_comm, mul_assoc] using multiplierLateC0Value4 (r 0) (r 1)
    · simpa [multLateC0Degree,mul_comm, mul_left_comm, mul_assoc] using multiplierLateC0Value5 (r 0) (r 1)
    · simpa [multLateC0Degree,mul_comm, mul_left_comm, mul_assoc] using multiplierLateC0Value6 (r 0) (r 1))
  unfold multLateC0Expr
  dsimp only
  rw [mul_comm (r 2)]
  simpa only [one_mul] using h

#print axioms multLateC0Exact
end QuantumFormalizations.HammingBound
