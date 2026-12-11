module

import QuantumFormalizations.HammingBound.QutritEarlyC0Value0
import QuantumFormalizations.HammingBound.QutritEarlyC0Value1
import QuantumFormalizations.HammingBound.QutritEarlyC0Value2
import QuantumFormalizations.HammingBound.QutritEarlyC0Value3
import QuantumFormalizations.HammingBound.QutritEarlyC0Value4
import QuantumFormalizations.HammingBound.QutritEarlyC0Value5
import QuantumFormalizations.HammingBound.QutritEarlyC0Value6
public import QuantumFormalizations.HammingBound.QutritSparseEarlyC0Data

public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000

noncomputable def multEarlyC0Expr (r : Fin 3 → ℝ) : ℝ :=
  let sig : ℝ := r 0
  let q : ℝ := (r 1)/2
  let x : ℝ := q*sig
  let u : ℝ := 2-sig
  let w : ℝ := 0
  let lam : ℝ := 72/17+(r 2)*(373/84+x-72/17)
  coreMultiplierNumerator x u w lam


theorem multEarlyC0Exact (r : Fin 3 → ℝ) :
    (727103453755392:ℝ)*multEarlyC0Expr r = (r 0)^5*(∑ i ∈ boxIndices 3 multEarlyC0Degree, (multEarlyC0Coeff i:ℝ)*∏ j,(r j)^(i j)) := by
  have h := multiplierC0_tensor_identity_of_values multEarlyC0Degree multEarlyC0Coeff r (by decide)
    727103453755392 ((r 0)^5) ((r 1)/2*(r 0)) (2-r 0) (72/17) (373/84+((r 1)/2*(r 0))-72/17) (by
    intro j
    fin_cases j
    · simpa [multEarlyC0Degree,mul_comm, mul_left_comm, mul_assoc] using multiplierEarlyC0Value0 (r 0) (r 1)
    · simpa [multEarlyC0Degree,mul_comm, mul_left_comm, mul_assoc] using multiplierEarlyC0Value1 (r 0) (r 1)
    · simpa [multEarlyC0Degree,mul_comm, mul_left_comm, mul_assoc] using multiplierEarlyC0Value2 (r 0) (r 1)
    · simpa [multEarlyC0Degree,mul_comm, mul_left_comm, mul_assoc] using multiplierEarlyC0Value3 (r 0) (r 1)
    · simpa [multEarlyC0Degree,mul_comm, mul_left_comm, mul_assoc] using multiplierEarlyC0Value4 (r 0) (r 1)
    · simpa [multEarlyC0Degree,mul_comm, mul_left_comm, mul_assoc] using multiplierEarlyC0Value5 (r 0) (r 1)
    · simpa [multEarlyC0Degree,mul_comm, mul_left_comm, mul_assoc] using multiplierEarlyC0Value6 (r 0) (r 1))
  unfold multEarlyC0Expr
  dsimp only
  rw [mul_comm (r 2)]
  exact h

#print axioms multEarlyC0Exact
end QuantumFormalizations.HammingBound
