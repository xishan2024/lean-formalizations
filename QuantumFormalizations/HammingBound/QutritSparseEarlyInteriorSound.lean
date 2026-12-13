module

public import QuantumFormalizations.HammingBound.QutritSparseEarlyInteriorIdentity
public import QuantumFormalizations.HammingBound.QutritEarlyCoarseGeometry

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
theorem multEarlyInterior_physical_nonneg_of_check (hc : multEarlyInteriorControlOK) (r : Fin 4 → ℝ)
    (hr : InUnitCube r) : 0≤multEarlyInteriorExpr r := by
  have h := mul_nonneg (pow_nonneg (hr 0).1 5) (multEarlyInterior_coeff_nonneg_of_check hc r hr)
  rw [←multEarlyInteriorExact r] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

#print axioms multEarlyInterior_physical_nonneg_of_check
end QuantumFormalizations.HammingBound
