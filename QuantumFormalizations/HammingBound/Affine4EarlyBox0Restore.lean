module

public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeom0
public import QuantumFormalizations.HammingBound.AffineKernelLiteEquivalence
public import QuantumFormalizations.HammingBound.QutritEarlyMultiplierBoxesData

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped Matrix
set_option maxHeartbeats 0

private def box : (Fin 4 → ℕ) × (Fin 4 → ℕ) :=
  multEarlyInteriorBoxes[0]?.getD (fun _ => 1, fun _ => 0)

private theorem boxD : box.1 = HammingKernelLite.affineEarlyBox0D := by
  funext j
  fin_cases j <;> decide +kernel

private theorem boxL : box.2 = (fun _ => 0) := by
  funext j
  fin_cases j <;> decide +kernel

private theorem degree : multEarlyInteriorDegree = HammingKernelLite.affineEarlyDegree := by
  funext j
  fin_cases j <;> decide +kernel

private theorem coeff : multEarlyInteriorCoeff = HammingKernelLite.multEarlyInteriorCoeff :=
  funext (fun k => (affineKernelLite_early_coeff k).symm)

theorem earlyMultiplierFirstBox_of
    (h : ∀ i ≤ 7, ∀ j ≤ 11,
      HammingKernelLite.checkAffineSlab4Skip HammingKernelLite.affineEarlyBox0D
        (fun _ => 0) (fun _ => 1) HammingKernelLite.affineEarlyDegree
        HammingKernelLite.multEarlyInteriorCoeff i j = true) :
    multEarlyInteriorTest (multEarlyInteriorBoxes[0]?.getD (fun _ => 1, fun _ => 0)) = true := by
  change multEarlyInteriorTest box = true
  unfold multEarlyInteriorTest
  apply fastCheckAffine4_of_slabs
  intro i hi j hj
  rw [← checkAffineSlab4Skip_eq _ _ _ _ _ _ _ hj,
      ← affineKernelLite_check4_eq, boxD, boxL, degree, coeff]
  change i ≤ 7 at hi
  change j ≤ 11 at hj
  exact h i hi j hj
end QuantumFormalizations.HammingBound
