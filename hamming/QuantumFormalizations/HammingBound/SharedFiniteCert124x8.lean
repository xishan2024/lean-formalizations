import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart124_8 : sharedBalancedCheckBlock 124 8 = true := by native_decide
theorem exactFinitePart124_8 : finiteQutritCheckBlock 124 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart124_8
#print axioms exactFinitePart124_8
