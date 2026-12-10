import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart204_8 : sharedBalancedCheckBlock 204 8 = true := by native_decide
theorem exactFinitePart204_8 : finiteQutritCheckBlock 204 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart204_8
#print axioms exactFinitePart204_8
