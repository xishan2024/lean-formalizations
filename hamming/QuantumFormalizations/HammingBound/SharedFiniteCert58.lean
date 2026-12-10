import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart58_2 : sharedBalancedCheckBlock 58 2 = true := by native_decide
theorem exactFinitePart58_2 : finiteQutritCheckBlock 58 2 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart58_2
#print axioms exactFinitePart58_2
