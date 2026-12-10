import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart2_8 : sharedBalancedCheckBlock 2 8 = true := by native_decide
theorem exactFinitePart2_8 : finiteQutritCheckBlock 2 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart2_8
#print axioms exactFinitePart2_8
