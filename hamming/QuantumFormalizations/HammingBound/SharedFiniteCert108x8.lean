import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart108_8 : sharedBalancedCheckBlock 108 8 = true := by native_decide
theorem exactFinitePart108_8 : finiteQutritCheckBlock 108 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart108_8
#print axioms exactFinitePart108_8
