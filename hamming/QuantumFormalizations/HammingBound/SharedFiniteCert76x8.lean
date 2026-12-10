import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart76_8 : sharedBalancedCheckBlock 76 8 = true := by native_decide
theorem exactFinitePart76_8 : finiteQutritCheckBlock 76 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart76_8
#print axioms exactFinitePart76_8
