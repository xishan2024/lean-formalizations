import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart60_8 : sharedBalancedCheckBlock 60 8 = true := by native_decide
theorem exactFinitePart60_8 : finiteQutritCheckBlock 60 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart60_8
#print axioms exactFinitePart60_8
