import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart116_8 : sharedBalancedCheckBlock 116 8 = true := by native_decide
theorem exactFinitePart116_8 : finiteQutritCheckBlock 116 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart116_8
#print axioms exactFinitePart116_8
