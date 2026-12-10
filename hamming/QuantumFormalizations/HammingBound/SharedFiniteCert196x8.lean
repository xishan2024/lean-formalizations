import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart196_8 : sharedBalancedCheckBlock 196 8 = true := by native_decide
theorem exactFinitePart196_8 : finiteQutritCheckBlock 196 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart196_8
#print axioms exactFinitePart196_8
