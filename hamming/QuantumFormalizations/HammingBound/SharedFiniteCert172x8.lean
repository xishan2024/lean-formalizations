import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart172_8 : sharedBalancedCheckBlock 172 8 = true := by native_decide
theorem exactFinitePart172_8 : finiteQutritCheckBlock 172 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart172_8
#print axioms exactFinitePart172_8
