import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart156_8 : sharedBalancedCheckBlock 156 8 = true := by native_decide
theorem exactFinitePart156_8 : finiteQutritCheckBlock 156 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart156_8
#print axioms exactFinitePart156_8
