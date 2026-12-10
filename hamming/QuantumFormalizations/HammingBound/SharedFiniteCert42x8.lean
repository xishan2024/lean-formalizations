import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart42_8 : sharedBalancedCheckBlock 42 8 = true := by native_decide
theorem exactFinitePart42_8 : finiteQutritCheckBlock 42 8 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart42_8
#print axioms exactFinitePart42_8
