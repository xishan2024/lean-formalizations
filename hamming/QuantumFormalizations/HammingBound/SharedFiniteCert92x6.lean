import QuantumFormalizations.HammingBound.QutritBalancedRatio
open QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
theorem sharedFinitePart92_6 : sharedBalancedCheckBlock 92 6 = true := by native_decide
theorem exactFinitePart92_6 : finiteQutritCheckBlock 92 6 = true := by
  rw [← sharedBalancedCheckBlock_eq]
  exact sharedFinitePart92_6
#print axioms exactFinitePart92_6
